import LiveBase
/-! Gates as instructions. A true gate passes the caller's own continuation
and the entire environment under two normal pairs. False gates stop. -/
namespace Live
open TwoScans TwoScans.Term TwoScans.Frames
open DirectMemory MultiwayFork DirectS Shield
open MultiwayObstruction (Reach)
local infixl:70 " ⋄ " => Term.app
variable {a b c d t u v w l r x y : Term}

abbrev L := step false
abbrev R := step true
variable {p q : Sel}
theorem lft (ha : nf a=true) (hb : nf b=true) (hx : nf x=true) (h : Hot a) :
    Link (pair a b ⋄ x) L (a ⋄ x) := Live.goPair false ha hb hx h
theorem rgt (ha : nf a=true) (hb : nf b=true) (hx : nf x=true) (h : Hot a) :
    Link (pair a b ⋄ x) R (b ⋄ x) := Live.goPair true ha hb hx h
theorem cell (ha : nf a=true) (hx : nf x=true) :
    Link (cellG a ⋄ x) R (x ⋄ pair a x) :=
  project true (force_cell ha hx) (hot_cap _)

theorem shrink_step (i) : Shrink (step i) := by
  intro t u e
  cases t with
  | s => contradiction
  | app a b =>
    rw [step] at e
    split at e
    · cases e
      have ha := sizePos a
      have hb := sizePos b
      cases i <;> simp only [Shield.pick, Bool.false_eq_true,↓reduceIte,size] <;> omega
    · contradiction

theorem Shrink.thenS (hp : Shrink p) (hq : Shrink q) : Shrink (seqS p q) := by
  intro t u h
  obtain ⟨z,k,m⟩ := Option.bind_eq_some_iff.mp h
  exact lt_trans (hq m) (hp k)

def route : List Bool → Sel
  | [] => some
  | i::is => seqS (step i) (route is)

theorem route_append (a b : List Bool) : route (a++b) = seqS (route a) (route b) := by
  induction a with
  | nil => rfl
  | cons i is ih =>
    funext x
    simp only [List.cons_append,route,ih,seqS,Option.bind_assoc]; rfl

def wire : List Bool → Term → Term
  | [], t => t
  | false::p,t => pair (wire p t) cap
  | true::p,t => pair cap (wire p t)

@[simp] theorem wire_nf (p) (t) : nf (wire p t) = nf t := by
  induction p with
  | nil => rfl
  | cons i is ih => cases i <;> simp [wire,ih]
theorem wire_hot (p) {t} (h : Hot t) : Hot (wire p t) := by
  induction p with
  | nil => exact h
  | cons i is ih =>
    cases i
    · exact hot_pair ih _
    · exact hot_pair hot_cap _

theorem send (p) (ht : nf t=true) (hot : Hot t) (hx : nf x=true) :
    Link (wire p t ⋄ x) (route p) (t ⋄ x) := by
  induction p with
  | nil => exact .id _
  | cons i is ih =>
    have h : nf (wire is t)=true := by simp [ht]
    cases i
    · exact (lft h nf_cap hx (wire_hot is hot)).comp ih
    · exact (rgt nf_cap h hx hot_cap).comp ih

def gate (on : Bool) := pair (Shield.Switch.bit on) (s ⋄ cap)
@[simp] theorem gate_nf (b) : nf (gate b)=true := by cases b <;> simp [gate,Shield.Switch.bit]
theorem gate_on (hx : nf x=true) :
    Link (gate true ⋄ x) R (x ⋄ pair cap x) := cell nf_cap hx
theorem gate_off (hx : nf x=true) : Block (gate false ⋄ x) R := by
  intro t r
  rcases (unique_root nf_s (by simp : nf (s ⋄ cap)=true) hx).cases' r with rfl | k
  · simp [R,step,pair_cold]
  · have g := normal_future (show nf (pair x (pair cap x))=true by simp [hx]) k
    rw [g]
    exact ite_eq_right (StarlingAlgebra.one_short (color x))

def socket (b : Bool) := pair cap (gate b)
@[simp] theorem socket_nf (b) : nf (socket b)=true := by simp [socket]
theorem socket_hot (b) : Hot (socket b) := hot_pair hot_cap _

def strip (seg : List Bool) : List Bool → Term
  | [] => cap
  | b::bs => pair (socket b) (wire seg (strip seg bs))
@[simp] theorem strip_nf (seg bs) : nf (strip seg bs)=true := by
  induction bs <;> simp [strip, *]
theorem strip_hot (seg bs) : Hot (strip seg bs) := by
  cases bs with
  | nil => exact hot_cap
  | cons b => exact hot_pair (socket_hot b) _

def hops (seg : List Bool) : Nat → List Bool
  | 0 => []
  | n+1 => (true::seg) ++ hops seg n

theorem hops_add (seg m n) : hops seg (m+n) = hops seg m ++ hops seg n := by
  induction m with
  | zero => simp [hops]
  | succ m ih => rw [Nat.succ_add,hops,hops,ih,List.append_assoc]

def jack := seqS L R
theorem strip_at {bs : List Bool} {n : Nat} {b : Bool}
    (key : bs[n]? = some b) (seg) (hx : nf x=true) :
    Link (strip seg bs ⋄ x) (seqS (route (hops seg n)) jack) (gate b ⋄ x) := by
  induction n generalizing bs with
  | zero =>
    cases bs with
    | nil => contradiction
    | cons j js =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at key
      subst j
      exact (Link.id _).comp ((lft (socket_nf b) (by simp) hx (socket_hot b)).comp
        (rgt nf_cap (gate_nf b) hx hot_cap))
  | succ n ih =>
    cases bs with
    | nil => simp at key
    | cons j js =>
      have a := (rgt (socket_nf j) (show nf (wire seg (strip seg js))=true by simp) hx (socket_hot j)).comp
        (send seg (strip_nf _ _) (strip_hot _ _) hx)
      have k := a.comp (ih (bs:=js) key)
      rw [hops,route_append]
      have assoc (i p q : Sel) : seqS (seqS i p) q = seqS i (seqS p q) := by
        funext z; simp [seqS,Option.bind_assoc]; rfl
      rw [assoc]
      exact k
end Live
