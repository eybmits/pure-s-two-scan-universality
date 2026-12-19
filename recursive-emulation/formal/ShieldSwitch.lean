import ShieldOpposite
/-! An active two-way switch. Only the two complementary code positions
depend on the input bit. The two payloads can be arbitrary guarded calls.
Every three single contractions release exactly the selected record. -/
namespace Shield.Switch
open TwoScans TwoScans.Term TwoScans.Frames
open DirectMemory MultiwayFork DirectS
open DirectMemory.Compiled (marker markerNat)
open MultiwayObstruction (Reach)
local infixl:70 " ⋄ " => Term.app
variable {a b c d t u v w l r x y : Term} {p : List Bool}

open MultiwayProduct (pair_lift)
variable {n : Nat}
inductive Steps : Nat → Term → Term → Prop where
  | start (x : Term) : Steps 0 x x
  | more {x y z : Term} {i : Nat} : Step x y → Steps i y z → Steps (i+1) x z

theorem Steps.reach (r : Steps n t u) : Reach t u := by
  induction r with
  | start => exact .refl
  | more k _ i => exact (Relation.ReflTransGen.single k).trans i

theorem Steps.append (r : Steps n t u) (k : Reach u v) : ∃ m ≥ n, Steps m t v := by
  induction r with
  | start =>
    suffices ∀ {a b : Term}, Reach a b → ∃ m, Steps m a b by
      obtain ⟨m,h⟩ := this k
      exact ⟨m,Nat.zero_le _,h⟩
    intro a b h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0,.start _⟩
    | head p _ i => obtain ⟨m,r⟩ := i; exact ⟨m+1,.more p r⟩
  | more p _ i =>
    obtain ⟨m,h,r⟩ := i k
    exact ⟨m+1,Nat.succ_le_succ h,.more p r⟩

theorem split (r : Steps n (pair a b) t) :
    ∃ i j x y, i+j=n ∧ t=pair x y ∧ Steps i a x ∧ Steps j b y := by
  induction n generalizing a b with
  | zero => cases r; exact ⟨_,_,_,_,rfl,rfl,.start _,.start _⟩
  | succ n ih =>
    cases r with
    | more s k =>
      rcases pair_move s with ⟨_,rfl,l⟩ | ⟨_,rfl,l⟩
      · obtain ⟨i,j,x,y,h,m,p,q⟩ := ih k
        exact ⟨i+1,j,x,y,by omega,m,.more l p,q⟩
      · obtain ⟨i,j,x,y,h,m,p,q⟩ := ih k
        exact ⟨i,j+1,x,y,by omega,m,p,.more l q⟩

theorem stopped (nf0 : nf t=true) (r : Steps n t u) : n=0 ∧ u=t := by
  cases r with
  | start => exact ⟨rfl,rfl⟩
  | more k => exact (fixed_step nf0 k).elim

/-- This test asks only whether a redex is present in the left subtree.
The returned term is a physical pointer, with no tag lookup. -/
def slot (z : Term) : Option Term :=
  if nf (left z) then none else some (old (left z))
def ports (z : Term) := (slot (right (left z)),slot (right z))
def readPort (z : Term) := (ports z).1.orElse (fun _ => (ports z).2)

variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
variable (e : Book Q Γ) (h : Heap Q Γ)
def bit : Bool → Term | false => s | true => s ⋄ cap
def gate (on : Bool) :=
  pair (bit on) (s ⋄ e.enc h.focus) ⋄ cellG (e.enc h.opposite)
def mid (on : Bool) := (bit on ⋄ cellG (e.enc h.opposite)) ⋄ e.ctx h
def live := (cap ⋄ e.ctx h) ⋄ e.next h

theorem first (on : Bool) : Only (gate e h on) (mid e h on) :=
  unique_root (by cases on <;> simp [bit]) (by simp) (by simp)
theorem second : Only (mid e h true) (live e h) :=
  unique_root nf_cap (by simp) (e.nc h)

theorem inactive (r : Steps n (gate e h false) t) :
    n ≤ 1 ∧ slot t = none := by
  cases r with
  | start => exact ⟨by decide,by simp [slot,left,gate,bit]⟩
  | more x r =>
    cases (first e h false).2 _ x
    have nf0 : nf (mid e h false)=true := by simp [mid,bit]
    obtain ⟨rfl,rfl⟩ := stopped nf0 r
    exact ⟨by decide,by simp [slot,left,mid,bit]⟩

theorem activated (r : Reach (live e h) t) : slot t = some (e.ctx h) := by
  obtain ⟨x,y,rfl,p,_⟩ := (hot_cap _).cone r
  have hn : nf x ≠ true := fun h => cool h ((hot_cap _).future p)
  simp [slot,left,hn,old_stable (e.nc h) p]

theorem active (r : Steps n (gate e h true) t) :
    slot t = if n < 2 then none else some (e.ctx h) := by
  cases r with
  | start => simp [slot,left,gate,bit]
  | more x r =>
    cases (first e h true).2 _ x
    cases r with
    | start => simp [slot,left,mid,bit]
    | more y p =>
      cases (second e h).2 _ y
      rw [ite_eq_right (by omega)]
      exact activated e h p.reach

def board (rows : Bool → Heap Q Γ) (key : Bool) :=
  pair (gate e (rows false) (!key)) (gate e (rows true) key)
variable (rows : Bool → Heap Q Γ) (key : Bool)

theorem safe (r : Reach (board e rows key) t) :
    readPort t = none ∨ readPort t = some (e.ctx (rows key)) := by
  obtain ⟨n,_,h⟩ := (Steps.start _).append r
  obtain ⟨i,j,x,y,len,rfl,l,r⟩ := split h
  cases key
  · simp only [readPort,ports,pair,left,right]
    rw [(inactive _ _ r).2,active _ _ l]
    split <;> simp
  · simp only [readPort,ports,pair,left,right]
    rw [(inactive _ _ l).2,active _ _ r]
    split <;> simp

theorem unique_port (r : Steps n (board e rows key) t) (hn : 3 ≤ n) :
    ports t = if key then (none,some (e.ctx (rows key))) else (some (e.ctx (rows key)),none) := by
  obtain ⟨i,j,x,y,len,rfl,l,r⟩ := split r
  cases key
  · obtain ⟨off,k⟩ := inactive _ _ r
    change (slot x,slot y) = (some (e.ctx (rows false)),none)
    rw [k,active _ _ l,ite_eq_right (by omega)]
  · obtain ⟨off,k⟩ := inactive _ _ l
    change (slot x,slot y) = (none,some (e.ctx (rows true)))
    rw [k,active _ _ r,ite_eq_right (by omega)]

theorem stable (r : Steps n (board e rows key) t) (hn : 3 ≤ n) (p : Reach t u) :
    readPort u = some (e.ctx (rows key)) := by
  obtain ⟨m,h,q⟩ := r.append p
  unfold readPort
  rw [unique_port e rows key q (hn.trans h)]
  cases key <;> rfl

theorem reachable : ∃ t, Reach (board e rows key) t ∧ readPort t = some (e.ctx (rows key)) := by
  have on (j) : Reach (gate e (rows j) true) (live e (rows j)) :=
    (Relation.ReflTransGen.single (first e _ true).1).tail (second e _).1
  have off (j) : slot (gate e (rows j) false) = none := (inactive _ _ (.start _)).2
  cases key
  · refine ⟨_,pair_lift (on false) (.refl : Reach (gate e (rows true) false) _),?_⟩
    simp [readPort,ports,pair,right,left,activated e _ .refl,off]
  · refine ⟨_,pair_lift (.refl : Reach (gate e (rows false) false) _) (on true),?_⟩
    simp [readPort,ports,pair,right,left,activated e _ .refl,off]

theorem flip_bit (j : Bool)
    (r : Steps n (board (book Blind.tags Blind.rules false) Blind.newHeap j) t)
    (hn : 3 ≤ n) (p : Reach t u) :
    readPort u = some (Blind.targetCtx j) ∧
    (readPort u).bind (decode Blind.tags) =
      Heap.tapeStep (Blind.rules false) false (Blind.raw j) := by
  have h := stable _ _ _ r hn p
  refine ⟨h,?_⟩
  rw [h,(Blind.correct j).2.1]
  exact decode_ctx (book Blind.tags Blind.rules false) (Blind.correct j).2.2

end Shield.Switch
