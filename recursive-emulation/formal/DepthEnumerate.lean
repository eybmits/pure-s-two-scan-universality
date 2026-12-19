import DepthUniversal
import ShieldRE
import DirectReader

/-! Primitive-recursive enumeration of strategy-constrained paths.
The phase is part of each single-step judgement. A separate path
judgement starts at the root and can append only a phase-zero step. -/
namespace DepthS.Generation
open TwoScans TwoScans.Term TwoScans.Automata TwoScans.Frames
open DirectReader (normalFold normalFold_run)
open Shield.Universal (code code_inj)
open Shield.Universal.Enumeration (Entry tag join)
local infixl:70 " ⋄ " => Term.app

variable {Q : Type} {N : Nat}

abbrev State (Q : Type) := Q × (Fin 4 × Bool)
abbrev Data (Q : Type) := Entry (State Q)
abbrev Phase (N : Nat) := Fin (period N)
abbrev Edge (N : Nat) (Q : Type) := (Option (Phase N)) × Data Q × Data Q

def pos (N d : Nat) : Phase N := ⟨d % period N,Nat.mod_lt _ (by unfold period; omega)⟩

theorem at_pos (N d : Nat) (t : Term) : contract N (pos N d) t = contract N d t :=
  period_step (by simp [pos]) t

theorem prio (N d : Nat) : priority N (pos N d) = priority N d := by simp [priority,pos]

theorem next_pos (N d : Nat) : pos N ((pos N d).val+1)=pos N (d+1) := by
  apply Fin.ext
  exact Nat.mod_add_mod _ _ _

def RelationAt (N : Nat) : Option (Phase N) → Term → Term → Prop
  | none, t, u => ∃ j, run N 0 j t = u
  | some d, t, u => contract N d t = some u

def fold (A : Fold Q) := A.zip normalFold
def node (A : Fold Q) (t : Term) := tag (fold A) t
def combine (A : Fold Q) := join (fold A)
def good (p : Data Q) := p.2.2.2

@[simp] theorem normal (A : Fold Q) (t : Term) : good (node A t) = nf t := by
  simp [good,node,tag,fold,Fold.zip_run,normalFold_run]

def line (A : Fold Q) (k : Option (Phase N)) (t u : Term) : Edge N Q :=
  (k,node A t,node A u)

def Valid (A : Fold Q) (e : Edge N Q) :=
  ∃ k a b, e=line A k a b ∧ RelationAt N k a b

def offer (a : Bool) (e : Edge N Q) : List (Edge N Q) := if a then [e] else []

@[simp] theorem mem_offer {e f : Edge N Q} {a : Bool} :
    e ∈ offer a f ↔ a=true ∧ e=f := by cases a <;> simp [offer]

def liftOK (side : Bool) (d : Phase N) (k : Option (Phase N)) (n : Bool) :=
  decide (k = some (pos N (d.val+1))) && (decide (priority N d = side) || n)

def atZero (i j : Option (Phase N)) :=
  decide (i=none ∧ j=some (pos N 0))

theorem lift_iff {d : Phase N} {side n : Bool} {k} :
    liftOK side d k n=true ↔ k=some (pos N (d.val+1)) ∧ (priority N d=side ∨ n=true) := by
  rw [liftOK,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_iff,decide_eq_true_iff]

theorem zero_iff {i j : Option (Phase N)} :
    atZero i j=true ↔ i=none ∧ j=some (pos N 0) := by
  rw [atZero,decide_eq_true_iff]

def next (A : Fold Q) (d : Phase N) (p q r : Edge N Q) : List (Edge N Q) :=
  let x := p.2.1
  let y := q.2.1
  let z := r.2.1
  let f := combine A
  let u := f x y
  [p,(none,u,u)] ++
  offer (good x && good y && good z)
    (some d, f (f (f (node A s) x) y) z, f (f x z) (f y z)) ++
  offer (liftOK false d p.1 (good y)) (some d,u,f p.2.2 y) ++
  offer (liftOK true d q.1 (good x)) (some d,u,f x q.2.2) ++
  offer (atZero p.1 q.1 && decide (p.2.2.1 = y.1)) (none,x,q.2.2)

variable (A : Fold Q)
theorem advance (d : Phase N) {p q r e : Edge N Q} (hp : Valid A p) (hq : Valid A q)
    (hr : Valid A r) (he : e ∈ next A d p q r) : Valid A e := by
  obtain ⟨i,a,b,rfl,ab⟩ := hp
  obtain ⟨j,c,u,rfl,cu⟩ := hq
  obtain ⟨k,x,y,rfl,_⟩ := hr
  simp only [next,line,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,mem_offer,normal,
    Bool.and_eq_true,lift_iff,zero_iff] at he
  rcases he with ((((rfl|rfl)|⟨⟨⟨na,nc⟩,nx⟩,rfl⟩)|⟨⟨rfl,z⟩,rfl⟩)|⟨⟨rfl,z⟩,rfl⟩)|⟨⟨⟨rfl,rfl⟩,t⟩,rfl⟩
  · exact ⟨i,a,b,rfl,ab⟩
  · exact ⟨none,a ⋄ c,a ⋄ c,rfl,0,rfl⟩
  · exact ⟨some d,DirectS.pair a c ⋄ x,(a ⋄ x) ⋄ (c ⋄ x),rfl,
      rootStep N d (by simp [na,nc]) nx⟩
  · change contract N _ a = some b at ab
    rw [at_pos] at ab
    exact ⟨some d,a ⋄ c,b ⋄ c,rfl,leftStep z ab⟩
  · change contract N _ c = some u at cu
    rw [at_pos] at cu
    exact ⟨some d,a ⋄ c,a ⋄ u,rfl,rightStep z cu⟩
  · have eq := of_decide_eq_true t
    cases code_inj (show code b=code c from eq)
    change contract N _ b=some u at cu
    rw [at_pos] at cu
    obtain ⟨n,h⟩ := ab
    exact ⟨none,a,u,rfl,n+1,by rw [run_succ,h,cu]; rfl⟩

end DepthS.Generation
