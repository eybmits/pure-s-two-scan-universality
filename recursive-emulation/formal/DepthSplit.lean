import DepthComplete
import ShieldCopier

/-! Address-based scheduling over pure leaf growth. For every fixed finite
address automaton, even a different replacement tree at each automaton
state gives a regular hit set for every regular detector. -/
namespace DepthS.Split
open TwoScans TwoScans.Term TwoScans.Automata
open Shield.Universal.Copier (coded coded_pr first_visit)
variable {I Q : Type}

/-- The address is read once from the root. A branch preference depends
only on the current state. Each leaf is eligible for expansion. -/
structure Order (I : Type) where
  first : I → Bool
  descend : I → Bool → I

variable (R : Order I) (g : I → Term) (A : Fold Q)

def step (i : I) : Term → Term
  | s => g i
  | app l r => if R.first i
    then app l (step (R.descend i true) r)
    else app (step (R.descend i false) l) r

abbrev Tip (I Q : Type) := I × (Q → Q)

def wrap (f : Q → Q) (t : Tip I Q) : Tip I Q := (t.1,f ∘ t.2)

/-- A fold stores the ordinary detector state and, for each incoming
address state, the position state and detector context at the chosen leaf. -/
def track : Fold (Q × (I → Tip I Q)) :=
  ⟨(A.leaf,fun i => (i,id)),fun l r =>
    (A.fork l.1 r.1,fun i => if R.first i
      then wrap (A.fork l.1) (r.2 (R.descend i true))
      else wrap (fun x => A.fork x r.1) (l.2 (R.descend i false)))⟩

def tip (i : I) (t : Term) := ((track R A).run t).2 i

theorem state (t : Term) : ((track R A).run t).1 = A.run t := by
  induction t with
  | s => rfl
  | app l r ih jh =>
    change A.fork _ _ = _
    rw [ih,jh]; rfl

theorem below (i : I) (l r : Term) :
    tip R A i (app l r) = if R.first i
      then wrap (A.fork (A.run l)) (tip R A (R.descend i true) r)
      else wrap (fun x => A.fork x (A.run r)) (tip R A (R.descend i false) l) := by
  rw [← state R A l,← state R A r]; rfl

theorem evaluate (i : I) (t : Term) : (tip R A i t).2 A.leaf = A.run t := by
  induction t generalizing i with
  | s => rfl
  | app l r ih jh =>
    rw [below]
    cases e : R.first i <;> simp [wrap,ih,jh,Fold.run]

def advance (q : Tip I Q) : Tip I Q := wrap q.2 (tip R A q.1 (g q.1))

theorem wrapped (f : Q → Q) (q : Tip I Q) :
    advance R g A (wrap f q) = wrap f (advance R g A q) := rfl

theorem evolve (i : I) (t : Term) :
    tip R A i (step R g i t) = advance R g A (tip R A i t) := by
  induction t generalizing i with
  | s => rfl
  | app l r ih jh =>
    cases e : R.first i <;> simp [step,e,below,wrapped,ih,jh]

theorem orbit (i : I) (t : Term) (n : Nat) :
    ((advance R g A)^[n] (tip R A i t)).2 A.leaf = A.run ((step R g i)^[n] t) := by
  have p : (advance R g A)^[n] (tip R A i t) = tip R A i ((step R g i)^[n] t) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,evolve]
  rw [p,evaluate]

def eventual (i : I) (L : Term → Prop) (t : Term) :=
  ∃ n : Nat, L ((step R g i)^[n] t)

variable [si : FinStates I]

theorem bounded {L : Term → Prop} (h : Regular L) :
    ∃ B, ∀ (R : Order I) g i t,
      eventual R g i L t ↔ ∃ n < B, L ((step R g i)^[n] t) := by
  classical
  obtain ⟨Q,sq,A,f,ok⟩ := h
  let : Fintype I := Fintype.ofList si.enum si.covers
  let : Fintype Q := Fintype.ofList sq.enum sq.covers
  refine ⟨Fintype.card (Tip I Q), fun R g i t => ⟨?_,?_⟩⟩
  · rintro ⟨n,hn⟩
    obtain ⟨k,lt,eq⟩ := first_visit (advance R g A) (tip R A i t) n
    exact ⟨k,lt,(ok _).mp (by rw [←orbit,eq,orbit]; exact (ok _).mpr hn)⟩
  · rintro ⟨n,_,hn⟩
    exact ⟨n,hn⟩

theorem regular (i : I) {L : Term → Prop} (h : Regular L) : Regular (eventual R g i L) := by
  classical
  obtain ⟨Q,sq,A,f,ok⟩ := h
  let : Inhabited I := ⟨i⟩
  let : Inhabited Q := ⟨A.leaf⟩
  let : FinStates Q := sq
  refine ⟨_,inferInstance,track R A,
    (fun z => decide (∃ n : Nat, f (((advance R g A)^[n] (z.2 i)).2 A.leaf) = true)),?_⟩
  intro t
  rw [decide_eq_true_iff]
  exact exists_congr fun n => by
    change f (((advance R g A)^[n] (tip R A i t)).2 A.leaf)=true ↔ _
    rw [orbit,ok]

theorem separation {N d} (h : Hard N d) (i : I) {L : Term → Prop} (reg : Regular L) :
    ¬ (Hit N ≤₀ coded (eventual R g i L)) :=
  fun reduced => h.undecidable (ComputablePred.computable_of_manyOneReducible
    reduced (coded_pr (regular R g i reg)).computablePred)

def periodic (N : Nat) : Order (Fin (period N)) :=
  ⟨fun d => priority N d.val,fun d _ => Generation.pos N (d.val+1)⟩

def split (N : Nat) := step (periodic N) (fun _ => app s s) (Generation.pos N 0)

theorem same_order :
    ∃ N, ¬ ComputablePred (Hit N) ∧
      ∀ L : Term → Prop, Regular L →
        PrimrecPred (coded (fun t => ∃ j : Nat, L ((split N)^[j] t))) := by
  obtain ⟨N,d,h⟩ := one_dictionary
  exact ⟨N,h.undecidable,fun _ reg =>
    coded_pr (regular (periodic N) (fun _ => app s s) (Generation.pos N 0) reg)⟩

end DepthS.Split
