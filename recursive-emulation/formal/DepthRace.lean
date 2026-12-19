import DepthSingle

/-! A one-site relaxation of the depth order. At depths congruent to
one, either non-normal child may be chosen. Every other decision is
unchanged. No syntactic test for an instruction or fork is involved. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app

def tie (N p : Nat) := p % period N = 1
def strictL (N p : Nat) := priority N p = false ∧ ¬tie N p

variable {N p q d : Nat} {t u v l r a b x y : Term}

theorem sl_small (N : Nat) {d : Nat} (h : d < 128) :
    strictL N d ↔ (rightFirst d = false ∧ d ≠ 1) := by
  have sm : d < period N := by unfold period; omega
  unfold strictL tie
  rw [pref_small _ h, Nat.mod_eq_of_lt sm]

theorem sl_big {N d : Nat} (h : 64 ≤ d) (lt : d < period N) : strictL N d :=
  ⟨pref_big h lt, by unfold tie; rw [Nat.mod_eq_of_lt lt]; omega⟩

theorem tie_pref (h : tie N p) : priority N p=false := by
  unfold priority
  rw [show p % period N=1 from h]
  rfl

theorem tie_one (N : Nat) : tie N 1 := Nat.mod_eq_of_lt (by unfold period; omega)

inductive Race (N : Nat) : Nat → Term → Term → Prop
  | root {d : Nat} {a b x : Term} : nf (pair a b)=true → nf x=true →
      Race N d (pair a b ⋄ x) ((a ⋄ x) ⋄ (b ⋄ x))
  | left {d : Nat} {l v r : Term} : (priority N d=false ∨ nf r=true) →
      Race N (d+1) l v → Race N d (l ⋄ r) (v ⋄ r)
  | right {d : Nat} {l r v : Term} : (priority N d=true ∨ tie N d ∨ nf l=true) →
      Race N (d+1) r v → Race N d (l ⋄ r) (l ⋄ v)

theorem Race.inner (h : Race N p t u) : Inner t u := by
  induction h with
  | root a b => exact .root a b
  | left _ _ ih => exact .left _ ih
  | right _ _ ih => exact .right _ ih

theorem Race.busy (h : Race N p t u) : nf t=false := by
  induction h with
  | root => exact nf_redex ..
  | left _ _ ih => simp [nf,ih]
  | right _ _ ih => simp [nf,ih]

theorem Race.phase (h : Race N p t u)
    (j : q % period N=p % period N) : Race N q t u := by
  induction h generalizing q with
  | root a b => exact .root a b
  | @left d _ _ _ a _ ih =>
    refine .left (by unfold priority at *; rwa [j]) (ih ?_)
    rw [Nat.add_mod q,Nat.add_mod d,j]
  | @right d _ _ _ a _ ih =>
    refine .right (by unfold priority tie at *; rwa [j]) (ih ?_)
    rw [Nat.add_mod q,Nat.add_mod d,j]

theorem Race.onlyL (h : Race N p (l ⋄ r) t) (nl : nf l=false)
    (j : strictL N p ∨ nf r=true) :
    ∃ v, t = v ⋄ r ∧ Race N (p+1) l v := by
  cases h with
  | root a _ => rw [a] at nl; contradiction
  | left _ y => exact ⟨_,rfl,y⟩
  | right g y =>
    rcases j with ⟨a,b⟩|c
    · simp [nl,a,b] at g
    · rw [y.busy] at c; contradiction

theorem Race.onlyR (h : Race N p (l ⋄ r) t) (nr : nf r=false)
    (j : priority N p=true ∨ nf l=true) :
    ∃ v, t = l ⋄ v ∧ Race N (p+1) r v := by
  cases h with
  | root _ b => rw [b] at nr; contradiction
  | left g y =>
    rcases j with a|a
    · simp [nr,a] at g
    · rw [y.busy] at a; contradiction
  | right _ y => exact ⟨_,rfl,y⟩

def Forced (N p : Nat) (t u : Term) :=
  contract N p t = some u ∧ Race N p t u ∧ ∀ v, Race N p t v → v=u

theorem forceRoot (N p : Nat) (h : nf (pair a b)=true) (k : nf x=true) :
    Forced N p (pair a b ⋄ x) ((a ⋄ x) ⋄ (b ⋄ x)) := by
  refine ⟨rootStep N p h k,.root h k,?_⟩
  intro v g
  cases g with
  | root => rfl
  | left _ m => rw [m.busy] at h; contradiction
  | right _ m => rw [m.busy] at k; contradiction

theorem relax (h : strictL N p ∨ nf r=true) : priority N p=false ∨ nf r=true :=
  h.imp And.left id
theorem allowR (h : priority N p=true ∨ nf l=true) :
    priority N p=true ∨ tie N p ∨ nf l=true := h.imp id Or.inr

theorem forceLeft (nr : nf r=true) (h : Forced N (p+1) l v) :
    Forced N p (l ⋄ r) (v ⋄ r) := by
  refine ⟨leftStep (.inr nr) h.1,.left (.inr nr) h.2.1,fun t m => ?_⟩
  obtain ⟨u,rfl,g⟩ := m.onlyL h.2.1.busy (.inr nr)
  rw [h.2.2 _ g]

theorem forceRight (nl : nf l=true) (h : Forced N (p+1) r v) :
    Forced N p (l ⋄ r) (l ⋄ v) := by
  refine ⟨rightStep (.inr nl) h.1,.right (.inr (.inr nl)) h.2.1,fun t m => ?_⟩
  obtain ⟨u,rfl,g⟩ := m.onlyR h.2.1.busy (.inr nl)
  rw [h.2.2 _ g]

end DepthS
