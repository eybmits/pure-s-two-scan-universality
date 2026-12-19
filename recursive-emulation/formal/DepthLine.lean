import DepthBranches

/-! A second, history-free innermost relation. At a tie, prefer a
child with a proper redex below its root to one with only a root
redex. Resolve all remaining ties nondeterministically. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
namespace Branch
variable {X : Type} {N p q n : Nat} {t u v l r a b : Term}
variable {h : X} {d : Bool} {C D : Cut} {s₀ : Sector X} {M : Protocol N X}
open Sector Cut

def deep : Term → Bool
  | s => false
  | app a b => !(nf a && nf b)

/-- A permission at a tie is determined by the two child subtrees
before contraction, without comparing their outputs or labels. -/
def eligible (N p : Nat) (child other : Term) :=
  ¬tie N p ∨ deep child=true ∨ deep other=false

inductive Line (N : Nat) : Nat → Term → Term → Prop
  | root {d : Nat} {a b x : Term} : nf (pair a b)=true → nf x=true →
      Line N d (pair a b ⋄ x) ((a ⋄ x) ⋄ (b ⋄ x))
  | left {d : Nat} {l v r : Term} : (priority N d=false ∨ nf r=true) →
      eligible N d l r → Line N (d+1) l v → Line N d (l ⋄ r) (v ⋄ r)
  | right {d : Nat} {l r v : Term} : (priority N d=true ∨ tie N d ∨ nf l=true) →
      eligible N d r l → Line N (d+1) r v → Line N d (l ⋄ r) (l ⋄ v)

theorem Line.race (m : Line N p t u) : Race N p t u := by
  induction m with
  | root a b => exact .root a b
  | left j _ _ ih => exact .left j ih
  | right j _ _ ih => exact .right j ih

theorem Line.phase (g : Line N p t u)
    (j : q % period N=p % period N) : Line N q t u := by
  induction g generalizing q with
  | root a b => exact .root a b
  | @left d _ _ _ a b _ ih =>
    refine .left (by unfold priority at *; rwa [j])
      (by unfold eligible tie at *; rwa [j]) (ih ?_)
    rw [Nat.add_mod q,Nat.add_mod d,j]
  | @right d _ _ _ a b _ ih =>
    refine .right (by unfold priority tie at *; rwa [j])
      (by unfold eligible tie at *; rwa [j]) (ih ?_)
    rw [Nat.add_mod q,Nat.add_mod d,j]

theorem shallow (h : nf t=true) : deep t=false := by
  cases t with
  | s => rfl
  | app a b =>
    simp only [nf,Bool.and_eq_true] at h
    simp [deep,h.1.2,h.2]

theorem eligL (j : strictL N p ∨ nf r=true) : eligible N p l r := by
  rcases j with h|h
  · exact .inl h.2
  · exact .inr (.inr (shallow h))

theorem eligR (j : priority N p=true ∨ nf l=true) : eligible N p r l := by
  rcases j with h|h
  · exact .inl (fun g => by rw [tie_pref g] at h; contradiction)
  · exact .inr (.inr (shallow h))

theorem Race.available (m : Race N p t u) : ∃ v, Line N p t v := by
  suffices ∀ x d, nf x=false → ∃ v, Line N d x v from this _ _ m.busy
  intro x
  induction x with
  | s => intro d h; contradiction
  | app l r ih jh =>
    intro d h
    have left (a : nf l=false) (j : priority N d=false ∨ nf r=true)
        (k : eligible N d l r) : ∃ v, Line N d (l ⋄ r) v :=
      let ⟨_,m⟩ := ih (d+1) a
      ⟨_,.left j k m⟩
    have right (a : nf r=false) (j : priority N d=true ∨ tie N d ∨ nf l=true)
        (k : eligible N d r l) : ∃ v, Line N d (l ⋄ r) v :=
      let ⟨_,m⟩ := jh (d+1) a
      ⟨_,.right j k m⟩
    cases a : nf l <;> cases b : nf r
    · by_cases j : tie N d
      · cases k : deep r
        · exact left a (.inl (tie_pref j)) (.inr (.inr k))
        · exact right b (.inr (.inl j)) (.inr (.inl k))
      cases k : priority N d
      · exact left a (.inl k) (.inl j)
      · exact right b (.inl k) (.inl j)
    · exact left a (.inr b) (eligL (.inr b))
    · exact right b (.inr (.inr a)) (eligR (.inr a))
    · have off : (TwoScans.Frames.root l r).isNone=false := by simpa [nf,a,b] using h
      unfold TwoScans.Frames.root at off
      split at off
      · exact ⟨_,.root a b⟩
      · contradiction

theorem forced_line (z : Forced N p t u) : Line N p t u := by
  obtain ⟨v,e⟩ := Race.available z.2.1
  exact z.2.2 _ e.race ▸ e

theorem different (m : Race N p t u) : t ≠ u := by
  induction m with
  | root => intro h; cases h
  | left _ _ ih | right _ _ ih => intro h; cases h; contradiction

theorem Race.atLeft (g : Race N (p+1) l v) (j : priority N p=false ∨ nf r=true) :
    Line N p (l ⋄ r) (v ⋄ r) ↔ eligible N p l r ∧ Line N (p+1) l v := by
  constructor
  · intro h
    cases h with
    | left _ a b => exact ⟨a,b⟩
    | right _ _ k => exact False.elim (different k.race rfl)
  · exact fun ⟨a,b⟩ => .left j a b

theorem Race.atRight (g : Race N (p+1) r v) (j : priority N p=true ∨ tie N p ∨ nf l=true) :
    Line N p (l ⋄ r) (l ⋄ v) ↔ eligible N p r l ∧ Line N (p+1) r v := by
  constructor
  · intro h
    cases h with
    | left _ _ k => exact False.elim (different k.race rfl)
    | right _ a b => exact ⟨a,b⟩
  · exact fun ⟨a,b⟩ => .right j a b

end Branch
end DepthS
