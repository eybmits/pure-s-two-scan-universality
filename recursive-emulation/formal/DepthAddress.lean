import DepthOrder

/-! A tree-independent presentation of the serial evaluator. Its choice is the
first ordinary redex in one fixed order on finite addresses. No normality test
or other subtree annotation is needed in the equivalent postorder traversal. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app

namespace Address

abbrev Path := List Bool

/-- False goes left, true goes right. A terminal symbol follows both directions. -/
def Before (N d : Nat) : Path → Path → Prop
  | _, [] => True
  | [], _::_ => False
  | a::p, b::q => if a=b then Before N (d+1) p q else a = priority N d

variable {N d : Nat} {p q w : Path} {t u v l r : Term}

theorem refl (N d : Nat) (p : Path) : Before N d p p := by
  induction p generalizing d with
  | nil => trivial
  | cons a p ih => simp [Before,ih]

theorem total (N d : Nat) (p q : Path) : Before N d p q ∨ Before N d q p := by
  induction p generalizing d q with
  | nil => exact .inr (by cases q <;> trivial)
  | cons a p ih =>
    cases q with
    | nil => exact .inl trivial
    | cons b q =>
      by_cases e : a=b
      · subst b; simpa [Before] using ih (d+1) q
      · cases a <;> cases b <;> cases h : priority N d <;> simp_all [Before]

theorem antisymm (a : Before N d p q) (b : Before N d q p) : p=q := by
  induction p generalizing d q with
  | nil => cases q <;> simp_all [Before]
  | cons x p ih =>
    cases q with
    | nil => contradiction
    | cons y q =>
      by_cases e : x=y
      · subst y
        simp only [Before,↓reduceIte] at a b
        rw [ih a b]
      · simp only [Before,ite_eq_right e,ite_eq_right (Ne.symm e)] at a b
        exact (e (a.trans b.symm)).elim

theorem trans (a : Before N d p q) (b : Before N d q w) : Before N d p w := by
  induction p generalizing d q w with
  | nil => cases q <;> cases w <;> simp_all [Before]
  | cons x p ih =>
    cases w with
    | nil => trivial
    | cons z w =>
      cases q with
      | nil => contradiction
      | cons y q =>
        by_cases e : x=y
        · subst y
          simp only [Before,↓reduceIte] at a
          by_cases f : x=z
          · subst z
            simp only [Before,↓reduceIte] at b ⊢
            exact ih a b
          · simpa only [Before,ite_eq_right f] using b
        · simp only [Before,ite_eq_right e] at a
          by_cases f : x=z
          · subst z
            simp only [Before,ite_eq_right (Ne.symm e)] at b
            exact (e (a.trans b.symm)).elim
          · simp only [Before,ite_eq_right f]; exact a

/-- All redexes, including outer ones, with the result of contracting just that site. -/
inductive Site : Term → Path → Term → Prop
  | root (a b x : Term) : Site (pair a b ⋄ x) [] ((a ⋄ x) ⋄ (b ⋄ x))
  | left {l u : Term} {p : Path} (r : Term) : Site l p u → Site (l ⋄ r) (false::p) (u ⋄ r)
  | right {r u : Term} {p : Path} (l : Term) : Site r p u → Site (l ⋄ r) (true::p) (l ⋄ u)

theorem sites : Step t u ↔ ∃ p, Site t p u := by
  constructor
  · intro h
    induction h with
    | root => exact ⟨_,.root ..⟩
    | left r _ ih =>
      obtain ⟨p,hp⟩ := ih
      exact ⟨_,.left r hp⟩
    | right l _ ih =>
      obtain ⟨p,hp⟩ := ih
      exact ⟨_,.right l hp⟩
  · rintro ⟨p,h⟩
    induction h with
    | root => exact .root ..
    | left r _ ih => exact .left r ih
    | right l _ ih => exact .right l ih

theorem Site.unique (h : Site t p u) (k : Site t p v) : u=v := by
  induction h generalizing v with
  | root => cases k; rfl
  | left r _ ih => cases k with | left _ j => rw [ih j]
  | right l _ ih => cases k with | right _ j => rw [ih j]

theorem Site.busy (h : Site t p u) : nf t = false := by
  induction h with
  | root => rfl
  | left _ _ ih => simp [nf,ih]
  | right _ _ ih => simp [nf,ih]

def First (N d : Nat) (t u : Term) : Prop :=
  ∃ p, Site t p u ∧ ∀ q v, Site t q v → Before N d p q

theorem First.unique (h : First N d t u) (k : First N d t v) : u=v := by
  obtain ⟨p,a,i⟩ := h
  obtain ⟨q,b,j⟩ := k
  have e := antisymm (i _ _ b) (j _ _ a)
  subst q
  exact a.unique b


theorem picked (e : contract N d t = some u) : First N d t u := by
  induction t generalizing d u with
  | s => contradiction
  | app l r ih jh =>
    rw [contract] at e
    split at e
    · rename_i h
      obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
      unfold root at e
      split at e
      · cases e
        refine ⟨[],.root ..,?_⟩
        intro q v k
        cases k with
        | root => trivial
        | left _ k => simp [k.busy] at hl
        | right _ k => simp [k.busy] at hr
      · contradiction
    · split at e
      · rename_i p
        obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp e
        obtain ⟨w,hw,least⟩ := jh hv
        refine ⟨_,.right _ hw,?_⟩
        intro q x k
        cases k with
        | root => trivial
        | left _ k =>
          have pr : priority N d = true := by simpa [k.busy,active hv] using p
          simp [Before,pr]
        | right _ k => simpa [Before] using least _ _ k
      · rename_i p
        obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp e
        obtain ⟨w,hw,least⟩ := ih hv
        refine ⟨_,.left _ hw,?_⟩
        intro q x k
        cases k with
        | root => trivial
        | left _ k => simpa [Before] using least _ _ k
        | right _ k =>
          have pr : priority N d = false := by simpa [k.busy,active hv] using p
          simp [Before,pr]

/-- Minimize over every ordinary redex, with no restriction to innermost sites. -/
theorem first_iff : contract N d t = some u ↔ First N d t u := by
  refine ⟨picked,fun h => ?_⟩
  cases e : contract N d t with
  | none =>
    obtain ⟨p,hp,_⟩ := h
    have := stopping N d t
    rw [e,hp.busy] at this
    contradiction
  | some v => rw [h.unique (picked e)]

/-- Try both children in a fixed order and then the root. No call to nf. -/
def visit (N d : Nat) : Term → Option Term
  | s => none
  | app l r =>
    let a := fun _ : Unit => (visit N (d+1) l).map (fun v => v ⋄ r)
    let b := fun _ : Unit => (visit N (d+1) r).map (app l)
    if priority N d then b () <|> a () <|> root l r
    else a () <|> b () <|> root l r

theorem postorder (N d : Nat) (t : Term) : visit N d t = contract N d t := by
  induction t generalizing d with
  | s => rfl
  | app l r ih jh =>
    rw [visit,contract,ih,jh,← stopping N (d+1) l,← stopping N (d+1) r]
    cases priority N d <;> cases contract N (d+1) l <;>
      cases contract N (d+1) r <;> rfl

end Address
end DepthS
