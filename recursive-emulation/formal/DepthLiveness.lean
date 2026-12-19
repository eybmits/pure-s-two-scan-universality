import DepthBudget

/-! Every infinite physical execution follows at least one infinite
branch to arbitrary depth. It can also spend time on other branches.
There is no fairness assumption. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
namespace Branch
variable {X : Type} {N p q n : Nat} {t u v l r a b : Term}
variable {h : X} {d : Bool} {C D : Cut} {s₀ : Sector X} {M : Protocol N X}
open Sector Cut
variable {f : X → Bool → Nat}

def Cut.full : Nat → Cut
  | 0 => bud
  | n+1 => node (full n) (full n)

theorem Cut.full_iff (n : Nat) (w : List Bool) :
    (full n).contains w=true ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero =>
    cases w with
    | nil => simp [full,bud,contains]
    | cons b w => simp [full,bud,contains]
  | succ n ih =>
    cases w with
    | nil => simp [full,contains]
    | cons b w => simp [full,contains,ih]

theorem Cut.prefix (C : Cut) (w v : List Bool) (g : C.contains (w++v)=true) :
    C.contains w=true := by
  induction w generalizing C with
  | nil =>
    cases C with
    | empty => simp [contains] at g
    | node => rfl
  | cons d w ih =>
    cases C with
    | empty => simp [contains] at g
    | node l r => exact ih (if d then r else l) g

def Above (P : List Bool → Prop) (w : List Bool) :=
  ∀ n, ∃ v : List Bool, n ≤ v.length ∧ P (w++v)

theorem Above.child {P w} (g : Above P w) : ∃ b, Above P (w++[b]) := by
  by_contra opposite
  have no (b : Bool) : ¬ Above P (w++[b]) := fun h => opposite ⟨b,h⟩
  have bound (b) : ∃ n, ∀ v : List Bool, n ≤ v.length → ¬P ((w++[b])++v) := by
    obtain ⟨n,k⟩ := Classical.not_forall.mp (no b)
    exact ⟨n,fun v le z => k ⟨v,le,z⟩⟩
  obtain ⟨a,u⟩ := bound false
  obtain ⟨b,v⟩ := bound true
  obtain ⟨(_|⟨d,r⟩),le,z⟩ := g (a+b+1)
  · simp at le
  rw [List.length_cons] at le
  cases d
  · exact u r (by omega) (by simpa using z)
  · exact v r (by omega) (by simpa using z)

def stem (β : Nat → Bool) : Nat → List Bool
  | 0 => []
  | n+1 => stem β n ++ [β n]

@[simp] theorem stem_length (β n) : (stem β n).length=n := by
  induction n <;> simp [stem, *]

theorem Above.branch {P} (g : Above P []) (pref : ∀ w v, P (w++v) → P w) :
    ∃ β, ∀ n, P (stem β n) := by
  let next (w : {w // Above P w}) := Classical.choose w.property.child
  let extend (w : {w // Above P w}) : {w // Above P w} :=
    ⟨w.val++[next w], Classical.choose_spec w.property.child⟩
  let chain (n : Nat) := extend^[n] ⟨[],g⟩
  let β (n) := next (chain n)
  have e (n) : stem β n=(chain n).val := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [stem,ih,show chain (n+1)=extend (chain n) from Function.iterate_succ_apply' ..]
  refine ⟨β,fun n => ?_⟩
  rw [e]
  obtain ⟨v,_,x⟩ := (chain n).property 0
  exact pref _ _ x

def seen (N : Nat) (r : Nat → Term) (w : List Bool) := ∃ i, visible N (r i) w=true

variable {r₀ : Nat → Term}

theorem Align.infinite (ok : M.Simulates) (z : Align M (.root h) C 0 t)
    (path : Run N t r₀) : ∃ β, ∀ n, seen N r₀ (stem β n) := by
  have large : Above (seen N r₀) [] := by
    intro n
    obtain ⟨j,b⟩ := z.escape ok (full n)
    obtain ⟨v,g,k⟩ := b r₀ path j le_rfl
    have len : ¬v.length ≤ n := by rw [←full_iff,k]; decide
    exact ⟨v,by omega,j,g⟩
  refine large.branch ?_
  rintro w v ⟨i,a⟩
  obtain ⟨_,m,_⟩ := z.path ok (path.prefix i)
  rw [m.visible_iff] at a
  exact ⟨_,(m.visible_iff w).trans (Cut.prefix _ _ _ a)⟩

theorem Align.permanent (ok : M.Simulates) (z : Align M (.root h) C 0 t)
    (path : Reach N 0 t u) (w) (old : visible N t w=true) : visible N u w=true := by
  obtain ⟨_,m,k⟩ := z.path ok path
  exact (m.visible_iff w).trans (grows_iff.mp k w ((z.visible_iff w).symm.trans old))

end Branch
end DepthS
