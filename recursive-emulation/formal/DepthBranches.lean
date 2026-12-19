import DepthRealize

/-! Infinite-trace adequacy, including may and must observations.
The event is just a fixed substring of the ordinary raw prefix code. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
namespace Branch
variable {X : Type} {N p q n : Nat} {t u v l r a b : Term}
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
local notation "Key" => Desc.Tag Q Γ
open DirectMemory.Compiled (resultTag)
open Live.Stream (Token)
open Shield.Universal (code)
namespace Machine₂
variable (m : Machine₂ Q Γ) (x : Tape Q Γ)

theorem infinite_cuts (P : List Bool → Prop) :
    (∃ r, Run m.slots (m.seed x) r ∧ ∀ w, seen m.slots r w ↔ P w) ↔ InfiniteTree P :=
  (m.compiler.start x).realize m.compiler.simulates P

theorem single_branch (β : Nat → Bool) :
    ∃ r, Run m.slots (m.seed x) r ∧ ∀ w, seen m.slots r w ↔ w=stem β w.length :=
  (m.compiler.start x).stream m.compiler.simulates β

theorem all_branches :
    ∃ r, Run m.slots (m.seed x) r ∧ ∀ w, seen m.slots r w := by
  obtain ⟨r,k,g⟩ := (m.infinite_cuts x (fun _ => True)).mpr
    ⟨fun _ _ _ => trivial,fun i => ⟨List.replicate i false,by simp,trivial⟩⟩
  exact ⟨_,k,fun w => (g w).mpr trivial⟩

theorem branch_of {r} (k : Run m.slots (m.seed x) r) :
    ∃ β, ∀ n, seen m.slots r (stem β n) :=
  (m.compiler.start x).infinite m.compiler.simulates k

theorem exact_at (β : Nat → Bool) {r} (k : Run m.slots (m.seed x) r)
    (trace : ∀ w, seen m.slots r w ↔ w=stem β w.length) (a : Token) :
    (∃ j, mark a <:+: code (r j)) ↔ ∃ n, m.token x (stem β n) (β n)=a := by
  constructor
  · rintro ⟨j,g⟩
    obtain ⟨w,d,v,h⟩ := (m.raw x (k.prefix j) a).mp g
    have e := (trace _).mp ⟨_,v⟩
    rw [List.length_append,List.length_singleton,stem] at e
    have t : w=stem β w.length := List.append_inj_left e (by simp)
    have y : d=β w.length := (List.cons.inj (List.append_inj_right e (by simp))).1
    exact ⟨w.length,by rw [←t,←y,h]⟩
  · rintro ⟨n,g⟩
    obtain ⟨j,v⟩ := (trace (stem β (n+1))).mpr (by rw [stem_length])
    rw [stem] at v
    exact ⟨_,(m.raw x (k.prefix j) a).mpr ⟨_,_,v,g⟩⟩

theorem may (a : Token) :
    (∃ r, Run m.slots (m.seed x) r ∧ ∃ j, mark a <:+: code (r j)) ↔
      ∃ w d, m.token x w d=a := by
  constructor
  · rintro ⟨_,k,j,g⟩
    obtain ⟨w,d,_,eq⟩ := (m.raw x (k.prefix j) a).mp g
    exact ⟨w,d,eq⟩
  · rintro ⟨w,d,g⟩
    obtain ⟨r,k,all⟩ := m.all_branches x
    obtain ⟨j,v⟩ := all (w++[d])
    exact ⟨_,k,j,(m.raw x (k.prefix j) a).mpr ⟨w,d,v,g⟩⟩

theorem must (a : Token) :
    (∀ r, Run m.slots (m.seed x) r → ∃ j, mark a <:+: code (r j)) ↔
      ∀ β, ∃ n, m.token x (stem β n) (β n)=a := by
  constructor
  · intro all β
    obtain ⟨r,k,g⟩ := m.single_branch x β
    exact (m.exact_at x β k g a).mp (all r k)
  · intro all r k
    obtain ⟨β,e⟩ := m.branch_of x k
    obtain ⟨n,g⟩ := all β
    obtain ⟨j,h⟩ := e (n+1)
    rw [stem] at h
    exact ⟨j,(m.raw x (k.prefix j) a).mpr ⟨_,_,h,g⟩⟩

theorem permanent {r} (k : Run m.slots (m.seed x) r) {i j : Nat} (le : i ≤ j)
    (a : Token) (g : mark a <:+: code (r i)) : mark a <:+: code (r j) := by
  obtain ⟨w,d,v,h⟩ := (m.raw x (k.prefix i) a).mp g
  obtain ⟨C,z⟩ := m.at_state x (k.prefix i)
  have path : Reach m.slots 0 (r i) (r j) := by
    induction le with
    | refl => exact .refl
    | step _ ih => exact ih.tail (k.2 _)
  exact (m.raw x (k.prefix j) a).mpr ⟨w,d,z.permanent m.compiler.simulates path _ v,h⟩

end Machine₂
end Branch
end DepthS
