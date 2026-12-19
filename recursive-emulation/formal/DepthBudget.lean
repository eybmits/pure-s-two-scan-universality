import DepthFuel

/-! Accounting across arbitrary interleavings. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
namespace Branch
variable {X : Type} {N p q n : Nat} {t u v l r a b : Term}
variable {h : X} {d : Bool} {C D : Cut} {s₀ : Sector X} {M : Protocol N X}
open Sector Cut
variable {f : X → Bool → Nat}

theorem Fuel.balance (ok : M.Timed f) (z : Fuel M s₀ C p t n) (m : Race N p t u) :
    ∃ D k, Fuel M s₀ D p u k ∧ k+1+cost M f s₀ C = n+cost M f s₀ D := by
  induction z generalizing u with
  | fresh h d =>
    rw [(commitMove M h d).2.2 _ m]
    exact ⟨_,_,.done (.start (ok h d)),by simp [cost,bud,price]⟩
  | @done h d t C k g ih =>
    obtain ⟨v,rfl,a⟩ := m.onlyR g.forget.busy (.inl (at_two _))
    obtain ⟨_,_,b,c⟩ := ih a
    refine ⟨_,_,.done b,?_⟩
    rw [cost_arm M f h d g.forget.nonempty,cost_arm M f h d b.forget.nonempty]
    omega
  | split x y ih jh =>
    cases m with
    | root a _ => have := x.forget.busy; rw [a] at this; contradiction
    | left _ a =>
      obtain ⟨_,_,g,k⟩ := ih a
      exact ⟨_,_,.split g y,by simp only [cost,target,price]; omega⟩
    | right _ a =>
      obtain ⟨_,_,g,k⟩ := jh a
      exact ⟨_,_,.split x g,by simp only [cost,target,price]; omega⟩
  | silent f _ z _ => rw [f.2.2 _ m]; exact ⟨_,_,z,rfl⟩
  | left j g z ih =>
    obtain ⟨_,rfl,a⟩ := m.onlyL z.forget.busy j
    obtain ⟨_,_,b,c⟩ := ih a
    exact ⟨_,_,.left j g b,c⟩
  | right j g e z ih =>
    obtain ⟨_,rfl,a⟩ := m.onlyR z.forget.busy j
    obtain ⟨_,_,b,c⟩ := ih a
    exact ⟨_,_,.right j g e b,c⟩
  | shift j _ ih =>
    obtain ⟨_,_,b,c⟩ := ih (m.phase j.symm)
    exact ⟨_,_,.shift j b,c⟩

theorem cost_mono (M : Protocol N X) (f : X → Bool → Nat) (s : Sector X)
    (le : Includes C D) : cost M f s C ≤ cost M f s D := by
  induction C generalizing s D with
  | empty => simp [cost]
  | node l r ih jh =>
    cases D with
    | empty => have := le [] rfl; contradiction
    | node a b =>
      have i : Includes l a := fun w h => le (false::w) h
      have j : Includes r b := fun w h => le (true::w) h
      rw [cost,cost]
      exact Nat.add_le_add (Nat.add_le_add_left (ih _ i) _) (jh _ j)

def Run (N : Nat) (t : Term) (r : Nat → Term) :=
  r 0=t ∧ ∀ i, Race N 0 (r i) (r (i+1))

variable {run₀ : Nat → Term}

theorem Run.prefix (path : Run N t run₀) (j) : Reach N 0 t (run₀ j) := by
  induction j with
  | zero => rw [path.1]
  | succ j ih => exact ih.tail (path.2 j)

theorem Fuel.accounting (ok : M.Timed f) (z : Fuel M s₀ C 0 t n)
    (path : Run N t run₀) (j) :
    ∃ D k, Fuel M s₀ D 0 (run₀ j) k ∧
        j+k+cost M f s₀ C = n+cost M f s₀ D := by
  induction j with
  | zero => rw [path.1]; exact ⟨_,_,z,by omega⟩
  | succ j ih =>
    obtain ⟨_,_,g,h⟩ := ih
    obtain ⟨_,_,r,w⟩ := g.balance ok (path.2 j)
    exact ⟨_,_,r,by omega⟩

/-- No infinite sequence can stay within a finite collection of
histories. This holds without a fairness assumption. -/
theorem Align.escape (ok : M.Simulates) (z : Align M (.root h) C 0 t)
    (D : Cut) : ∃ B, ∀ run₀, Run N t run₀ →
      ∀ j ≥ B, ∃ w, visible N (run₀ j) w=true ∧ D.contains w=false := by
  obtain ⟨f,K⟩ := Protocol.clock ok
  obtain ⟨n,k⟩ := z.fuel
  refine ⟨n+cost M f (.root h) D+1,fun run₀ r j hj => ?_⟩
  obtain ⟨E,i,g,eq⟩ := k.accounting K r j
  by_contra opposite
  have incl : Includes E D := by
    intro w y
    cases b : D.contains w with
    | true => rfl
    | false => exact False.elim (opposite ⟨w,(g.forget.visible_iff w).trans y,b⟩)
  have := cost_mono M f (.root h) incl
  omega

end Branch
end DepthS
