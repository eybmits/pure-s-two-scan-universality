import DepthHead

/-! Any regular target has a uniform bound for first hits over this
whole family of leftmost-outermost orbits. This is a finite-state
factorization for each fixed target. It gives no algorithm for computing
the bound from an arbitrary automaton. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
open TwoScans.Automata
namespace Head
open Live.HeadOrder (run)
local notation "lo" => Live.HeadOrder.contract
open Expr
local infixl:70 " ◇ " => Expr.ap

variable {A : Type} (f : Fold A) (acc : A → Bool) {σ τ : Val}

def summary (σ : Val) (i : Fin 7) := f.run (σ i)

theorem substitute (e : summary f σ = summary f τ) (t : Expr) :
    f.run (ev σ t) = f.run (ev τ t) := by
  induction t with
  | atomS => rfl
  | var i => exact congrFun e i
  | ap l r ih jh => rw [ev,ev,Fold.run,Fold.run,ih,jh]

theorem same_trace (hs : Valid σ) (ht : Valid τ) (e : summary f σ = summary f τ) (i : Nat) :
    f.run (Live.HeadOrder.run (ev σ start) i) = f.run (Live.HeadOrder.run (ev τ start) i) := by
  obtain ⟨t,_,g⟩ := uniform i
  rw [g σ hs,g τ ht,substitute f e]

private theorem common {I : Type} (P : I → Nat → Prop) (xs : List I) :
    ∃ B, ∀ i ∈ xs, (∃ j, P i j) → ∃ j ≤ B, P i j := by
  classical
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons a xs ih =>
    obtain ⟨B,h⟩ := ih
    by_cases q : ∃ j, P a j
    · obtain ⟨k,p⟩ := q
      refine ⟨max B k,fun i hi r => ?_⟩
      rcases List.mem_cons.mp hi with rfl|u
      · exact ⟨_,Nat.le_max_right ..,p⟩
      · obtain ⟨j,l,hj⟩ := h i u r
        exact ⟨j,le_trans l (Nat.le_max_left ..),hj⟩
    · refine ⟨B,fun i hi r => ?_⟩
      rcases List.mem_cons.mp hi with rfl|u
      · contradiction
      · exact h i u r

theorem deadline [FinStates A] :
    ∃ B, ∀ σ, Valid σ →
      (∃ i, acc (f.run (Live.HeadOrder.run (ev σ start) i)) = true) →
      ∃ i ≤ B, acc (f.run (Live.HeadOrder.run (ev σ start) i)) = true := by
  classical
  let _ : Inhabited A := ⟨f.leaf⟩
  let P (k : Fin 7 → A) (i : Nat) := ∃ σ, Valid σ ∧ summary f σ = k ∧
    acc (f.run (Live.HeadOrder.run (ev σ start) i)) = true
  obtain ⟨B,h⟩ := common P FinStates.enum
  refine ⟨B,fun σ hs => ?_⟩
  rintro ⟨i,hi⟩
  obtain ⟨j,l,τ,ht,e,m⟩ := h (summary f σ) (FinStates.covers _) ⟨i,σ,hs,rfl,hi⟩
  exact ⟨j,l,by rw [← same_trace f ht hs e]; exact m⟩

end Head
end DepthS
