import DepthTime

/-! Quadratic bounds with the same leading coefficient for every tape. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
namespace Codebook
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
variable (e : Codebook Q Γ)
variable {x y t a b : Term}
local notation "Key" => Desc.Tag Q Γ
variable (v : Tape Q Γ)

omit [DecidableEq Q] [DecidableEq Γ] in
theorem meter (i : Nat) :
    libraryDepth (e.heap v i).opposite = i ∧
    floorTime e.slots i ≤ e.elapsed v i ∧
    e.elapsed v i + period e.slots*balance (e.heap v i) ≤
      floorTime e.slots i + 2*period e.slots*i := by
  induction i with
  | zero =>
    have lib : libraryDepth (e.heap v 0).opposite = 0 := by
      change libraryDepth (Desc.initial v.control v.opposite) = 0
      cases v.opposite <;> rfl
    refine ⟨lib,by simp [floorTime,elapsed,triangle],?_⟩
    change 25 + period e.slots*balance (Heap.initial v) ≤ _
    simp [zero_balance,floorTime,triangle]
  | succ i ih =>
    obtain ⟨k,lo,hi⟩ := ih
    have meter := charge e.slots (e.heap v i) (e.heap v (i+1)) e.delta e.blank
      (Live.flow_step e.delta e.blank v i)
    rw [k] at meter
    rw [elapsed,floor_next,Nat.mul_succ (2*period e.slots)]
    exact ⟨meter.1,by omega,by omega⟩

omit [DecidableEq Q] [DecidableEq Γ] in
theorem elapsed_bounds (i : Nat) :
    floorTime e.slots i ≤ e.elapsed v i ∧
    e.elapsed v i ≤ floorTime e.slots i + 2*period e.slots*i := by
  obtain ⟨_,lo,hi⟩ := e.meter v i
  exact ⟨lo,by omega⟩

theorem call_timed (i : Nat) :
    Occ (e.call (e.heap v i)) (e.snapshot v (e.elapsed v i)) ∧
    scan (e.snapshot v (e.elapsed v i)) = e.history v i := by
  obtain ⟨j,rfl',_,_,occ,obs⟩ :=
    (e.prefixRoute v i).timed (e.advancing _) (clean (e.noEvents _)).1
  subst j
  rw [e.noEvents,List.append_nil] at obs
  exact ⟨occ,obs⟩

omit [DecidableEq Q] [DecidableEq Γ] in
theorem fire_at (i : Nat) :
    e.fire v i = period e.slots*i + 2*e.slots + 240 + e.elapsed v i := by
  rw [fire,dispatchCost,(e.meter v i).1]

omit [DecidableEq Q] [DecidableEq Γ] in
theorem fire_bounds (i : Nat) :
    let a := period e.slots*i + 2*e.slots + 240 + floorTime e.slots i
    a ≤ e.fire v i ∧ e.fire v i ≤ a + 2*period e.slots*i := by
  dsimp only
  rw [e.fire_at]
  have := e.elapsed_bounds v i
  omega

omit [DecidableEq Q] [DecidableEq Γ] in
theorem interval (i : Nat) :
    e.fire v (i+1) = e.fire v i + period e.slots +
      tickCost e.slots (e.heap v i) (e.heap v (i+1)) ∧
    e.fire v i + 5*e.slots + 656 + period e.slots*(i+1) ≤ e.fire v (i+1) := by
  have lower := (charge e.slots (e.heap v i) (e.heap v (i+1)) e.delta e.blank
    (Live.flow_step e.delta e.blank v i)).2.1
  rw [(e.meter v i).1] at lower
  rw [e.fire_at,e.fire_at,elapsed,Nat.mul_succ]
  constructor <;> omega

omit [DecidableEq Q] [DecidableEq Γ] in
/-- Even on a fixed tape with a fixed table, the command gaps diverge. -/
theorem unbounded_gaps (B : Nat) : ∀ i ≥ B, e.fire v i+B < e.fire v (i+1) := by
  intro i hi
  have p := (e.interval v i).2
  have q : i+1 ≤ period e.slots * (i+1) := by
    exact Nat.le_mul_of_pos_left _ (by unfold period; omega)
  omega

theorem fired_iff (i j : Nat) :
    i < e.doneCount v j ↔ e.fire v i < j := by
  obtain ⟨a,_,b⟩ := e.at_fire v i
  constructor
  · intro l
    by_contra x
    have := e.count_mono v (show j≤e.fire v i by omega)
    omega
  · intro l
    have := e.count_mono v (show e.fire v i+1≤j from l)
    omega

end Codebook
end DepthS
