import DepthContents

/-! Recover the exact pre-action tape from a single receipt, both
on a deterministic orbit and at a specified branch. For the compact
compiler even the inspector depends only on the two alphabet lists. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
open DirectTerminal (clock clock_succ)
open Physical
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

namespace Codebook
variable (e : Codebook Q Γ) (x : Tape Q Γ)

def inspect (t : Term) := (receipts t).map fun entry => (keys e).extract entry.2

theorem physical_history (j : Nat) :
    e.inspect (e.snapshot x j) =
       (List.range (e.doneCount x j)).map (fun i => some (clock (Live.tick e.delta e.blank) i x)) := by
  rw [inspect,e.completed,history,List.map_map]
  apply List.map_congr_left
  intro i _
  exact Physical.tape e.device (Live.flow_rep e.delta e.blank x i)

theorem at_receipt (i : Nat) :
    (e.inspect (e.snapshot x (e.fire x i+1))).getLast? =
      some (some (clock (Live.tick e.delta e.blank) i x)) := by
  rw [e.physical_history,(e.at_fire x i).2.2,List.range_succ]
  simp

end Codebook

def interface (q : Alphabet Q) (g : Alphabet Γ) (blank : Γ) : KeyList Q Γ :=
  let f := focusIndex (Q:=Q) g
  let o := oppositeIndex q blank
  ⟨max f.items.length o.items.length,fun b => if b then o.items else f.items⟩

omit [DecidableEq Q] [DecidableEq Γ] in
theorem same_interface (m : Machine Q Γ) :
    keys m.table = interface m.states m.symbols m.blank := by
  unfold keys interface
  dsimp only
  congr 1
  funext b; cases b <;> rfl

namespace Branch.Machine₂
variable (m : Machine₂ Q Γ) (x : Tape Q Γ)

theorem physical_edge {t : Term} (p : Reach m.slots 0 (m.seed x) t) (w d) :
    (collect m.slots 0 t (w++[d])).map
      (fun event => (interface m.states m.symbols m.blank).extract event.2) =
      if visible m.slots t (w++[d]) then [some (m.path x w)] else [] := by
  obtain ⟨_,g⟩ := m.at_state x p
  have rep := (m.compiler.exact_source x w d).1
  rw [m.route] at rep
  rw [g.event]
  split
  · rw [List.map_singleton]
    apply congrArg (fun y => [y])
    have eq : interface m.states m.symbols m.blank = keys m.compiler.board.toCodebook :=
      (same_interface (m.component false)).symm
    rw [eq]
    exact Physical.tape m.compiler.board rep
  · rfl

end Branch.Machine₂
end DepthS
