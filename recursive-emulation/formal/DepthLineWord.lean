import DepthLineOutput

/-! A special output convention which reports the action sequence
itself using just the six fixed bit windows. All original machine
transitions and the input configuration are retained. -/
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
variable (m : Machine₂ Q Γ)

def report : Machine₂ Q Γ := { m with label := fun d _ _ => .bit d }

omit [DecidableEq Q] [DecidableEq Γ] in
theorem report_path (x : Tape Q Γ) (w : List Bool) :
    m.report.path x w=m.path x w := by
  induction w generalizing x with
  | nil => rfl
  | cons d w ih => rw [path,path,ih]; rfl

omit [DecidableEq Q] [DecidableEq Γ] in
theorem report_output (x : Tape Q Γ) (w : List Bool) :
    m.report.transcript x w=w.map Token.bit := by
  induction w generalizing x with
  | nil => rfl
  | cons d w ih => rw [transcript,List.map_cons,ih]; rfl

theorem literal_history (x : Tape Q Γ) (p : Travel m.report.slots 0 (m.report.seed x) t) :
    ∃ w, tip m.report.slots t w ∧ slide (code t)=w.map Token.bit ∧
        m.report.path x w=m.path x w := by
  obtain ⟨w,z⟩ := m.report.line_state x p
  exact ⟨w,z.visible_iff,(m.report.line_output x p z.visible_iff).trans (m.report_output _ _),
    m.report_path _ _⟩

end Machine₂
end Branch
end DepthS
