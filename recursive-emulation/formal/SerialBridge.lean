import SerialSpec
import InterpExplicit
import Mathlib.Data.Fintype.EquivFin

/-! Interpretation of the existing construction in the separate serial spec. -/
namespace PureSerial
open TwoScans TwoScans.Automata
open DepthS DepthS.SerialIO
open DepthS.Interpreter.Explicit (Phase seed writer universal)

def outTree : Term → Tree
  | .s => .s
  | .app l r => .ap (outTree l) (outTree r)

theorem code_out (t : Term) : code (outTree t) = Shield.Universal.code t := by
  induction t with
  | s => rfl
  | app a b l r => rw [outTree,code,l,r]; rfl

theorem root_out (l r : Term) :
    root (outTree l) (outTree r) = (Frames.root l r).map outTree := by
  cases l with
  | s => rfl
  | app a b =>
    cases a with
    | s => rfl
    | app v w => cases v <;> rfl

theorem visit_out (d : Nat) (t : Term) :
    visit d (outTree t) = (Address.visit 162 d t).map outTree := by
  induction t generalizing d with
  | s => rfl
  | app a b l r =>
    rw [outTree,visit,Address.visit,l,r,root_out]
    rw [show right d = priority 162 d from rfl]
    cases priority 162 d <;> cases Address.visit 162 (d+1) a <;>
      cases Address.visit 162 (d+1) b <;> rfl

variable {I Q : Type} (m : Transducer I Q)
def copy : Scanner I Q := ⟨m.start,m.init,m.step,m.finish⟩

theorem scan_out (q : Q) (w : List I) : (copy m).scan q w = m.fromState q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w h => rw [Scanner.scan,Transducer.fromState,h]; rfl

theorem apply_out (w : List I) : (copy m).apply w = m.run w := by
  rw [Scanner.apply,Transducer.run,scan_out]; rfl

theorem verified : Claim := by
  classical
  let R := Mode × Buffer
  let : Fintype R := Fintype.ofList FinStates.enum FinStates.covers
  let t (p x : Bits) (i : Nat) := outTree (run 162 0 i (seed p x))
  obtain ⟨enc,steps,all⟩ := universal
  refine ⟨Phase,R,inferInstance,inferInstance,copy writer,copy reader,t,?_,?_,?_,?_⟩
  · change Fintype.card (Option (Fin 20))=21
    rw [Fintype.card_option,Fintype.card_fin]
  · intro p x
    unfold t
    rw [apply_out,code_out]
    exact enc p x
  · intro p x j
    unfold t
    rw [visit_out,Address.postorder,Address.first_iff.mpr (steps p x j)]
    rfl
  · intro f hf
    obtain ⟨p,h⟩ := all f hf
    refine ⟨p,fun x => ?_⟩
    simp only [t,code_out,apply_out]
    exact h x

end PureSerial
