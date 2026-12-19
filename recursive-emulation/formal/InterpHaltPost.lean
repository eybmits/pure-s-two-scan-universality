import InterpHalt
import InterpErase

/-! Arbitrary finite Post machines on the same 38-state interpreter.
All alphabets and program sizes use the order of period 282. -/
namespace DepthS.Interpreter
open DirectMemory
open DirectTerminal (clock clock_succ)
open Live.Stream (Token)
namespace Decision

open Macro
variable {Q Γ : Type} [Inhabited Γ] [DecidableEq Γ] [DecidableEq Q]
variable (m : Source Q Γ) {v : Tape Q Γ} {t : Config}

theorem sourceSound {i : Nat} (f : m.At v t) (s : End (clock step i t)) :
    (StateTransition.eval m.δ v).Dom := by
  induction i using Nat.strong_induction_on generalizing v t with
  | h i ih =>
    cases h : m.δ v with
    | none => exact Part.dom_iff_mem.mpr ⟨v,StateTransition.mem_eval.mpr ⟨.refl,h⟩⟩
    | some u =>
      obtain ⟨z,a,b⟩ := m.one f h
      obtain ⟨j,d,e⟩ := progress a (live f) s
      rw [StateTransition.reaches_eval (f:=m.δ) (Relation.ReflTransGen.single h)]
      exact ih j d b e

theorem sourceDone (noBits : ∀ a, m.render a=.stop)
    (f : m.At v t) (h : (StateTransition.eval m.δ v).Dom) :
    ∃ i, End (clock step i t) := by
  obtain ⟨w,hw⟩ := Part.dom_iff_mem.mp h
  obtain ⟨z,a,b⟩ := m.atEnd f hw
  obtain ⟨u,c,d⟩ := m.clearBefore b
  let r := (DirectTerminal.signalTape w).focus.tail
  have op : Runs (m.body .copy) ⟨[],store m.alpha r⟩ none ⟨[],store m.alpha r.tail⟩ := by
    apply readOk (l:=r) (d:=true)
    rw [Source.print,noBits]
    exact .done _
  obtain ⟨z',l,p⟩ := m.net.proceed (q:=.copy) op d
  exact back (a.trans (c.trans l.quiet)) ⟨0,finalState p⟩

theorem exact_source (noBits : ∀ a, m.render a=.stop) (xs : List Γ) :
    (∃ j, beacon <:+: bits 154 (seed (m.init xs)) j) ↔
      (StateTransition.eval m.δ (m.begin xs)).Dom := by
  rw [detects]
  exact ⟨fun ⟨_,h⟩ => sourceSound m (m.loaded xs) h,sourceDone m noBits (m.loaded xs)⟩

variable [Inhabited Q] (states : Alphabet Q) (symbols : Alphabet Γ)
    (M : Turing.TM0.Machine Γ Q)

def fromPost : Source (DirectPost.Control Q) Γ :=
  ⟨(default,false),states.prod Alphabet.bools,symbols,DirectPost.instruction M,fun _ => .stop⟩

theorem post (xs : List Γ) :
    (∃ j, beacon <:+: bits 154 (seed ((fromPost states symbols M).init xs)) j) ↔
      (Turing.TM0.eval M xs).Dom := by
  rw [exact_source _ (fun _ => rfl)]
  constructor
  · intro h
    obtain ⟨w,hw⟩ := Part.dom_iff_mem.mp h
    exact ((DirectPost.eval_tape M xs _).mpr ⟨w,hw,rfl⟩).1
  · intro h
    obtain ⟨r,hr⟩ := Part.dom_iff_mem.mp h
    obtain ⟨w,hw,_⟩ := (DirectPost.eval_tape M xs r).mp hr
    exact hw.1

end Decision
end DepthS.Interpreter
