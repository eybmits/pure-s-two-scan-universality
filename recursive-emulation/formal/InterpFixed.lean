import InterpWire

/-! One numerical order for all partial recursive functions. The
writer has one state. Its sole machine-dependent constant is a fixed
preamble shared by all programs and all input words. -/
namespace DepthS.Interpreter
open DirectMemory
open DirectTerminal (clock clock_succ)
open Live.Stream (Token)
open TwoScans TwoScans.Automata TwoScans.UniversalPost
open DirectPost (Control instruction view eval_tape)
open DirectOutput (SourceTape)
open DirectTerminal (signalTape)
open Live.Stream (Matches frame source observed)
open Shield.Universal (TM)
open Turing.PartrecToTM2 (K')
open Macro
namespace Post
variable {P : Type} [Inhabited P]

open Shield.Universal (code)
open TwoScans (Term)
open SerialIO (Transducer Realizes)

def symbolCode : Option Bool → Bits
  | none => sepCode
  | some b => bitCode b

def input (p x : Bits) : List (Option Bool) := p.map some ++ none :: x.map some

def writer (h : Bits) : Transducer (Option Bool) Unit where
  start := h
  init := ()
  step _ b := ((),symbolCode b)
  finish _ := some back

theorem writer_steps (h : Bits) (w : List (Option Bool)) :
    (writer h).fromState () w = some (w.flatMap symbolCode ++ back) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [Transducer.fromState]
    change ((writer h).fromState () w).map (symbolCode a ++ ·) = _
    rw [ih]
    simp

def spelled (h p x : Bits) := h ++ p.flatMap bitCode ++ sepCode ++ x.flatMap bitCode ++ back

theorem substitution (h p x : Bits) :
    (writer h).run (input p x)=some (spelled h p x) := by
  change ((writer h).fromState () _).map (h ++ ·) = _
  rw [writer_steps]
  simp only [input,spelled,List.flatMap_append,List.flatMap_cons,List.flatMap_map,
    Option.map_some,List.append_assoc]
  rfl

theorem primitive (h p : Bits) : Primrec (spelled h p) := by
  have b : Primrec bitCode :=
    (Primrec.cond Primrec.id (Primrec.const (bitCode true)) (Primrec.const (bitCode false))).of_eq
      fun t => by cases t <;> rfl
  have mid : Primrec (fun x : Bits => x.flatMap bitCode) :=
    Primrec.list_flatMap Primrec.id (b.comp Primrec.snd).to₂
  exact Primrec.list_append.comp (Primrec.list_append.comp (Primrec.const _) mid) (Primrec.const _)

set_option linter.style.haveILetI false in
theorem universal :
    ∃ (h : Bits) (E : Bits → Bits → Term),
      (∀ p x, (writer h).run (input p x)=some (code (E p x))) ∧
      (∀ p x j, Address.First 162 0 (run 162 0 j (E p x)) (run 162 0 (j+1) (E p x))) ∧
      (∀ f : Bits →. Bits, Partrec f → ∃ p, ∀ x, Realizes 162 (E p x) (f x)) := by
  obtain ⟨A,fa,da,q,M,dom,out⟩ := FiniteUniversalPost.finite_universal
  letI := fa
  letI := da
  letI : Inhabited A := ⟨q⟩
  refine ⟨front M,seed M,fun p x => ?_,fun _ _ _ => ordered _ _,oneWay M dom out⟩
  rw [substitution,layout]
  rfl

theorem constants : period 162=290 ∧ beacon =
    [true,true,true,false,true,false,true,false,false,false] := by decide

end Post
end DepthS.Interpreter
