import InterpIndex
import InterpFold
import DepthHeadRegular
import DepthControl

/-! Regularity on the raw input bits of every property of an entire
finite-state trace, for either of two changes to the computation. -/
namespace DepthS.Control
open TwoScans TwoScans.Term TwoScans.Automata
open DirectReader (normalFold_run)
open Generation (Phase pos)

def trace {Q : Type} (A : Fold Q) (N : Nat) (t : Term) (i : Nat) :=
  A.run ((engine copy N 0)^[i] t)

theorem trace_regular {Q : Type} [FinStates Q] (A : Fold Q) (N : Nat)
    (test : (Nat → Q) → Prop) : Regular (fun t => test (trace A N t)) := by
  classical
  let _ : Inhabited (Phase N) := ⟨pos N 0⟩
  let _ : Inhabited Q := ⟨A.leaf⟩
  refine ⟨_,inferInstance,machine N A,fun z =>
    decide (test (fun n => evaluate (((update A)^[n] (initial z)).2))),?_⟩
  intro t
  have eq : initial ((machine N A).run t) = record A N t := by
    simp [initial,record,view,info,normalFold_run]
  rw [decide_eq_true_iff,eq]
  exact iff_of_eq (congrArg test (funext (orbit A N t)))

end DepthS.Control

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

def Limited (E : Bits → Term) :=
  ∀ (Q : Type) [FinStates Q] (f : Fold Q) (test : (Nat → Q) → Prop),
    RegularWord (fun x => test (Head.trace f (E x))) ∧
    RegularWord (fun x => test (DepthS.Control.trace f 162 (E x)))

theorem limited [FinStates P] [DecidableEq P] (M : TM P) (p : Bits) : Limited (seed M p) := by
  intro Q states f test
  obtain ⟨L,reg,eq⟩ := Head.trace_regular f test
  have both : (fun x => test (Head.trace f (seed M p x))) =
      fun x => L (seed M p x) :=
    funext fun x => propext (eq machine.table.device (initial M p x)).symm
  rw [both]
  exact ⟨pullback M p reg,pullback M p (DepthS.Control.trace_regular f 162 test)⟩

set_option linter.style.haveILetI false in
/-- Uniform recognition of all c.e. languages. On exactly the same family
of initial terms, changing the order or the edit gives only regular word
languages, even for an arbitrary property of a whole finite-state trace. -/
theorem comparison :
    ∃ (h : Bits) (E : Bits → Bits → Term),
      (∀ p x, code (E p x)=spelled h p x) ∧
      (∀ p, Limited (E p)) ∧
      (∀ R : Bits → Prop, REPred R → ∃ p, ∀ x, R x ↔ ∃ j, beacon <:+: bits 162 (E p x) j) := by
  obtain ⟨A,fa,da,q,M,dom,out⟩ := FiniteUniversalPost.finite_universal
  letI := fa
  letI := da
  letI : Inhabited A := ⟨q⟩
  refine ⟨front M,seed M,layout M,limited M,fun R hr => ?_⟩
  obtain ⟨f,hf,h⟩ := recognizer hr
  obtain ⟨p,hp⟩ := all M dom out f hf
  exact ⟨p,fun x => (h x).symm.trans (hp x).domain.symm⟩

end Post
end DepthS.Interpreter
