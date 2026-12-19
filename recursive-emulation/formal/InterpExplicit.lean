import InterpLoader
import InterpCompare

/-! A closed seed function, a 21-state encoder and period 290.
All choices from the existence theorem have been moved into the program. -/
namespace DepthS.Interpreter
open DirectMemory
open DirectTerminal (clock clock_succ)
open Live.Stream (Token)
open Post (input data gapWord endWord bitCode letterCode mark0 back)
open Shield.Universal (code)
open SerialIO (Transducer Realizes)
namespace Explicit

open TwoScans TwoScans.Automata
open Shield.Universal (TM)
open Post (Limited)

variable {P : Type} [Inhabited P] [FinStates P] [DecidableEq P]
variable (M : TM P)

def program (p : Bits) := pack (Post.header M ++ p.flatMap data ++ gapWord)

theorem load_program (p x : Bits) :
    seed (program M p) x = Post.seed M p x := by
  unfold program seed initial Post.seed
  rw [unpack_pack,Post.physical_init]

theorem first (p x : Bits) (j : Nat) :
    Address.First 162 0 (run 162 0 j (seed p x)) (run 162 0 (j+1) (seed p x)) :=
  ordered _ _

set_option linter.style.haveILetI false in
theorem functions (f : Bits →. Bits) (hf : Partrec f) :
    ∃ p, Limited (seed p) ∧ ∀ x, Realizes 162 (seed p x) (f x) := by
  obtain ⟨A,fa,da,q,m,dom,out⟩ := FiniteUniversalPost.finite_universal
  letI := fa
  letI := da
  letI : Inhabited A := ⟨q⟩
  obtain ⟨p,hp⟩ := Post.oneWay m dom out f hf
  refine ⟨program m p,?_,fun x => ?_⟩
  · rw [show seed (program m p)=Post.seed m p from funext (load_program m p)]
    exact Post.limited m p
  · rw [load_program]
    exact hp x

/-- All functions and constants on the left of the universal quantifier
are closed definitions. A program is just a binary string. -/
theorem universal :
    (∀ p x, writer.run (Post.input p x)=some (code (seed p x))) ∧
    (∀ p x j, Address.First 162 0 (run 162 0 j (seed p x)) (run 162 0 (j+1) (seed p x))) ∧
    (∀ f : Bits →. Bits, Partrec f → ∃ p, ∀ x, Realizes 162 (seed p x) (f x)) :=
  ⟨writes,first,fun f hf => by
    obtain ⟨p,_,h⟩ := functions f hf
    exact ⟨p,h⟩⟩

theorem languages (R : Bits → Prop) (h : REPred R) :
    ∃ p, Limited (seed p) ∧ ∀ x, R x ↔ ∃ j, beacon <:+: bits 162 (seed p x) j := by
  obtain ⟨f,hf,dom⟩ := Post.recognizer h
  obtain ⟨p,l,r⟩ := functions f hf
  exact ⟨p,l,fun x => (dom x).symm.trans (r x).domain.symm⟩

end Explicit
end DepthS.Interpreter
