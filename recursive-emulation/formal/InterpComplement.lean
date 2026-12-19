import InterpRun

/-! A closed binary program. It returns the complement of the final bit,
or the empty word on empty data. No bound on the input length is used. -/
namespace DepthS.Interpreter
open DirectMemory
open DirectTerminal (clock clock_succ)
open Live.Stream (Token)
namespace Complement
open Script (tape eval)
open SerialIO (Realizes)

/-- Two loops remove the header. Then discard one 1 and use the next
pop to select the complement. Empty data exit at instruction two. -/
def listing : List Ins :=
  [⟨.pop true,.next,.atIndex 0⟩,
   ⟨.pop true,.next,.atIndex 1⟩,
   ⟨.pop true,.stop,.next⟩,
   ⟨.pop true,.next,.atIndex 5⟩,
   ⟨.push false true,.stop,.stop⟩,
   ⟨.push false false,.stop,.stop⟩]

def binary := Script.assemble listing

set_option maxRecDepth 8192 in
theorem size : binary.length = 309 := by decide

def value (w : Bits) : Bits := (w.reverse.take 1).map Bool.not

theorem evaluates (w : Bits) :
    eval listing 11 0 (load (tape w)) = some (value w) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b _ =>
    unfold value tape
    rw [List.reverse_append,List.flatMap_append,List.reverse_append]
    cases b <;> rfl

theorem correct (w : Bits) :
    Realizes 162 (Explicit.seed binary w) (Part.some (value w)) := by
  have inv : (value w).reverse=value w := by
    unfold value
    cases w.reverse <;> rfl
  have c := Script.correct (evaluates w)
  rw [inv] at c
  exact c

theorem last (w : Bits) (b : Bool) :
    Realizes 162 (Explicit.seed binary (w++[b])) (Part.some [!b]) := by
  have h := correct (w++[b])
  rw [value,List.reverse_append] at h
  exact h

theorem at_redex (w : Bits) :
    ∃ i, Explicit.fires binary w i ∧
        (∀ k < i, ¬Explicit.fires binary w k) ∧
        ∀ j > i, Explicit.answerAt binary w j=some (value w) := by
  have h : ∃ i, Explicit.fires binary w i := by
    obtain ⟨j,r⟩ := (correct w).domain.mpr trivial
    obtain ⟨i,_,e⟩ := (Explicit.local_readout binary w j).2.mpr r
    exact ⟨i,e⟩
  classical
  refine ⟨Nat.find h,Nat.find_spec h,fun k e => Nat.find_min h e,fun j g => ?_⟩
  have stop := (Explicit.local_readout binary w j).2.mp ⟨Nat.find h,g,Nat.find_spec h⟩
  obtain ⟨y,e⟩ := ((correct w).1 j).mp stop
  have eq := Part.mem_some_iff.mp ((correct w).2.1 j y e).1
  rw [(Explicit.local_readout binary w j).1,e,eq]

end Complement
end DepthS.Interpreter
