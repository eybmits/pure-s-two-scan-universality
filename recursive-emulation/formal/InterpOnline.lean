import DepthLocal
import InterpExplicit

/-! A five-state readout of the actual contractions with no scan of a snapshot.
The flag is a literal prefix of length thirteen, tested before the rewrite. -/
namespace DepthS.Interpreter.Explicit
open Shield.Universal (code)
open SerialIO
open Local (flag selected monitor)
open Address (First)

def fires (p x : Bits) (i : Nat) :=
  flag <+: code (selected 162 0 (run 162 0 i (seed p x)))

def answerAt (p x : Bits) (j : Nat) :=
  monitor.run (Local.log 162 (seed p x) j)

theorem local_readout (p x : Bits) (j : Nat) :
    (answerAt p x j=output 162 (seed p x) j) ∧
    ((∃ i < j, fires p x i) ↔ beacon <:+: bits 162 (seed p x) j) := by
  unfold answerAt fires seed
  rw [← dimensions.2.2]
  exact ⟨Local.agreement _ _ _,(Local.literal_log _ _ _).symm⟩

theorem online :
    (∀ p x j, First 162 0 (run 162 0 j (seed p x)) (run 162 0 (j+1) (seed p x))) ∧
    (∀ f : Bits →. Bits, Partrec f → ∃ p, ∀ x,
      (∀ j, (∃ i < j, fires p x i) ↔ ∃ y, answerAt p x j=some y) ∧
      (∀ j y, answerAt p x j=some y → y ∈ f x ∧ ∀ k ≥ j, answerAt p x k=some y) ∧
      (∀ y, y ∈ f x → ∃ j, answerAt p x j=some y)) := by
  refine ⟨first,fun f hf => ?_⟩
  obtain ⟨p,h⟩ := universal.2.2 f hf
  refine ⟨p,fun x => ?_⟩
  simp only [fun j => (local_readout p x j).1,fun j => (local_readout p x j).2]
  exact h x

theorem prefix_languages (R : Bits → Prop) (h : REPred R) :
    ∃ p, ∀ x, R x ↔ ∃ i, fires p x i := by
  obtain ⟨p,_,hp⟩ := languages R h
  refine ⟨p,fun x => ?_⟩
  rw [hp]
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨i,_,hi⟩ := (local_readout p x j).2.mpr hj
    exact ⟨i,hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨i+1,(local_readout p x _).2.mp ⟨i,Nat.lt_succ_self _,hi⟩⟩

end DepthS.Interpreter.Explicit
