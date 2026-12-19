import ShieldRun
import Mathlib.Computability.Reduce

/-! Prefix notation. For a fixed program the encoder is two constant
pieces enclosing the reverse input mapped through a two-entry dictionary. -/
namespace Shield.Universal
open TwoScans TwoScans.Term TwoScans.Automata Turing
open DirectMemory DirectTerminal DirectPost DirectOutput MultiwayFork
open MultiwayObstruction (Reach)
open MultiwayProduct (History)
open DirectCertified (symbols)

def code : Term → List Bool
  | .s => [false]
  | .app l r => true :: (code l ++ code r)

theorem code_prefix {a b : Term} {p q : List Bool}
    (h : code a ++ p = code b ++ q) : a = b ∧ p = q := by
  induction a generalizing b p q with
  | s =>
    cases b with
    | s => exact ⟨rfl,List.cons.inj h |>.2⟩
    | app => simp [code] at h
  | app a c i j =>
    cases b with
    | s => simp [code] at h
    | app b d =>
      simp only [code,List.cons_append,List.append_assoc,List.cons.injEq,true_and] at h
      obtain ⟨rfl,tail⟩ := i h
      obtain ⟨rfl,rfl⟩ := j tail
      exact ⟨rfl,rfl⟩

theorem code_inj : Function.Injective code := by
  intro a b h
  exact (code_prefix (p:=[]) (q:=[]) (by rw [h] : code a ++ [] = code b ++ [])).1

def problem (L : Term → Prop) (w : List Bool) :=
  ∃ a b, code a = w ∧ Reach a b ∧ L b

theorem problem_code (L : Term → Prop) (a : Term) :
    problem L (code a) ↔ ∃ b, Reach a b ∧ L b := by
  constructor
  · rintro ⟨a',b,h,k,l⟩
    cases code_inj h
    exact ⟨b,k,l⟩
  · rintro ⟨b,h,k⟩
    exact ⟨a,b,rfl,h,k⟩

end Shield.Universal
