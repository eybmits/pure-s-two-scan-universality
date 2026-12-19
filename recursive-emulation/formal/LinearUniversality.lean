import WordRegular
import StreamTheorem

/-! All parts of the streaming theorem use the same finite transducer.
The input to the transducer is a single explicit tree, with no advice
about the simulated program, input, time or output length. -/
namespace Live.Reader
open TwoScans TwoScans.Automata Turing
open MultiwayObstruction (Reach)
open Live.Universal (seed)
open Live.Stream (reports)

def Solves {I Q : Type} (m : Machine I Q) (E : Word → Word → Term) : Prop :=
  (∃ a b, ∀ p x, size (E p x) ≤ a + b * (p.length+x.length)) ∧
  (∀ t, (m.run t).2 + 2 ≤ 4 * size t) ∧
  Regular (fun t => (m.run t).1.isSome = true) ∧
  (∀ (B : Type) [FinStates B] (δ : B → Bool → B) (b : B) (a : B → Bool),
    Regular (fun t => ∃ w, (m.run t).1 = some w ∧ a (w.foldl δ b) = true)) ∧
  ∀ f : Word →. Word, Partrec f → ∃ p : Word, ∀ x y,
    ((∃ t, Reach (E p x) t ∧ (m.run t).1 = some y) ↔ y ∈ f x) ∧
    (∀ t u, Reach (E p x) t → Reach t u → (m.run t).1 = some y → (m.run u).1 = some y) ∧
    (∀ s : Shield.Sweep, (∃ n, ∀ k,
      (m.run (s.atTime (n+k) (E p x))).1 = some y) ↔ y ∈ f x) ∧
    (∀ g : Nat → Term, g 0 = E p x →
      (∀ i, Reach (g i) (g (i+1))) → Shield.DevelopmentFair g →
      ((∃ n, ∀ j ≥ n, (m.run (g j)).1 = some y) ↔ y ∈ f x))

set_option linter.style.haveILetI false in
theorem main :
    ∃ (P : Type) (fp : FinStates P) (dp : DecidableEq P)
      (st : Inhabited P) (M : @TM0.Machine UniversalPost.Cell P st),
      letI := fp; letI := dp; letI := st
      ∃ (I Q : Type) (_ : FinStates I) (_ : FinStates Q) (m : Machine I Q),
        (∀ t y, (m.run t).1 = some y ↔ reports P t y) ∧ Solves m (seed M) := by
  obtain ⟨P,fp,dp,st,M,sz,h⟩ := Stream.universality
  letI := fp
  letI := dp
  letI := st
  obtain ⟨I,Q,fi,fq,m,read⟩ := compile P
  refine ⟨P,fp,dp,st,M,I,Q,fi,fq,m,read,sz,linear m,regular_domain m,
    fun _ _ δ b a => regular_inverse m δ b a,?_⟩
  intro f hf
  obtain ⟨p,hp⟩ := h f hf
  refine ⟨p,fun x y => ?_⟩
  simp only [read]
  exact hp x y

end Live.Reader
