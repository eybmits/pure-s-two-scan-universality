import LiveDomain

/-! The paper's input/output theorem. All three path statements use the
same witness, program and output reader. -/
namespace Paper
open TwoScans TwoScans.Automata Turing
open MultiwayObstruction (Reach)
open Live.Universal
abbrev Word := List Bool

def Correct (E : Word → Word → Term) (A : Term → Prop)
    (D : Term → Option Word) : Prop :=
  Regular A ∧
  (∀ t u, Live.prune t = Live.prune u → (A t ↔ A u)) ∧
  (∃ a b, ∀ p x, size (E p x) ≤ a + b * (p.length + x.length)) ∧
  ∀ f : Word →. Word, Partrec f → ∃ p : Word, ∀ x,
    ((∃ t, Reach (E p x) t ∧ A t) ↔ ∃ y, y ∈ f x) ∧
    (∀ t, Reach (E p x) t → A t →
      (∀ y, D t = some y ↔ y ∈ f x) ∧
      (∀ u, Reach t u → A u ∧ D u = D t)) ∧
    (∀ s : Shield.Sweep, ∀ y, (∃ n, ∀ k,
      let t := s.atTime (n+k) (E p x)
      A t ∧ D t = some y) ↔ y ∈ f x) ∧
    (∀ g : Nat → Term, g 0 = E p x →
      (∀ i, Reach (g i) (g (i+1))) → Shield.DevelopmentFair g →
      ∀ y, (∃ n, ∀ j ≥ n, A (g j) ∧ D (g j) = some y) ↔ y ∈ f x)

set_option linter.style.haveILetI false
theorem main :
    ∃ (P : Type) (fp : FinStates P) (dp : DecidableEq P)
      (st : Inhabited P) (M : @TM0.Machine UniversalPost.Cell P st),
      letI := fp; letI := dp; letI := st
      Correct (seed M) (test P) (read P) := by
  obtain ⟨P,fp,dp,st,M,univ⟩ := all_functions
  letI := fp
  letI := dp
  letI := st
  refine ⟨P,fp,dp,st,M,Live.test_regular _,fun _ _ h => Live.detect_prune _ _ _ h,linear M,?_⟩
  intro f hf
  obtain ⟨p,hp⟩ := univ f hf
  refine ⟨p,fun x => ?_⟩
  have domain : (∃ t, Reach (seed M p x) t ∧ test P t) ↔ ∃ y, y ∈ f x := by
    rw [test_iff M p x]
    exact exists_congr (hp x)
  have readAt {t} (rt : Reach (seed M p x) t) (h : test P t) (y) :
      read P t = some y ↔ y ∈ f x := by
    have sound {a} (aok : returned P t a) := (hp x a).mp ⟨t,rt,aok⟩
    rw [read_iff (fun a b ha hb => Part.mem_unique (sound ha) (sound hb))]
    constructor
    · exact sound
    · intro hy
      obtain ⟨a,ha⟩ := (test_record M p x rt h).1
      rwa [← Part.mem_unique (sound ha) hy]
  refine ⟨domain,?_,fun s y => ⟨?_,?_⟩,?_⟩
  · intro t rt h
    refine ⟨readAt rt h,fun u ru => ?_⟩
    have hu := (test_record M p x rt h).2 u ru
    obtain ⟨a,ha⟩ := domain.mp ⟨t,rt,h⟩
    exact ⟨hu,((readAt (rt.trans ru) hu a).mpr ha).trans ((readAt rt h a).mpr ha).symm⟩
  · rintro ⟨n,k⟩
    exact (readAt (s.later _ _) (k 0).1 y).mp (k 0).2
  · intro hy
    obtain ⟨n,k⟩ := (test_sweep M p x s).mp (domain.mpr ⟨y,hy⟩)
    exact ⟨n,fun j => ⟨k j,(readAt (s.later _ _) (k j) y).mpr hy⟩⟩
  · intro g z advance fair y
    have rt : ∀ i, Reach (seed M p x) (g i) := by
      intro i
      rw [←z]
      induction i with
      | zero => exact .refl
      | succ i ih => exact ih.trans (advance i)
    constructor
    · rintro ⟨n,k⟩
      exact (readAt (rt n) (k n le_rfl).1 y).mp (k n le_rfl).2
    · intro hy
      obtain ⟨n,k⟩ := test_fair M p x g z advance fair (domain.mpr ⟨y,hy⟩)
      exact ⟨n,fun j le => ⟨k j le,(readAt (rt j) (k j le) y).mpr hy⟩⟩
end Paper
