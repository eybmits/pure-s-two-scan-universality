import LiveFair
namespace Live.Universal
open TwoScans TwoScans.Term TwoScans.Automata Turing
open DirectMemory DirectTerminal DirectPost DirectOutput MultiwayFork
open MultiwayObstruction (Reach)
open DirectCertified (symbols)
open Shield.Universal (TM)
variable {P : Type} [FinStates P] [DecidableEq P] [Inhabited P]

/-- A single-valued reader. Its bound is the size of the current S term. -/
def read (P : Type) [FinStates P] [DecidableEq P] (t : Term) : Option (List Bool) :=
  (outputs P t).head?

omit [Inhabited P] in
theorem read_iff {t : Term} {y : List Bool}
    (unique : ∀ a b, returned P t a → returned P t b → a = b) :
    read P t = some y ↔ returned P t y := by
  have one : ∀ a b, a ∈ outputs P t → b ∈ outputs P t → a = b :=
    fun a b ha hb => unique a b ((outputs_iff t a).mp ha) ((outputs_iff t b).mp hb)
  rw [← outputs_iff,read]
  cases e : outputs P t with
  | nil => simp
  | cons a as =>
    rw [e] at one
    constructor
    · intro h
      cases h
      exact .head _
    · intro hy
      exact congrArg some (one a y (.head _) hy)

set_option linter.style.haveILetI false
/-- One fixed universal machine. The same seed works for every schedule below.
The result is exact on all reducts and eventually permanent along each path. -/
theorem recursive_universality :
    ∃ (P : Type) (fp : FinStates P) (dp : DecidableEq P) (st : Inhabited P)
      (M : @TM0.Machine UniversalPost.Cell P st), letI := fp; letI := dp; letI := st
      (∃ a b, ∀ p x, size (seed M p x) ≤ a + b*(p.length+x.length)) ∧
      ∀ f : List Bool →. List Bool, Partrec f → ∃ p : List Bool, ∀ x y,
        ((∃ t, Reach (seed M p x) t ∧ read P t = some y) ↔ y ∈ f x) ∧
        (∀ s : Shield.Sweep, (∃ n, ∀ k, read P (s.atTime (n+k) (seed M p x)) = some y)
          ↔ y ∈ f x) ∧
        (∀ g : Nat → Term, g 0 = seed M p x → (∀ i, Reach (g i) (g (i+1))) →
          Shield.DevelopmentFair g → ((∃ n, ∀ j ≥ n, read P (g j) = some y) ↔ y ∈ f x)) := by
  obtain ⟨P,fp,dp,st,M,univ⟩ := all_functions
  letI := fp
  letI := dp
  letI := st
  refine ⟨P,fp,dp,st,M,linear M,?_⟩
  intro f hf
  obtain ⟨p,hp⟩ := univ f hf
  refine ⟨p,fun x y => ?_⟩
  have iff {t} (rt : Reach (seed M p x) t) :
      read P t = some y ↔ returned P t y := by
    apply read_iff
    exact fun a b ha hb => Part.mem_unique ((hp x a).mp ⟨t,rt,ha⟩) ((hp x b).mp ⟨t,rt,hb⟩)
  have sound {t} (rt : Reach (seed M p x) t) (h : read P t = some y) : y ∈ f x :=
    (hp x y).mp ⟨t,rt,(iff rt).mp h⟩
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rintro ⟨t,r,h⟩; exact sound r h
  · intro h
    obtain ⟨t,r,z⟩ := (hp x y).mpr h
    exact ⟨t,r,(iff r).mpr z⟩
  · intro s
    constructor
    · rintro ⟨n,k⟩
      exact sound (s.later _ _) (k 0)
    · intro h
      obtain ⟨n,k⟩ := (via_sweep M p x y s).mp ((hp x y).mpr h)
      exact ⟨n,fun i => (iff (s.later _ _)).mpr (k i)⟩
  · intro g z advance fair
    have r : ∀ j, Reach (seed M p x) (g j) := by
      intro j
      rw [← z]
      induction j with
      | zero => exact .refl
      | succ i ih => exact ih.trans (advance i)
    constructor
    · rintro ⟨n,k⟩
      exact sound (r n) (k n le_rfl)
    · intro h
      obtain ⟨n,k⟩ := (via_fair M p x y g z advance fair).mp ((hp x y).mpr h)
      exact ⟨n,fun j le => (iff (r j)).mpr (k j le)⟩
end Live.Universal
