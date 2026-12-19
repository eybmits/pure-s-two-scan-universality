import ShieldHardness
import ShieldSwitch

/-! A uniform statement of the output and regular detection theorems.
No fair schedule is needed for soundness at an arbitrary finite reduct. -/
namespace Shield.Universal
open TwoScans TwoScans.Term TwoScans.Automata Turing
open DirectMemory DirectTerminal DirectPost DirectOutput MultiwayFork
open MultiwayObstruction (Reach)
open MultiwayProduct (History)
open DirectCertified (symbols)

variable {P : Type} [FinStates P] [DecidableEq P] [Inhabited P]

theorem durable {M : TM P} {p x y : List Bool} {t u : Term}
    (rt : Reach (seed M p x) t) (tu : Reach t u) (h : returned P t y) : returned P u y := by
  obtain ⟨w,c,r,s,d⟩ := h
  unfold seed at rt
  obtain ⟨a,b⟩ := (query_iff rt _ _).mp r
  exact ⟨w,c,(query_iff (rt.trans tu) _ _).mpr ⟨persist rt tu a,b⟩,s,d⟩

set_option linter.style.haveILetI false in
theorem uniform_compiler :
    ∃ (P : Type) (fp : FinStates P) (dp : DecidableEq P) (st : Inhabited P)
      (M : @TM0.Machine UniversalPost.Cell P st), letI := fp; letI := dp; letI := st
      Regular (target P) ∧ REPred (problem (target P)) ∧
      (∃ a b, ∀ p x, size (seed M p x) ≤ a + b*(p.length+x.length)) ∧
      ∀ f : List Bool →. List Bool, Partrec f → ∃ p : List Bool,
        Primrec (fun x => code (seed M p x)) ∧
        (∃ a b : List Bool, ∃ d : Bool → List Bool, ∀ x : List Bool,
          code (seed M p x) = a ++ x.reverse.flatMap d ++ b) ∧
        ∀ x, (problem (target P) (code (seed M p x)) ↔ (f x).Dom) ∧
          (∀ y, (∃ t, Reach (seed M p x) t ∧ returned P t y) ↔ y ∈ f x) ∧
          (∀ g : Nat → Term, g 0 = seed M p x → (∀ i, Reach (g i) (g (i+1))) →
            DevelopmentFair g → ∀ y, (∃ n, ∀ j ≥ n, returned P (g j) y) ↔ y ∈ f x) := by
  obtain ⟨P,fp,dp,st,M,univ⟩ := all_functions
  letI := fp
  letI := dp
  letI := st
  have reg : Regular (target P) := accepts_regular _ _
  refine ⟨P,fp,dp,st,M,reg,regular_re reg,linear M,?_⟩
  intro f hf
  obtain ⟨p,hp⟩ := univ f hf
  refine ⟨p,primitive M p,dictionary M p,?_⟩
  intro x
  refine ⟨?_,hp x,fun g s k d y => (via_fair M p x y g s k d).symm.trans (hp x y)⟩
  rw [problem_code]
  constructor
  · rintro ⟨t,r,h⟩
    obtain ⟨y,a⟩ := (seeded_test r).mp h
    exact ((hp x y).mp ⟨t,r,a⟩).choose
  · intro h
    obtain ⟨t,r,a⟩ := (hp x ((f x).get h)).mpr ⟨h,rfl⟩
    exact ⟨t,r,(seeded_test r).mpr ⟨_,a⟩⟩
end Shield.Universal

namespace Shield.Blind
open TwoScans TwoScans.Term TwoScans.Frames
open DirectMemory MultiwayFork DirectS
open DirectMemory.Compiled (marker markerNat)
open MultiwayObstruction (Reach)
local infixl:70 " ⋄ " => Term.app
variable {a b c d t u v w l r x y : Term} {p : List Bool}

/-- The entire branching tree of possible contraction-address sequences,
including activity at the end of each sequence. -/
def profile (z : Term) (ps : List (List Bool)) (p : List Bool) :=
  ∃ t, Trace z ps t ∧ Active t p

theorem same_profile : profile (src false) = profile (src true) := by
  funext ps p
  apply propext
  constructor
  · rintro ⟨t,r,h⟩
    obtain ⟨u,i,j⟩ := activities ps t r
    exact ⟨u,i,j ▸ h⟩
  · rintro ⟨u,r,h⟩
    obtain ⟨t,i,j⟩ := pair_inputs.flip.replay (by simp) r
    exact ⟨t,i,(j.activity (by simp) nf_s) ▸ h⟩

/-- Even a rule with the entire address profile as input cannot choose a
contraction sequence and an address for the first new opposite marker. -/
theorem no_activity_locator :
    ¬ ∃ choose : (List (List Bool) → List Bool → Prop) → List (List Bool) × List Bool,
      ∀ j : Bool, ∃ t : Term, Trace (src j) (choose (profile (src j))).1 t ∧
        atPath t (choose (profile (src j))).2 = some (wanted j) := by
  rintro ⟨choose,ok⟩
  obtain ⟨t,r,x⟩ := ok false
  obtain ⟨u,q,y⟩ := ok true
  rw [same_profile] at r x
  exact no_common_marker r q _ x y
end Shield.Blind
