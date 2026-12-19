import LiveUniversal
import LivePassive
namespace Live
open TwoScans TwoScans.Term TwoScans.Frames
open DirectMemory MultiwayFork DirectS Shield
open MultiwayObstruction (Reach)
local infixl:70 " ⋄ " => Term.app
variable {a b c d t u v w l r x y : Term}
open DirectMemory.Compiled (marker)
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

open DirectTerminal (clock)
open MultiwayChain (full_cofinal)
variable (tags : Tags Q Γ) (δ : Q → Γ → Instruction Q Γ) (blank : Γ) (x₀ : Tape Q Γ)

theorem physical_call {i : Nat} {y : Tape Q Γ} (rt : Reach (input tags δ blank x₀) t)
    (q : query tags t i = some y) :
    ∃ v, Occ v t ∧ Reach (node tags δ blank (flow δ blank x₀ i)) v ∧
        readCall tags v = some y := by
  obtain ⟨v,hv,ans⟩ := Option.bind_eq_some_iff.mp q
  have link := LateLink.iter_link (configs := fun j => node tags δ blank (flow δ blank x₀ j))
    (recursive_step tags δ blank x₀) i
  exact ⟨v,iter_occ _ _ i hv,link.sound rt hv,ans⟩

theorem persist {i : Nat} {y : Tape Q Γ} (rt : Reach (input tags δ blank x₀) t)
    (r : Reach t u) (q : query tags t i = some y) : query tags u i = some y := by
  obtain ⟨v,hv,_⟩ := Option.bind_eq_some_iff.mp q
  have link := LateLink.iter_link (configs := fun j => node tags δ blank (flow δ blank x₀ j))
    (recursive_step tags δ blank x₀) i
  obtain ⟨w,hw,_⟩ := link.stable rt r hv
  have ans := readCall_reach (store tags δ blank) (flow_rep δ blank x₀ i)
    (link.sound (rt.trans r) hw)
  rw [← query_sound tags δ blank x₀ rt q]
  exact Option.bind_eq_some_iff.mpr ⟨w,hw,ans⟩

theorem fair_prefix {p : Nat → Term} (start : p 0 = input tags δ blank x₀)
    (advance : ∀ i, Reach (p i) (p (i+1))) (fair : DevelopmentFair p) (depth : Nat) :
    ∃ n, ∀ j ≥ n, ∀ i ≤ depth, query tags (p j) i = some (clock (tick δ blank) i x₀) := by
  obtain ⟨d,k⟩ := read_prefix tags δ blank x₀ Shield.inner depth
  have r := Shield.inner.later (d+0) (input tags δ blank x₀)
  have from0 : Reach (p 0) (Shield.inner.atTime (d+0) (input tags δ blank x₀)) := by
    rw [start]
    exact r
  obtain ⟨m,reach⟩ := full_cofinal from0
  obtain ⟨n,catchup⟩ := catch_up fair m
  refine ⟨n,?_⟩
  intro j nj i hi
  have rj : Reach (p n) (p j) := by
    induction nj with
    | refl => exact .refl
    | step _ ih => exact ih.trans (advance _)
  exact Live.persist tags δ blank x₀ r ((reach.trans catchup).trans rj) (k 0 i hi)
end Live
namespace Live.Universal
open TwoScans TwoScans.Term TwoScans.Automata Turing
open DirectMemory DirectTerminal DirectPost DirectOutput MultiwayFork
open MultiwayObstruction (Reach)
open DirectCertified (symbols)
open Shield.Universal (TM)
variable {P : Type} [FinStates P] [DecidableEq P] [Inhabited P]

theorem via_fair (M : TM P) (p x y : List Bool) (f : Nat → Term)
    (start : f 0 = seed M p x) (advance : ∀ i, Reach (f i) (f (i+1)))
    (fair : Shield.DevelopmentFair f) :
    (∃ t, Reach (seed M p x) t ∧ returned P t y) ↔
      ∃ n, ∀ j ≥ n, returned P (f j) y := by
  constructor
  · unfold seed
    rw [via_clock]
    rintro ⟨i,hs,hb⟩
    obtain ⟨n,k⟩ := fair_prefix (symbols P) (extend (instruction M)) default
      (liftTape (DirectPost.start (BinaryInput.tape p x))) start advance fair i
    exact ⟨n,fun j le => ⟨i,_,k j le i le_rfl,hs,hb⟩⟩
  · rintro ⟨n,k⟩
    refine ⟨f n,?_,k n le_rfl⟩
    rw [←start]
    clear k
    induction n with
    | zero => exact .refl
    | succ i ih => exact ih.trans (advance i)
end Live.Universal
