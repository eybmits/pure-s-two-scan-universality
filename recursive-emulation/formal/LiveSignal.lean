import LiveWatch
import LiveResult
namespace Live
open TwoScans TwoScans.Term TwoScans.Frames
open DirectMemory MultiwayFork DirectS Shield
open MultiwayObstruction (Reach)
local infixl:70 " ⋄ " => Term.app
variable {a b c d t u v w l r x y : Term}
open DirectMemory.Compiled (marker)
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

open DirectTerminal (clock)

variable (tags : Tags Q Γ) (pred : Q → Bool) (δ : Q → Γ → Instruction Q Γ)
  (blank : Γ) (x₀ : Tape Q Γ)
theorem accepts_sound (rt : Reach (input tags δ blank x₀) t) (h : accepts tags pred t) :
    ∃ i, pred (clock (tick δ blank) i x₀).control.state = true := by
  obtain ⟨i,v,hv,j,mem,hit⟩ := (detect_iff _ _ _ _).mp h
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
  have link := LateLink.iter_link (configs := fun j => node tags δ blank (flow δ blank x₀ j))
    (recursive_step tags δ blank x₀) i
  have r := link.sound rt hv
  have e : k = (flow δ blank x₀ i).opposite.tag := by
    by_contra miss
    have d := alarm_off (store tags δ blank) (flow δ blank x₀ i) miss r
    change route (alarmPath (tags.items.idxOf k)) v = none at d
    rw [d] at hit
    contradiction
  subst k
  have k := (List.mem_filter.mp hk).2
  exact ⟨i,by simpa [Desc.tag,(flow_rep δ blank x₀ i).1] using k⟩

theorem accepts_after (s : Sweep) {i : Nat}
    (flag : pred (clock (tick δ blank) i x₀).control.state = true) :
    ∃ n, ∀ k, accepts tags pred (s.atTime (n+k) (input tags δ blank x₀)) := by
  let e := store tags δ blank
  let h := flow δ blank x₀ i
  have mem : tags.items.idxOf h.opposite.tag ∈ ports tags pred := by
    apply List.mem_map.mpr
    refine ⟨h.opposite.tag,List.mem_filter.mpr ⟨tags.cover _,?_⟩,rfl⟩
    simpa [h,Desc.tag,(flow_rep δ blank x₀ i).1] using flag
  have link := LateLink.iter_link (configs := fun j => node tags δ blank (flow δ blank x₀ j))
    (recursive_step tags δ blank x₀) i
  obtain ⟨n,l,hit⟩ := (link.comp (alarm_on e h).late).transfer s
  refine ⟨n,fun k => ?_⟩
  obtain ⟨v,hv,ok⟩ := Option.bind_eq_some_iff.mp (hit k)
  apply (detect_iff _ _ _ _).mpr
  refine ⟨i,v,hv,_,mem,?_⟩
  exact Option.isSome_iff_exists.mpr ⟨_,ok⟩

theorem accepts_exact :
    (∃ t, Reach (input tags δ blank x₀) t ∧ accepts tags pred t) ↔
      ∃ i, pred (clock (tick δ blank) i x₀).control.state = true := by
  constructor
  · rintro ⟨t,r,h⟩
    exact accepts_sound tags pred δ blank x₀ r h
  · rintro ⟨i,h⟩
    obtain ⟨n,k⟩ := accepts_after tags pred δ blank x₀ Shield.inner h
    exact ⟨_,Shield.inner.later _ _,k 0⟩
end Live
namespace Live.Universal
open TwoScans TwoScans.Term TwoScans.Automata Turing
open DirectMemory DirectTerminal DirectPost DirectOutput MultiwayFork
open MultiwayObstruction (Reach)
open DirectCertified (symbols)
open Shield.Universal (TM)
variable {P : Type} [FinStates P] [DecidableEq P] [Inhabited P]

def test (P : Type) [FinStates P] [DecidableEq P] :=
  accepts (symbols P) (fun q => decide (q = .signal))

theorem test_iff (M : TM P) (p x : List Bool) :
    (∃ t, Reach (seed M p x) t ∧ test P t) ↔
      ∃ y t, Reach (seed M p x) t ∧ returned P t y := by
  unfold test seed
  rw [accepts_exact]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨_,(via_clock M _ _).mpr ⟨i,of_decide_eq_true h,rfl⟩⟩
  · rintro ⟨y,h⟩
    obtain ⟨i,hi,_⟩ := (via_clock M _ y).mp h
    exact ⟨i,decide_eq_true hi⟩
end Live.Universal
