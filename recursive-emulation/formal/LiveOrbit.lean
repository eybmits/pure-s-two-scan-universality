import LiveBound
import LiveDecode
import LiveSize
namespace Live
open TwoScans TwoScans.Term TwoScans.Frames
open DirectMemory MultiwayFork DirectS Shield
open MultiwayObstruction (Reach)
local infixl:70 " ⋄ " => Term.app
variable {a b c d t u v w l r x y : Term}
open DirectMemory.Compiled (marker)
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

open DirectTerminal (clock)

variable (tags : Tags Q Γ) (δ : Q → Γ → Instruction Q Γ) (blank : Γ) (x₀ : Tape Q Γ)
def query (t : Term) (i : Nat) := sampleTape tags (locate tags) i t

theorem recursive_orbit (f : Sweep) :
    ∃ offset age : Nat → Nat, offset 0 = 0 ∧ age 0 = 0 ∧ Monotone offset ∧
      ∀ n k, iter (locate tags) n (f.atTime (offset n + k) (input tags δ blank x₀)) =
        some (f.atTime (age n + k) (node tags δ blank (flow δ blank x₀ n))) :=
  LateLink.iter_trace (configs := fun i => node tags δ blank (flow δ blank x₀ i))
    (recursive_step tags δ blank x₀) f

theorem query_bound {i : Nat} {y : Tape Q Γ} (q : query tags t i = some y) :
    i < size t := by
  obtain ⟨_,hit,_⟩ := Option.bind_eq_some_iff.mp q
  exact iter_bound (locate tags) (successor_shrink _ _) hit

theorem query_sound {i : Nat} {y : Tape Q Γ} (rt : Reach (input tags δ blank x₀) t)
    (q : query tags t i = some y) : clock (tick δ blank) i x₀ = y := by
  obtain ⟨u,hit,ans⟩ := Option.bind_eq_some_iff.mp q
  have link := LateLink.iter_link (configs := fun j => node tags δ blank (flow δ blank x₀ j))
    (recursive_step tags δ blank x₀) i
  have res := readCall_reach (store tags δ blank) (flow_rep δ blank x₀ i) (link.sound rt hit)
  exact Option.some.inj (res.symm.trans ans)

theorem read_prefix (f : Sweep) (depth : Nat) :
    ∃ start, ∀ k, ∀ i ≤ depth,
      query tags (f.atTime (start+k) (input tags δ blank x₀)) i =
        some (clock (tick δ blank) i x₀) := by
  obtain ⟨start,ok⟩ := LateLink.simultaneous
    (configs := fun j => node tags δ blank (flow δ blank x₀ j))
    (recursive_step tags δ blank x₀) f depth
  refine ⟨start,fun k i le => ?_⟩
  obtain ⟨j,_,r⟩ := ok k i le
  change iter _ _ (f.atTime _ (input tags δ blank x₀)) = _ at r
  rw [query,sampleTape,r,Option.bind_some]
  exact readCall_reach (store tags δ blank) (flow_rep δ blank x₀ i) (f.later _ _)

theorem exact_reach (i : Nat) (y : Tape Q Γ) :
    (∃ t, Reach (input tags δ blank x₀) t ∧ query tags t i = some y) ↔
      clock (tick δ blank) i x₀ = y := by
  constructor
  · rintro ⟨_,r,h⟩
    exact query_sound tags δ blank x₀ r h
  · rintro rfl
    obtain ⟨n,k⟩ := read_prefix tags δ blank x₀ Shield.inner i
    exact ⟨_,Shield.inner.later _ _,k 0 i le_rfl⟩
end Live
