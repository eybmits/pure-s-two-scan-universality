import MultiwayExhibit
import MultiwayReport

/-! Concrete full-cone history-set observation. The reported histories are
possible causal ancestors, a property of this snapshot, not necessarily the
history taken by the particular reduction that arrived at it. -/
namespace MultiwayRetrospective
open TwoScans TwoScans.Frames MultiwayCuts DirectMemory MultiwayFork MultiwayReport
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

def observe (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) :=
  read tags (MultiwayExhibit.witness tags δ blank)

theorem history_sets (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) (x : Tape Q Γ) :
    Guarantees (encoded tags δ blank x) (observe tags δ blank) (fun w => ∃ y, Run δ blank x w y) := by
  apply all_reducts (r:=MultiwayExhibit.witness tags δ blank)
  exact {
    zero := MultiwayExhibit.witness_nil tags δ blank
    valid := MultiwayExhibit.witness_valid tags δ blank
    step := fun x _ _ _ _ => MultiwayExhibit.witness_reach tags δ blank x
    bound := fun x _ _ => MultiwayExhibit.witness_size tags δ blank x }

/-- Each possible-history observation has a *concrete reachable ancestor*
within the raw unrestricted cone; its distinguished interval ends in an
actual S-subtree decoding to the source configuration. -/
theorem native_ancestor (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) (x y : Tape Q Γ)
    (w : List Bool) (t : Term) (reached : Reach (encoded tags δ blank x) t)
    (run : Run δ blank x w y) (seen : w ∈ observe tags δ blank t) :
    let e := compiled tags δ blank
    ∃ (u : Term) (h : Heap Q Γ) (ctx : Context),
      Reach (encoded tags δ blank x) (DirectS.pair (MultiwayHistories.freeze (seed tags δ blank x)) u) ∧
      Reach (DirectS.pair (MultiwayHistories.freeze (seed tags δ blank x)) u) t ∧
      u = ctx.fill (e.checkpoint h) ∧ Decode.read tags (e.checkpoint h) = some y := by
  obtain ⟨v,rfl,rv⟩ := MultiwayHistories.wrapped_cone reached
  change w ∈ read tags _ _ at seen
  rw [read_on] at seen
  obtain ⟨u,hw,uv⟩ := (MultiwayHistories.collects
    (fun _ _ => MultiwayExhibit.witness_size tags δ blank x) _ _).mp seen
  obtain ⟨u',h,ctx,hw',eq,dec⟩ := MultiwayExhibit.witness_reads tags δ blank x run
  rw [hw] at hw'
  cases hw'
  exact ⟨u,h,ctx,MultiwayHistories.lift_body _ (MultiwayExhibit.seed_reaches_witness tags δ blank x hw),
    MultiwayHistories.lift_body _ uv,eq,dec⟩

end MultiwayRetrospective
#print axioms MultiwayRetrospective.history_sets
#print axioms MultiwayRetrospective.native_ancestor
