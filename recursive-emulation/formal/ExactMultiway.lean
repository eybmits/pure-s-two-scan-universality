import ShieldTape
import ShieldLimit
import ShieldBounds

namespace Shield
open TwoScans TwoScans.Term TwoScans.Frames DirectS
open MultiwayObstruction (Reach)
open DirectMemory MultiwayFork
local infixl:70 " ⋄ " => Term.app
open MultiwayProduct (SetOfWords History)
open DirectMemory.Compiled (Key marker resultTag directory address)
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
open MultiwayPermissions (rootAnd empty_node left_node right_node)
variable {tags : Tags Q Γ} {δ : Choices Q Γ} {blank : Γ} {x y : Tape Q Γ} {t u : Term}
open MultiwayProduct (PrefixClosed)

omit [DecidableEq Q] [DecidableEq Γ] in
theorem run_unique {w : History} {z : Tape Q Γ}
    (p : Run δ blank x w y) (q : Run δ blank x w z) : y = z := by
  induction p generalizing z with
  | nil => cases q; rfl
  | cons b first rest ih =>
    cases q with
    | cons _ second more =>
      rw [first] at second
      cases second
      exact ih more

/-- All configurations reported anywhere are precisely those reached by the source run. -/
theorem query_iff (rt : Reach (input tags δ blank x) t) (w : History) (y : Tape Q Γ) :
    query tags t w = some y ↔ w ∈ report tags t ∧ Run δ blank x w y := by
  constructor
  · intro h
    have mem : w ∈ report tags t := by
      by_contra miss
      simp [query,miss] at h
    obtain ⟨z,r,get⟩ := tape_readout rt w mem
    rw [h] at get
    cases get
    exact ⟨mem,r⟩
  · rintro ⟨mem,r⟩
    obtain ⟨z,r',get⟩ := tape_readout rt w mem
    rw [run_unique r r']
    exact get

theorem query_legal (tags : Tags Q Γ) (w : History) (y : Tape Q Γ) :
    (∃ t, Reach (input tags δ blank x) t ∧ query tags t w = some y) ↔ Run δ blank x w y := by
  constructor
  · rintro ⟨t,rt,h⟩
    exact ((query_iff rt w y).mp h).2
  · intro r
    obtain ⟨t,rt,mem⟩ := occurs tags (show Legal δ blank x w from ⟨_,r⟩)
    exact ⟨_,rt,(query_iff rt w y).mpr ⟨mem,r⟩⟩

theorem query_fair {p : Nat → Term} (start : p 0 = input tags δ blank x)
    (step : ∀ i, Reach (p i) (p (i+1))) (fair : DevelopmentFair p)
    {w} (r : Run δ blank x w y) :
    ∃ n, ∀ j ≥ n, query tags (p j) w = some y := by
  obtain ⟨n,h⟩ := fair_progress start step fair (show Legal δ blank x w from ⟨_,r⟩)
  have path (i) : Reach (input tags δ blank x) (p i) := by
    induction i with
    | zero => rw [start]
    | succ i ih => exact ih.trans (step i)
  exact ⟨n,fun j hj => (query_iff (path j) w y).mpr ⟨h j hj,r⟩⟩

/-- An explicit binary machine for the obstruction. Both bits are always enabled. -/
def loopTable : Choices Unit Unit := fun _ _ _ => some ⟨(),(),true⟩

theorem loop_run (x : Tape Unit Unit) (w : History) : Legal loopTable () x w := by
  induction w generalizing x with
  | nil => exact ⟨_,.nil x⟩
  | cons b w ih =>
    obtain ⟨y,r⟩ := ih (Heap.tapeAdvance x ⟨(),(),true⟩)
    exact ⟨y,.cons b (by rfl) r⟩

theorem no_total_coverage (origin : Term) (out : Term → SetOfWords) (x : Tape Unit Unit)
    (mono : ∀ {a b}, Reach origin a → Reach a b → out a ⊆ out b)
    (add : ∀ {a w}, Reach origin a → Legal loopTable () x w → Ready (out a) w →
      ∃ b, Reach a b ∧ out b = insert w (out a)) :
    ∃ z, Legal loopTable () x z ∧
    ∃ p : Nat → Term, p 0 = origin ∧ (∀ i, Step (p i) (p (i+1))) ∧ (∀ i, z ∉ out (p i)) := by
  obtain ⟨v,_,hm⟩ := Finset.exists_max_image (insert [] (out origin)) List.length
    ⟨[],Finset.mem_insert_self _ _⟩
  let z := true :: List.replicate v.length true
  have miss : z ∉ out origin := by
    intro hz
    have := hm z (Finset.mem_insert_of_mem hz)
    simp [z] at this
  refine ⟨z,loop_run x z,avoidance origin out z miss mono add ?_⟩
  intro n
  refine ⟨List.replicate n false,by simp,loop_run _ _,?_⟩
  rintro ⟨b,eq⟩
  have hit : true ∈ List.replicate n false := by rw [←eq]; simp [z]
  simp at hit

end Shield
