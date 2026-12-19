import MultiwayHistories

/-! All-reduct monotonicity and cofinal coverage for a history-set observer.
The normal header recovers the input from a raw snapshot. The underlying
canonical native witnesses must be certified separately for the chosen
source table. -/
namespace MultiwayReport
open TwoScans TwoScans.Term TwoScans.Frames DirectMemory DirectS MultiwayCuts
open MultiwayFork MultiwayHistories
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

abbrev Rule (Q Γ : Type) := Tape Q Γ → Witness

/-- Specified completely even on malformed terms. The rule is fixed for a
machine; the current term is the only run-dependent argument. -/
def read (tags : Tags Q Γ) (rule : Rule Q Γ) : Term → Finset (List Bool)
  | .app (.app .s header) body =>
    ((thaw header).bind (Decode.read tags)).elim ∅ (fun x => collect (rule x) body)
  | _ => ∅

def encoded (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) (x : Tape Q Γ) :=
  wrapped (seed tags δ blank x)

theorem input_linear (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) :
    ∃ a b, ∀ x, size (encoded tags δ blank x) ≤ a + b*(x.focus.length+x.opposite.length) := by
  obtain ⟨a,b,cap⟩ := seed_linear tags δ blank
  refine ⟨3*a,3*b,fun x => ?_⟩
  rw [encoded,wrapped_size,Nat.mul_assoc]
  exact Nat.mul_add 3 a (b*(x.focus.length+x.opposite.length)) ▸ Nat.mul_le_mul_left 3 (cap x)

theorem read_on (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ)
    (rule : Rule Q Γ) (x : Tape Q Γ) (body : Term) :
    read tags rule (pair (freeze (seed tags δ blank x)) body) = collect (rule x) body := by
  have decoded : Decode.read tags (seed tags δ blank x) = some x :=
    read_checkpoint tags δ blank (Heap.represents_initial x)
  simp [read,pair,thaw_freeze,decoded]

theorem prefix_run (δ : Choices Q Γ) (blank : Γ) {x y : Tape Q Γ} (pre suf : List Bool)
    (run : Run δ blank x (pre ++ suf) y) : ∃ z, Run δ blank x pre z := by
  induction pre generalizing x with
  | nil => exact ⟨_,.nil _⟩
  | cons b bs ih =>
    cases run with
    | cons _ edge later =>
      obtain ⟨z,h⟩ := ih later
      exact ⟨z,.cons b edge h⟩

structure Rules (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) (r : Rule Q Γ) : Prop where
  zero (x) : r x [] = some (seed tags δ blank x)
  valid (x w) : (∃ t, r x w = some t) ↔ ∃ y, Run δ blank x w y
  step (x w b t u) : r x w = some t → r x (w++[b]) = some u → Reach t u
  bound (x w t) : r x w = some t → w.length ≤ size t

variable {tags : Tags Q Γ} {δ : Choices Q Γ} {blank : Γ} {r : Rule Q Γ}

theorem Rules.ancestor (h : Rules tags δ blank r) (x : Tape Q Γ) (pre suf : List Bool)
    {u} (seen : r x (pre++suf) = some u) : ∃ t, r x pre = some t ∧ Reach t u := by
  induction suf using List.reverseRecOn generalizing u with
  | nil => exact ⟨u,by simpa using seen,.refl⟩
  | append_singleton tail b ih =>
    rw [←List.append_assoc] at seen
    obtain ⟨z,run⟩ := (h.valid x _).mp ⟨_,seen⟩
    obtain ⟨v,prior⟩ := (h.valid x _).mpr (prefix_run δ blank (pre++tail) [b] run)
    obtain ⟨t,e,path⟩ := ih prior
    exact ⟨t,e,path.trans (h.step _ _ _ _ _ prior seen)⟩

theorem Rules.native (h : Rules tags δ blank r) (x : Tape Q Γ) (w : List Bool) (t : Term)
    (seen : r x w = some t) : Reach (seed tags δ blank x) t := by
  obtain ⟨u,base,edge⟩ := h.ancestor x [] w (by simpa using seen)
  rw [h.zero x] at base
  exact (Option.some.inj base).symm ▸ edge

/-- Exact soundness and existential range, persistence for all unrestricted
reductions, prefix closure, and simultaneous cofinality from every reduct.
Cofinality permits the common extension to report additional valid histories. -/
def Guarantees (e : Term) (D : Term → Finset (List Bool)) (valid : List Bool → Prop) :=
  (∀ t w, Reach e t → w ∈ D t → valid w) ∧
  (∀ w, valid w ↔ ∃ t, Reach e t ∧ w ∈ D t) ∧
  (∀ t u, Reach e t → Reach t u → D t ⊆ D u) ∧
  (∀ t a b, Reach e t → a++b ∈ D t → a ∈ D t) ∧
  (∀ t, Reach e t → ∀ hs : Finset (List Bool), (∀ w ∈ hs, valid w) →
    ∃ u, Reach t u ∧ hs ⊆ D u)

theorem all_reducts (h : Rules tags δ blank r) (x : Tape Q Γ) :
    Guarantees (encoded tags δ blank x) (read tags r) (fun w => ∃ y, Run δ blank x w y) := by
  let E := seed tags δ blank x
  have exactSound t w (rt : Reach (wrapped E) t) (obs : w ∈ read tags r t) : ∃ y, Run δ blank x w y := by
    obtain ⟨v,rfl,hv⟩ := wrapped_cone rt
    rw [read_on] at obs
    obtain ⟨u,atU,_⟩ := (collects (h.bound x) _ _).mp obs
    exact (h.valid x w).mp ⟨u,atU⟩
  have occurs w (hw : ∃ y, Run δ blank x w y) : ∃ t, Reach (wrapped E) t ∧ w ∈ read tags r t := by
    obtain ⟨t,rt,member⟩ := (possible (h.bound x) (h.native x) w).mpr ((h.valid x w).mpr hw)
    refine ⟨_,lift_body E rt,?_⟩
    rw [read_on]
    exact member
  have persists t u (rt : Reach (wrapped E) t) (tu : Reach t u) : read tags r t ⊆ read tags r u := by
    obtain ⟨v,rfl,hv⟩ := wrapped_cone rt
    obtain ⟨w,rfl,hw⟩ := wrapped_cone tu
    rw [read_on,read_on]
    exact persistent (h.bound x) hw
  refine ⟨exactSound,fun w => ⟨occurs w,fun ⟨t,rt,m⟩ => exactSound t w rt m⟩,persists,?_,?_⟩
  · intro t a b rt obs
    obtain ⟨v,rfl,hv⟩ := wrapped_cone rt
    rw [read_on] at obs ⊢
    obtain ⟨u,w,uv⟩ := (collects (h.bound x) _ _).mp obs
    obtain ⟨z,pre,hz⟩ := h.ancestor x a b w
    exact (collects (h.bound x) _ _).mpr ⟨z,pre,hz.trans uv⟩
  · intro t rt hs legal
    exact MultiwayObstruction.finite_reports_coexist (wrapped E) (read tags r) persists hs
      (fun w mem => occurs w (legal w mem)) rt

end MultiwayReport
#print axioms MultiwayReport.all_reducts
