import MultiwayCuts
import MultiwayFinitePast
import MultiwayObstruction

/-! A finite retrospective observer. Its reachability test searches the
possible past of an observed finite term. It need not be a small structural
reader. An immutable copy of the finite seed makes the input available
from the snapshot alone. -/
namespace MultiwayHistories
open TwoScans TwoScans.Term TwoScans.Frames MultiwayCuts MultiwayFinitePast
open MultiwayFork DirectMemory DirectS

def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => [] :: ((words n).map (false :: ·) ++ (words n).map (true :: ·))

theorem words_iff (n) (w : List Bool) : w ∈ words n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero => cases w <;> simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons b bs => cases b <;> simp [words,ih]

abbrev Witness := List Bool → Option Term

def collect (witness : Witness) (t : Term) : Finset (List Bool) :=
  ((words (size t)).filter (fun w => (witness w).any (fun u => reachable u t))).toFinset

theorem collects {witness : Witness}
    (bound : ∀ w u, witness w = some u → w.length ≤ size u) (t : Term) (w : List Bool) :
    w ∈ collect witness t ↔ ∃ u, witness w = some u ∧ Reach u t := by
  simp only [collect,List.mem_toFinset,List.mem_filter,words_iff]
  cases hu : witness w with
  | none => simp
  | some u =>
    simp only [Option.any_some,Option.some.injEq,exists_eq_left',reachable_iff]
    exact ⟨And.right,fun h => ⟨(bound _ _ hu).trans (size_reachable h),h⟩⟩

theorem persistent {witness : Witness}
    (bound : ∀ w u, witness w = some u → w.length ≤ size u)
    {a b : Term} (r : Reach a b) : collect witness a ⊆ collect witness b := by
  intro w hw
  obtain ⟨u,wh,p⟩ := (collects bound _ _).mp hw
  exact (collects bound _ _).mpr ⟨u,wh,p.trans r⟩

theorem possible {witness : Witness} {seed : Term}
    (bound : ∀ w u, witness w = some u → w.length ≤ size u)
    (native : ∀ w u, witness w = some u → Reach seed u) (w : List Bool) :
    (∃ t, Reach seed t ∧ w ∈ collect witness t) ↔ ∃ t, witness w = some t := by
  constructor
  · rintro ⟨t,_,seen⟩
    obtain ⟨u,h,_⟩ := (collects bound _ _).mp seen
    exact ⟨u,h⟩
  · rintro ⟨u,h⟩
    exact ⟨u,native _ _ h,(collects bound _ _).mpr ⟨u,h,.refl⟩⟩

/-- The header is a pure-S normal form. It records syntax without performing
a contraction or evaluating a transition. -/
def freeze : Term → Term
  | .s => .s
  | .app l r => pair (freeze l) (freeze r)

def thaw : Term → Option Term
  | .s => some .s
  | .app (.app .s l) r => return .app (← thaw l) (← thaw r)
  | _ => none

theorem thaw_freeze (t : Term) : thaw (freeze t) = some t := by
  induction t with
  | s => rfl
  | app l r il ir => simp [freeze,pair,thaw,il,ir]

theorem normal_freeze (t : Term) : nf (freeze t) = true := by
  induction t with
  | s => rfl
  | app l r il ir => simp [freeze,il,ir]

theorem size_freeze (t : Term) : size (freeze t) + 1 = 2 * size t := by
  induction t with
  | s => rfl
  | app l r il ir => simp only [freeze,pair,size]; omega

def wrapped (seed : Term) := pair (freeze seed) seed

theorem wrapped_size (s : Term) : size (wrapped s) = 3 * size s := by
  have := size_freeze s
  simp only [wrapped,pair,size]; omega

private theorem wrapped_step {seed t y : Term} (edge : Step (pair (freeze seed) t) y) :
    ∃ u, y = pair (freeze seed) u ∧ Step t u := by
  cases edge with
  | left r inside =>
    have n : nf (app s (freeze seed)) = true := by simp [normal_freeze]
    exact False.elim ((nf_iff_normal _).mp n _ inside)
  | right _ inside => exact ⟨_,rfl,inside⟩

theorem wrapped_cone {seed t y : Term} (r : Reach (pair (freeze seed) t) y) :
    ∃ u, y = pair (freeze seed) u ∧ Reach t u := by
  induction r with
  | refl => exact ⟨_,rfl,.refl⟩
  | tail _ edge ih =>
    obtain ⟨v,rfl,prior⟩ := ih
    obtain ⟨w,rfl,h⟩ := wrapped_step edge
    exact ⟨w,rfl,prior.tail h⟩

theorem lift_body (seed : Term) {a b : Term} (r : Reach a b) :
    Reach (pair (freeze seed) a) (pair (freeze seed) b) :=
  (Context.right (app s (freeze seed)) .hole).lift r

end MultiwayHistories
#print axioms MultiwayHistories.collects
#print axioms MultiwayHistories.wrapped_cone
