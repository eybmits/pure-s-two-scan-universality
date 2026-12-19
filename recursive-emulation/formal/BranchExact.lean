import BranchCuts

/-! Visibility gives exactly finite rooted binary cuts, with correct physical
labels. A logical edge can be added alone from each chosen representative.
Any reduct admits all legal future edges, possibly accompanied by further
progress. There is no single-valued choice of one actual machine branch. -/
namespace Live.Branch
open TwoScans TwoScans.Term TwoScans.Automata
open DirectMemory MultiwayFork DirectS Shield
open MultiwayObstruction (Reach)

theorem regular (n m : Nat) (w : List Bool) :
    Regular (fun t => visible n m t w) := by
  have simplePath (a : Bool) (v : List Bool) : Simple (walk n m (a::v)) := by
    induction v generalizing a with
    | nil =>
      have eq : walk n m [a] = choose n m a := by
        funext t
        simp [walk,seqS]
      rw [eq]; exact simple n m a
    | cons b w ih => exact Simple.seq (simple _ _ _) (ih b)
  cases w with
  | nil => exact ⟨Unit,inferInstance,⟨(),fun _ _ => ()⟩,fun _ => true,fun _ => Iff.rfl⟩
  | cons a w => exact Simple.defined (simplePath a w)

theorem finite_cut (n m : Nat) (t : Term) :
    ∃ c : Cut, c.seen [] ∧ visible n m t = c.seen := by
  induction t using WellFounded.induction (measure size).wf with
  | h t ih =>
    have child (a : Bool) : ∃ c : Cut, ∀ w, visible n m t (a::w) ↔ c.seen w := by
      cases h : choose n m a t with
      | none => exact ⟨.empty,fun w => by simp [visible,walk,seqS,h,Cut.seen]⟩
      | some v =>
        obtain ⟨c,_,e⟩ := ih v ((simple _ _ _).shrink h)
        refine ⟨c,fun w => ?_⟩
        rw [← e]
        simp [visible,walk,seqS,h]
    obtain ⟨l,hl⟩ := child false
    obtain ⟨r,hr⟩ := child true
    refine ⟨.node l r,trivial,?_⟩
    funext w
    apply propext
    cases w with
    | nil => exact iff_of_true rfl trivial
    | cons a w => cases a; exact hl w; exact hr w

namespace Cut

private theorem add_root (c : Cut) : ∃ d : Cut, ∀ v, d.seen v ↔ c.seen v ∨ v = [] := by
  cases c with
  | empty =>
    refine ⟨.node .empty .empty,?_⟩
    rintro (_|⟨a,w⟩)
    · exact iff_of_true trivial (.inr rfl)
    · cases a <;> simp [seen]
  | node l r =>
    refine ⟨.node l r,fun v => ⟨.inl,?_⟩⟩
    rintro (h|rfl)
    · exact h
    · trivial

private theorem attach (a : Bool) (l r : Cut) (w : List Bool)
    (h : ∃ c : Cut, ∀ v, c.seen v ↔ (if a then r else l).seen v ∨ v = w) :
    ∃ d : Cut, ∀ v, d.seen v ↔ (node l r).seen v ∨ v = a::w := by
  obtain ⟨j,hj⟩ := h
  cases a with
  | false =>
    refine ⟨.node j r,?_⟩
    rintro (_|⟨a,v⟩)
    · exact iff_of_true trivial (.inl trivial)
    · cases a <;> simp [seen,hj]
  | true =>
    refine ⟨.node l j,?_⟩
    rintro (_|⟨a,v⟩)
    · exact iff_of_true trivial (.inl trivial)
    · cases a <;> simp [seen,hj]

theorem extend {c : Cut} {w : List Bool} (k : c.seen w) (a : Bool) :
    ∃ d : Cut, ∀ v, d.seen v ↔ c.seen v ∨ v = w ++ [a] := by
  induction w generalizing c with
  | nil =>
    cases c with
    | empty => contradiction
    | node l r => exact attach a l r [] (add_root _)
  | cons b w ih =>
    cases c with
    | empty => contradiction
    | node l r =>
      apply attach b l r (w ++ [a])
      apply ih
      cases b <;> exact k

end Cut

variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
variable (tags : Tags Q Γ) (δ : Rules Q Γ) (blank : Γ) (x : Tape Q Γ)

/-- At every observable history, either action can be exposed in isolation
from the chosen representative. All intermediate reductions stutter at the
old cut or the new cut. The target is again a representative, so the
construction iterates in arbitrary admissible orders. -/
theorem local_extension {c : Cut} {w : List Bool} (k : c.seen w) (a : Bool) :
    ∃ d : Cut, d.seen [] ∧
      (∀ v, d.seen v ↔ c.seen v ∨ v = w ++ [a]) ∧
      Reach (realize tags δ blank x c) (realize tags δ blank x d) ∧
      inspect tags w (realize tags δ blank x c) = some (follow δ blank x w) ∧
      inspect tags (w ++ [a]) (realize tags δ blank x d) =
        some (tick (δ a) blank (follow δ blank x w)) ∧
      ∀ z, Reach (realize tags δ blank x c) z → Reach z (realize tags δ blank x d) →
        visible tags.items.length (width tags) z = c.seen ∨
        visible tags.items.length (width tags) z = d.seen := by
  obtain ⟨d,add⟩ := Cut.extend k a
  have hc := Cut.root k
  have hd := (add []).mpr (.inl hc)
  obtain ⟨r,s⟩ := single tags δ blank x hc hd add
  refine ⟨d,hd,add,r,?_,?_,s⟩
  · exact (read_visible tags δ blank x (realize_reach tags δ blank x c) w).mp
      ((realize_visible tags δ blank x hc w).mpr k)
  · rw [← follow_snoc]
    exact (read_visible tags δ blank x (realize_reach tags δ blank x d) _).mp
      ((realize_visible tags δ blank x hd _).mpr ((add _).mpr (.inr rfl)))

/-- The order on cuts agrees with the order on the selected representatives.
Every reduct has the same observation as some representative. -/
theorem exact_cuts :
    let view := visible tags.items.length (width tags)
    let T := seed tags δ blank x
    ∃ F : Cut → Term,
      (∀ c, c.seen [] → Reach T (F c) ∧ view (F c) = c.seen) ∧
      (∀ c d, c.seen [] → d.seen [] → (Reach (F c) (F d) ↔ c.Includes d)) ∧
      (∀ t, Reach T t → ∃ c, c.seen [] ∧ view t = view (F c) ∧
        ∀ w, inspect tags w t = inspect tags w (F c)) := by
  refine ⟨realize tags δ blank x,fun c h => ⟨realize_reach tags δ blank x c,
    funext fun w => propext (realize_visible tags δ blank x h w)⟩,
    fun _ _ i j => order tags δ blank x i j,?_⟩
  intro t rt
  obtain ⟨c,k,e⟩ := finite_cut tags.items.length (width tags) t
  have ec : visible tags.items.length (width tags) t =
      visible tags.items.length (width tags) (realize tags δ blank x c) :=
    e.trans (funext fun w => propext (realize_visible tags δ blank x k w).symm)
  refine ⟨c,k,ec,?_⟩
  intro w
  have rc := realize_reach tags δ blank x c
  have ew := congrFun ec w
  by_cases hit : visible tags.items.length (width tags) t w
  · exact ((read_visible tags δ blank x rt w).mp hit).trans
      ((read_visible tags δ blank x rc w).mp (ew ▸ hit)).symm
  · have off : ∀ u, ¬visible tags.items.length (width tags) u w → inspect tags w u = none := by
      intro u no
      cases he : walk tags.items.length (width tags) w u with
      | none => simp [inspect,he]
      | some v => exact (no (Option.isSome_iff_exists.mpr ⟨v,he⟩)).elim
    exact (off _ hit).trans (off _ (ew ▸ hit)).symm

end Live.Branch
