import DepthRead

/-! The tree alone determines the cut. For a nonempty history the
whole-tree query returns the single correct physical event, or nothing.
In particular, two different machine histories that happen to have
equal configurations need not be identified. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
namespace Branch
variable {X : Type} {N p q n : Nat} {t u v l r a b : Term}
variable {h : X} {d : Bool} {C D : Cut} {s₀ : Sector X} {M : Protocol N X}
open Sector Cut

def Protocol.expected (M : Protocol N X) (s : Sector X) : List Bool → List Event
  | [] => match s with
    | .root _ => []
    | .arm h d => [M.item h d]
  | b::w => match s with
    | .root h => M.expected (.arm h b) w
    | .arm h d => M.expected (.arm (M.next h d) b) w

def Protocol.follow (M : Protocol N X) (h : X) : List Bool → X
  | [] => h
  | b::w => M.follow (M.next h b) w

theorem Protocol.skip (M : Protocol N X) (h d b w) :
    M.expected (.arm h d) (b::w)=M.expected (.root (M.next h d)) (b::w) := by
  rfl

theorem Protocol.last (M : Protocol N X) (h : X) (w d) :
    M.expected (.root h) (w++[d])=[M.item (M.follow h w) d] := by
  induction w generalizing h with
  | nil => rfl
  | cons b w ih =>
    rw [List.cons_append,expected,follow]
    have a : ∀ l : List Bool, l ≠ [] → M.expected (.arm h b) l =
        M.expected (.root (M.next h b)) l := by
      rintro (_|⟨c,l⟩) g
      · contradiction
      exact M.skip h b c l
    exact (a _ (by simp)).trans (ih _)

theorem Align.read (z : Align M s₀ C p t) (w) :
    collect N p t w = if C.contains w then M.expected s₀ w else [] := by
  induction z generalizing w with
  | fresh h d =>
    have e : receipts (M.fresh h d)=[] :=
      (entry_views (M.labNF h d) (M.bodyNF h d) (M.argNF h)).1
    simp [collect_empty e,contains]
  | @done h d t C z ih =>
    rw [read_done,ih]
    cases w with
    | nil =>
      have c : C.contains []=true := by
        cases e : C.contains [] with
        | false => exact False.elim (z.nonempty (absent e))
        | true => rfl
      simp [takeHere,c,Protocol.expected]
    | cons b w => simp only [M.skip h d b w,takeHere]; rfl
  | split a b ih jh =>
    rw [read_fork a.busy b.busy]
    cases w with
    | nil => rfl
    | cons d w =>
      cases d
      · exact ih w
      · exact jh w
  | silent _ g _ _ =>
    rw [collect_empty (clean g).1]
    cases w with
    | nil => rfl
    | cons b w => cases b <;> simp [bud,contains]
  | left j g z ih => rw [read_left j g z.busy,ih]
  | right j g e _ ih => rw [read_right j e g,ih]
  | shift j _ ih => rw [collect_phase j,ih]

/-- Word queries have no transition table parameter. -/
def visible (N : Nat) (t : Term) (w : List Bool) :=
  w.isEmpty || !(collect N 0 t w).isEmpty

theorem Align.visible_iff (z : Align M (.root h) C 0 t) (w : List Bool) :
    visible N t w = C.contains w := by
  unfold visible
  rw [z.read]
  have a : ∀ (v : List Bool) (x : X) (b), ∃ e, M.expected (.arm x b) v=[e] := by
    intro v
    induction v with
    | nil => exact fun x b => ⟨_,rfl⟩
    | cons c v ih => exact fun x b => ih (M.next x b) c
  cases w with
  | nil =>
    cases e : C.contains [] with
    | false => exact False.elim (z.nonempty (absent e))
    | true => rfl
  | cons d w =>
    obtain ⟨e,eq⟩ := a w h d
    change (false || !(if C.contains (d::w) then M.expected (.arm h d) w else []).isEmpty) = _
    rw [eq]; cases C.contains (d::w) <;> rfl

theorem Align.unique (z : Align M (.root h) C 0 t) (a : Align M (.root h) D 0 t) :
    C=D := Cut.ext (fun w => (z.visible_iff w).symm.trans (a.visible_iff w))

theorem Align.event (z : Align M (.root h) C 0 t) (w : List Bool) (d : Bool) :
    collect N 0 t (w++[d]) =
      if visible N t (w++[d]) then [M.item (M.follow h w) d] else [] := by
  rw [z.visible_iff,z.read,M.last]

end Branch
end DepthS
