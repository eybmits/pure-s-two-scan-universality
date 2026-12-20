import DepthRawDirected

/-!
A total, path-sound observation agreeing with every chain can always
select a physically displayed configuration precisely when the reachable
configurations are totally preordered by source reachability. Necessity
allows access to the entire raw term. Sufficiency uses only the finite
image, the machine and its input, with no effectiveness claim.
-/
namespace Live.Branch.Raw.Uniform.Visible
open TwoScans TwoScans.Term DirectMemory Boundary
open Live.Branch.Raw.Uniform.Directed (Future source words words_cover radius)
open MultiwayObstruction (Reach)
open DepthS.Branch (Machine₂ chain_iff)
open DepthS.Branch renaming chain → segmentTree
open DepthS.Branch.Cut (Includes contains)
variable {q k : Nat} {t u : Term} {w z : History} {c : Front}

/-- The union of two finite prefix trees. -/
def combine : Front → Front → Front
  | .empty, r => r
  | l, .empty => l
  | .node l r, .node a b => .node (combine l a) (combine r b)

theorem combine_iff (c d : Front) (v : History) :
    (combine c d).contains v=true ↔ c.contains v=true ∨ d.contains v=true := by
  induction c generalizing d v with
  | empty => simp [combine,contains]
  | node l r il ir =>
    cases d with
    | empty => simp [combine,contains]
    | node a b =>
      cases v with
      | nil => simp [combine,contains]
      | cons f v => cases f; exact il a v; exact ir b v

variable (m : Machine₂ (Letters q) (Letters k)) (zero : m.blank=default)
variable (x : Tape (Letters q) (Letters k))

def Comparable := ∀ w z, Future m (source m x w) (source m x z) ∨
    Future m (source m x z) (source m x w)

/-- Totality is in the type of the reader. Each value must be at an
actual visible address of the term on which it is returned. -/
structure Physical (R : Term → Cfg q k) : Prop where
  path : ∀ t u, Reach (input m x) t → Reach t u → Future m (R t) (R u)
  chain : ∀ t w, Reach (input m x) t → word t=some w → R t=source m x w
  located : ∀ t, Reach (input m x) t → ∃ w, present t w ∧ readAt t w=some (Label.of q k (R t))

include zero in
theorem necessary {R : Term → Cfg q k} (h : Physical m x R) : Comparable m x := by
  intro w z
  let c := combine (segmentTree w) (segmentTree z)
  have covers (v : History) : c.contains v=true ↔ v <+: w ∨ v <+: z := by
    rw [show c=combine _ _ from rfl,combine_iff,chain_iff,chain_iff]
  have dom (a : History) (ha : a=w ∨ a=z) :
      Future m (source m x a) (R (rep m x c)) := by
    have le : Includes (segmentTree a) c := by
      intro v e
      apply (covers v).mpr
      rcases ha with rfl|rfl
      · exact .inl ((chain_iff ..).mp e)
      · exact .inr ((chain_iff ..).mp e)
    have r := rep_reach m x (segmentTree a)
    rw [← h.chain _ _ r (rep_chain m x a)]
    exact h.path _ _ r (rep_le m x ((chain_iff ..).mpr List.nil_prefix) le)
  have r := rep_reach m x c
  obtain ⟨v,p,e⟩ := h.located _ r
  have eq : R (rep m x c)=source m x v := by
    have a : Label.of q k (R (rep m x c))=Label.of q k (source m x v) :=
      Option.some.inj (e.symm.trans (sound_all m zero x r p))
    simpa using a
  have hv := (shape_present ..).mpr p
  rw [rep_shape m x ((covers []).mpr (.inl List.nil_prefix))] at hv
  rcases (covers v).mp hv with a|a
  · right
    apply Directed.trans m (dom z (.inr rfl))
    rw [eq]; exact Directed.append m x a
  · left
    apply Directed.trans m (dom w (.inl rfl))
    rw [eq]; exact Directed.append m x a

theorem finite_max (h : Comparable m x) (l : List History) (a : History) :
    ∃ z ∈ a::l, ∀ w ∈ a::l, Future m (source m x w) (source m x z) := by
  induction l with
  | nil =>
    refine ⟨a,List.mem_cons_self,?_⟩
    intro w e
    rw [List.mem_singleton.mp e]
    exact Directed.self m _
  | cons b l ih =>
    obtain ⟨z,k,d⟩ := ih
    have add {v} (e : v ∈ a::l) : v ∈ a::b::l := by
      simp only [List.mem_cons] at e ⊢
      exact e.imp_right Or.inr
    have old {v} (e : v ∈ a::b::l) : v=b ∨ v ∈ a::l := by
      simp only [List.mem_cons] at e ⊢
      exact or_left_comm.mp e
    rcases h b z with hz|hb
    · refine ⟨z,add k,fun w e => ?_⟩
      rcases old e with rfl|g
      · exact hz
      · exact d _ g
    · refine ⟨b,by simp,fun w e => ?_⟩
      rcases old e with rfl|g
      · exact Directed.self m _
      · exact Directed.trans m (d _ g) hb

def Best (c : Front) (z : History) :=
  c.contains z=true ∧ ∀ w, c.contains w=true → Future m (source m x w) (source m x z)

theorem has_best (h : Comparable m x) (root : c.contains []=true) : ∃ z, Best m x c z := by
  let l := (words (radius c)).filter c.contains
  have member (v : History) : v ∈ []::l ↔ c.contains v=true := by
    rw [List.mem_cons,List.mem_filter]
    constructor
    · rintro (rfl|⟨_,e⟩)
      · exact root
      · exact e
    · exact fun g => .inr ⟨words_cover (Directed.length_le g),g⟩
  obtain ⟨z,k,d⟩ := finite_max m x h l []
  exact ⟨z,(member _).mp k,fun w e => d w ((member w).mpr e)⟩

/-- Prefer the actual tip on a chain, even in a cycle of equivalent
configurations. On other nonempty images choose a visible maximum. -/
noncomputable def pick (h : Comparable m x) (c : Front) :=
  (longest c).getD (if e : c.contains []=true then Classical.choose (has_best m x h e) else [])

theorem best (h : Comparable m x) (r : Reach (input m x) t) :
    Best m x (shape (decode t)) (pick m x h (shape (decode t))) := by
  have a := (shape_present ..).mpr (Boundary.root m x r)
  unfold pick
  cases e : longest (shape (decode t)) with
  | none =>
    rw [dite_eq_left a]
    exact Classical.choose_spec (has_best m x h a)
  | some z =>
    have j := (word_iff (t:=t)).mp e
    exact ⟨(shape_present ..).mpr (seen e),fun v g =>
      Directed.append m x ((j v).mp ((shape_present ..).mp g))⟩

noncomputable def chooseState (h : Comparable m x) (I : Image (Option Label)) :=
  source m x (pick m x h (shape I))

include zero in
theorem sufficient (h : Comparable m x) : Physical m x (chooseState m x h ∘ decode) := by
  constructor
  · intro t u r p
    have g := (shape_present ..).mp (best m x h r).1
    exact (best m x h (r.trans p)).2 _ ((shape_present ..).mpr (persistent m x r p _ g))
  · intro t w _ e
    unfold word at e
    rw [Function.comp_apply,chooseState,pick,e]
    rfl
  · intro t r
    have g := (shape_present ..).mp (best m x h r).1
    exact ⟨_,g,sound_all m zero x r g⟩

include zero in
theorem criterion : (∃ R : Term → Cfg q k, Physical m x R) ↔ Comparable m x := by
  constructor
  · rintro ⟨_,h⟩; exact necessary m zero x h
  · intro h; exact ⟨_,sufficient m zero x h⟩

include zero in
theorem image_criterion :
    (∃ R : Image (Option Label) → Cfg q k, Physical m x (R ∘ decode)) ↔ Comparable m x := by
  constructor
  · rintro ⟨_,h⟩; exact necessary m zero x h
  · intro h; exact ⟨_,sufficient m zero x h⟩

end Live.Branch.Raw.Uniform.Visible
