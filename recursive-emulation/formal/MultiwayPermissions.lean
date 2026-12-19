import MultiwayObstruction
import Mathlib.Data.Finset.Image

/-! Source-independent protected trie of Filin (project coordinator),
Pure S Is Computationally Universal Under a Fixed Root-Restarted Finite
Controller, 14 September 2026, revision 85a86798, Appendix C.4 and C.7.
We verify the opening identities and exact finite range independently for
the ordinary pure-S relation of the present project. -/
namespace MultiwayPermissions
open TwoScans TwoScans.Term MultiwayObstruction Relation
local infixl:70 " ⋄ " => Term.app
abbrev Word := List Bool

def B := s ⋄ s

def C : Nat → Term
  | 0 => s ⋄ B ⋄ B
  | n+1 => B ⋄ C n

def D (m n : Nat) := C m ⋄ C n ⋄ s
def frame (l r junk : Term) := s ⋄ l ⋄ (s ⋄ r ⋄ junk)
def generator := D 2 2

def rootAnd (L R : Finset Word) : Finset Word :=
  insert [] (L.image (false :: ·) ∪ R.image (true :: ·))

def opened : Term → Finset Word
  | .app (.app .s l) (.app (.app .s r) _) => rootAnd (opened l) (opened r)
  | _ => ∅

@[simp] theorem opened_frame (l r j) : opened (frame l r j) = rootAnd (opened l) (opened r) := rfl

@[simp] theorem empty_node {L R : Finset Word} : [] ∈ rootAnd L R := by simp [rootAnd]

@[simp] theorem left_node {L R : Finset Word} {w : Word} : false::w ∈ rootAnd L R ↔ w ∈ L := by
  simp [rootAnd]

@[simp] theorem right_node {L R : Finset Word} {w : Word} : true::w ∈ rootAnd L R ↔ w ∈ R := by
  simp [rootAnd]

theorem rootAnd_mono {l r l' r' : Finset Word} (hl : l ⊆ l') (hr : r ⊆ r') :
    rootAnd l r ⊆ rootAnd l' r' := by
  intro w hw
  cases w with
  | nil => exact empty_node
  | cons b w => cases b <;> simp only [left_node,right_node] at * <;> first | exact hl hw | exact hr hw

private theorem frame_step {l r j z} (h : Step (frame l r j) z) :
    (∃ l', z = frame l' r j ∧ Step l l') ∨
    (∃ r', z = frame l r' j ∧ Step r r') ∨ (∃ j', z = frame l r j' ∧ Step j j') := by
  cases h with
  | left _ hl =>
    cases hl with
    | left _ hs => cases hs
    | right _ h => exact .inl ⟨_,rfl,h⟩
  | right _ hr =>
    cases hr with
    | left _ h =>
      cases h with
      | left _ hs => cases hs
      | right _ h => exact .inr (.inl ⟨_,rfl,h⟩)
    | right _ h => exact .inr (.inr ⟨_,rfl,h⟩)

theorem step_mono {t u} (st : Step t u) : opened t ⊆ opened u := by
  induction t using opened.induct generalizing u with
  | case1 l r j il ir =>
    rcases frame_step st with ⟨v,rfl,h⟩ | ⟨v,rfl,h⟩ | ⟨v,rfl,h⟩
    · exact rootAnd_mono (il h) (Finset.Subset.refl _)
    · exact rootAnd_mono (Finset.Subset.refl _) (ir h)
    · exact Finset.Subset.refl _
  | case2 t ht => simp [opened]

theorem monotone {t u} (h : Reach t u) : opened t ⊆ opened u := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | tail _ step ih => exact ih.trans (step_mono step)

theorem «prefix» (t : Term) (a b : Word) (h : a++b ∈ opened t) : a ∈ opened t := by
  induction t using opened.induct generalizing a with
  | case1 l r j il ir =>
    change a++b ∈ rootAnd (opened l) (opened r) at h
    change a ∈ rootAnd (opened l) (opened r)
    cases a with
    | nil => exact empty_node
    | cons bit w =>
      cases bit with
      | false => exact left_node.mpr (il w (left_node.mp h))
      | true => exact right_node.mpr (ir w (right_node.mp h))
  | case2 t ht => simp [opened] at h

theorem open_succ (m n : Nat) :
    let g := D m (n+2)
    Reach (D (m+1) (n+2)) (frame g g ((C n ⋄ s) ⋄ g)) := by
  let g := D m (n+2)
  let q := C m ⋄ C (n+2)
  have e1 : Step (D (m+1) (n+2)) ((s ⋄ C (n+2) ⋄ q) ⋄ s) :=
    .left _ (.root ..)
  have e2 : Step ((s ⋄ C (n+2) ⋄ q) ⋄ s) ((C (n+2) ⋄ s) ⋄ g) := .root ..
  have e3 : Step ((C (n+2) ⋄ s) ⋄ g) ((B ⋄ (C (n+1) ⋄ s)) ⋄ g) := .left _ (.root ..)
  have e4 : Step ((B ⋄ (C (n+1) ⋄ s)) ⋄ g) (s ⋄ g ⋄ ((C (n+1) ⋄ s) ⋄ g)) := .root ..
  have e5 : Step (s ⋄ g ⋄ ((C (n+1) ⋄ s) ⋄ g)) (s ⋄ g ⋄ ((B ⋄ (C n ⋄ s)) ⋄ g)) :=
    .right _ (.left _ (.root ..))
  have e6 : Step (s ⋄ g ⋄ ((B ⋄ (C n ⋄ s)) ⋄ g)) (frame g g ((C n ⋄ s) ⋄ g)) :=
    .right _ (.root ..)
  exact (((((ReflTransGen.single e1).tail e2).tail e3).tail e4).tail e5).tail e6

theorem open_zero (n : Nat) :
    let g := D (n+2) (n+3)
    Reach (D 0 (n+2)) (frame g g ((C (n+1) ⋄ s) ⋄ g)) := by
  have reset : Step (D 0 (n+2)) (D (n+3) (n+3)) := .left _ (.root ..)
  exact (ReflTransGen.single reset).trans (open_succ (n+2) (n+1))

theorem unopened (m n : Nat) : opened (D m n) = ∅ := by
  cases m <;> rfl

theorem opening (m n : Nat) :
    ∃ m' n' junk, Reach (D m (n+2)) (frame (D m' (n'+2)) (D m' (n'+2)) junk) := by
  cases m with
  | zero => exact ⟨n+2,n+1,_,open_zero n⟩
  | succ m => exact ⟨m,n,_,open_succ m n⟩

theorem frame_both {l l' r r' j : Term} (hl : Reach l l') (hr : Reach r r') :
    Reach (frame l r j) (frame l' r' j) :=
  (hl.lift (fun x => frame x r j) (fun _ _ h => Step.left _ (.right _ h))).trans
    (hr.lift (fun x => frame l' x j) (fun _ _ h => Step.right _ (.left _ (.right _ h))))

def children (b : Bool) (I : Finset Word) : Finset Word :=
  (I.filter (fun w => w.head? = some b)).image List.tail

@[simp] theorem mem_children (b : Bool) (I : Finset Word) (w : Word) :
    w ∈ children b I ↔ b::w ∈ I := by
  constructor
  · intro h
    obtain ⟨v,inSet,eq⟩ := Finset.mem_image.mp h
    obtain ⟨mem,head⟩ := Finset.mem_filter.mp inSet
    cases v with
    | nil => contradiction
    | cons c v =>
      simp only [List.head?_cons,Option.some.injEq] at head
      subst c
      simpa [←eq] using mem
  · intro mem
    exact Finset.mem_image.mpr ⟨b::w,Finset.mem_filter.mpr ⟨mem,rfl⟩,rfl⟩

theorem depth_bound (I : Finset Word) : ∃ d : Nat, ∀ w ∈ I, w.length < d := by
  induction I using Finset.induction with
  | empty => exact ⟨0,by simp⟩
  | insert x I _ ih =>
    obtain ⟨d,bound⟩ := ih
    refine ⟨max (x.length+1) d,?_⟩
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · omega
    · have := bound w hw; omega

private theorem realize (d : Nat) (I : Finset Word)
    (closed : ∀ a b, a++b ∈ I → a ∈ I) (bound : ∀ w ∈ I, w.length < d) (m n : Nat) :
    ∃ t, Reach (D m (n+2)) t ∧ opened t = I := by
  by_cases em : I = ∅
  · exact ⟨_,.refl,em ▸ unopened m (n+2)⟩
  obtain ⟨w,hw⟩ := Finset.nonempty_iff_ne_empty.mpr em
  have root : [] ∈ I := closed [] w hw
  cases d with
  | zero => exact False.elim (Nat.not_lt_zero _ (bound w hw))
  | succ d =>
    obtain ⟨m',n',j,openedRoot⟩ := opening m n
    have subtree (b : Bool) : ∃ z, Reach (D m' (n'+2)) z ∧ opened z = children b I := by
      apply realize d (children b I) _ _ m' n'
      · intro a u h
        exact (mem_children b I a).mpr
          (closed (b::a) u ((mem_children b I (a++u)).mp h))
      · intro a h
        have hsize := bound (b::a) ((mem_children b I a).mp h)
        simpa using hsize
    obtain ⟨l,ll,eqL⟩ := subtree false
    obtain ⟨r,rr,eqR⟩ := subtree true
    refine ⟨frame l r j,openedRoot.trans (frame_both ll rr),?_⟩
    rw [opened_frame,eqL,eqR]
    ext a
    cases a with
    | nil => simp [root]
    | cons b v => cases b <;> simp
termination_by d

/-- Every finite prefix-closed set, including the empty one, is the exact
set of open words of some ordinary reduct of the same fixed generator. -/
theorem exact_range (I : Finset Word) (closed : ∀ a b, a++b ∈ I → a ∈ I) :
    ∃ t, Reach generator t ∧ opened t = I := by
  obtain ⟨d,bound⟩ := depth_bound I
  exact realize d I closed bound 2 0

end MultiwayPermissions
#print axioms MultiwayPermissions.exact_range
#print axioms MultiwayPermissions.monotone
#print axioms MultiwayPermissions.prefix
