import BranchMemory

/-!
A fixed representative of each finite nonempty prefix-closed binary tree.
Inclusion of visible histories is realized by literal S reachability between
the representatives. The contexts are chosen only as proof witnesses. Neither
the seed nor the reader depends on these choices.
-/
namespace Live.Branch
open TwoScans TwoScans.Term
open DirectMemory MultiwayFork DirectS Shield
open MultiwayObstruction (Reach)
open MultiwayCuts (pair_reach)
local infixl:70 " ⋄ " => Term.app

inductive Cut where
  | empty
  | node (left right : Cut)

namespace Cut
def seen : Cut → List Bool → Prop
  | .empty, _ => False
  | .node _ _, [] => True
  | .node l _, false::w => l.seen w
  | .node _ r, true::w => r.seen w

def Includes (c d : Cut) := ∀ w, c.seen w → d.seen w

theorem root {c : Cut} {w} (k : c.seen w) : c.seen [] := by
  cases c
  · contradiction
  · trivial

theorem sub {l r l' r' : Cut} (i : Includes (.node l r) (.node l' r')) :
    Includes l l' ∧ Includes r r' :=
  ⟨fun w => i (false::w),fun w => i (true::w)⟩
end Cut

private noncomputable def plug (a : Term) (p : Sel) (b : Term) : Term → Term := by
  classical
  exact if h : Socket a p b then Classical.choose h else id

private theorem plugged {a b : Term} {p : Sel} (h : Socket a p b) :
    let K := plug a p b
    Lifts K ∧ Reach a (K b) ∧ ∀ {v}, Reach b v → p (K v) = some v := by
  unfold plug
  rw [dite_eq_left h]
  exact Classical.choose_spec h

variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
variable (tags : Tags Q Γ) (δ : Rules Q Γ) (blank : Γ)

private def next (h : Heap Q Γ) (a : Bool) :=
  (Heap.machineStep (delta (δ a)) blank h).getD h

variable {h : Heap Q Γ} {z : Tape Q Γ}

omit [DecidableEq Q] [DecidableEq Γ] in
private theorem next_spec (rep : h.Represents z) (a : Bool) :
    Heap.machineStep (delta (δ a)) blank h = some (next δ blank h a) ∧
    (next δ blank h a).Represents (tick (δ a) blank z) := by
  obtain ⟨k,s,r⟩ := advance δ blank a rep
  simp [next,s,r]

private noncomputable def put (h : Heap Q Γ) (l r : Term) :=
  plug (call tags δ blank h) (prepare tags.items.length (width tags))
    (joint tags δ blank h) (l ⋄ r)

private noncomputable def load (h : Heap Q Γ) (a : Bool) (x : Term) :=
  plug (arm tags δ blank h a) finish (call tags δ blank (next δ blank h a)) x

private noncomputable def enable (h : Heap Q Γ) (a : Bool) (c : Cut) (x : Term) :=
  match c with
  | .empty => arm tags δ blank h a
  | .node _ _ => load tags δ blank h a x

private noncomputable def build (h : Heap Q Γ) : Cut → Term
  | .empty => call tags δ blank h
  | .node l r =>
    put tags δ blank h
      (enable tags δ blank h false l (build (next δ blank h false) l))
      (enable tags δ blank h true r (build (next δ blank h true) r))

private noncomputable def side (h : Heap Q Γ) (a : Bool) (c : Cut) :=
  enable tags δ blank h a c (build tags δ blank (next δ blank h a) c)

private theorem start (h : Heap Q Γ) :
    Reach (joint tags δ blank h) (arm tags δ blank h false ⋄ arm tags δ blank h true) :=
  (force_pair (leaf_nf ..) (leaf_nf ..) ((memory tags δ blank).nb ..)).reach

private theorem arms (rep : h.Represents z) (a : Bool) :
    Lifts (load tags δ blank h a) ∧
    Reach (arm tags δ blank h a) (load tags δ blank h a (call tags δ blank (next δ blank h a))) ∧
    ∀ {v}, Reach (call tags δ blank (next δ blank h a)) v →
      finish (load tags δ blank h a v) = some v :=
  plugged (arm_socket tags δ blank a rep.2.1 (next_spec δ blank rep a).1)

private theorem enable_reach (rep : h.Represents z) (a : Bool) (c : Cut)
    (r : Reach (call tags δ blank (next δ blank h a))
      (build tags δ blank (next δ blank h a) c)) :
    Reach (arm tags δ blank h a) (side tags δ blank h a c) := by
  obtain ⟨m,s,_⟩ := arms tags δ blank rep a
  cases c
  · exact .refl
  · exact s.trans (m r)

private theorem make (rep : h.Represents z) (c : Cut) :
    Reach (call tags δ blank h) (build tags δ blank h c) := by
  induction c generalizing h z with
  | empty => exact .refl
  | node l r il ir =>
    obtain ⟨m,s,_⟩ := plugged (dispatch_socket tags δ blank h rep.2.1)
    have left := enable_reach tags δ blank rep false l (il (next_spec δ blank rep false).2)
    have right := enable_reach tags δ blank rep true r (ir (next_spec δ blank rep true).2)
    exact s.trans (m ((start tags δ blank h).trans (pair_reach left right)))

private theorem expose (rep : h.Represents z) (a : Bool) (c : Cut) :
    Reach (arm tags δ blank h a) (side tags δ blank h a c) :=
  enable_reach tags δ blank rep a c (make tags δ blank (next_spec δ blank rep a).2 c)

private theorem enable_mono (rep : h.Represents z) (a : Bool)
    {c d : Cut} (inc : c.Includes d)
    (r : Reach (build tags δ blank (next δ blank h a) c)
      (build tags δ blank (next δ blank h a) d)) :
    Reach (side tags δ blank h a c) (side tags δ blank h a d) := by
  cases c with
  | empty => exact expose tags δ blank rep a d
  | node =>
    cases d with
    | empty => exact (inc [] trivial).elim
    | node => exact (arms tags δ blank rep a).1 r

private theorem monotone (rep : h.Represents z) {c d : Cut} (inc : c.Includes d) :
    Reach (build tags δ blank h c) (build tags δ blank h d) := by
  induction c generalizing h z d with
  | empty => exact make tags δ blank rep d
  | node l r il ir =>
    cases d with
    | empty => exact (inc [] trivial).elim
    | node l' r' =>
      obtain ⟨i,j⟩ := Cut.sub inc
      have left := enable_mono tags δ blank rep false i (il (next_spec δ blank rep false).2 i)
      have right := enable_mono tags δ blank rep true j (ir (next_spec δ blank rep true).2 j)
      exact (plugged (dispatch_socket tags δ blank h rep.2.1)).1 (pair_reach left right)

private theorem read_side (rep : h.Represents z) (l r : Cut) (a : Bool) :
    let n := tags.items.length
    let m := width tags
    (prepare n m ⊙ₗ step a) (build tags δ blank h (.node l r)) =
      some (side tags δ blank h a (if a then r else l)) := by
  have left := expose tags δ blank rep false l
  have right := expose tags δ blank rep true r
  have hot : Dark (side tags δ blank h false l) :=
    Dark.future (leaf_hot _ _ _ _ _ _) left
  have get := (plugged (dispatch_socket tags δ blank h rep.2.1)).2.2
    ((start tags δ blank h).trans (pair_reach left right))
  refine Option.bind_eq_some_iff.mpr ⟨_,get,?_⟩
  rw [step,ite_eq_left hot]
  cases a <;> rfl

private theorem read_node (rep : h.Represents z) (l r : Cut) (a : Bool) (w : List Bool) :
    inspect tags (a :: w) (build tags δ blank h (.node l r)) =
      (finish (side tags δ blank h a (if a then r else l))).bind (inspect tags w) := by
  have pick := read_side tags δ blank rep l r a
  dsimp only at pick
  unfold inspect
  rw [walk,choose,← seq_assoc,seqS,seqS,pick,Option.bind_some,Option.bind_assoc]

private theorem fresh (h : Heap Q Γ) (a : Bool) :
    finish (arm tags δ blank h a) = none := by
  have cold : ¬Dark (leaf tags (δ a) blank h.focus.tag h.opposite.tag) :=
    cool (leaf_nf ..)
  simp [finish,installPath,seqS,arm,L,step,cold]

private theorem read_enabled (rep : h.Represents z) (a : Bool) (l r : Cut) :
    finish (side tags δ blank h a (.node l r)) =
      some (build tags δ blank (next δ blank h a) (.node l r)) :=
  (arms tags δ blank rep a).2.2
    (make tags δ blank (next_spec δ blank rep a).2 (.node l r))

private theorem membership (rep : h.Represents z) {c : Cut} (root : c.seen []) (w : List Bool) :
    (inspect tags w (build tags δ blank h c)).isSome = true ↔ c.seen w := by
  induction w generalizing h z c with
  | nil =>
    have get : inspect tags [] (build tags δ blank h c) = some z :=
      readCall_reach (memory tags δ blank) rep (make tags δ blank rep c)
    exact iff_of_true (by rw [get]; rfl) root
  | cons a w ih =>
    cases c with
    | empty => contradiction
    | node l r =>
      have e : (Cut.node l r).seen (a::w) = (if a then r else l).seen w := by
        cases a <;> rfl
      rw [read_node tags δ blank rep,e]
      generalize (if a then r else l) = d
      cases d with
      | empty =>
        change ((finish (arm tags δ blank h a)).bind _).isSome = true ↔ False
        rw [fresh]; simp
      | node l' r' =>
        rw [read_enabled tags δ blank rep,Option.bind_some]
        exact ih (next_spec δ blank rep a).2 trivial

/-- Visibility is a query on the protected-fork structure alone. The alphabet
and the state names are absent from this definition. -/
def visible (n m : Nat) (t : Term) (w : List Bool) :=
  (walk n m w t).isSome = true

theorem visibility_prune (n m : Nat) {t u : Term} (same : prune t = prune u) (w : List Bool) :
    visible n m t w ↔ visible n m u w := by
  have eq := Flow.Tracks.respects (walk_tracks n m w) same
  unfold visible
  cases h : walk n m w t <;> cases j : walk n m w u <;> simp [h,j] at eq ⊢

theorem read_visible (x : Tape Q Γ) {t : Term} (rt : Reach (seed tags δ blank x) t)
    (w : List Bool) :
    visible tags.items.length (width tags) t w ↔
      inspect tags w t = some (follow δ blank x w) := by
  constructor
  · intro hit
    obtain ⟨_,i⟩ := Option.isSome_iff_exists.mp hit
    obtain ⟨k,rk,l⟩ := chain tags δ blank (Heap.represents_initial x) w
    exact Option.bind_eq_some_iff.mpr ⟨_,i,readCall_reach (memory tags δ blank) rk (l.sound rt i)⟩
  · intro hit
    obtain ⟨u,i,_⟩ := Option.bind_eq_some_iff.mp hit
    exact Option.isSome_iff_exists.mpr ⟨u,i⟩

theorem visible_mono (x : Tape Q Γ) {t u : Term} (rt : Reach (seed tags δ blank x) t)
    (ru : Reach t u) (w : List Bool)
    (k : visible tags.items.length (width tags) t w) : visible tags.items.length (width tags) u w :=
  (read_visible tags δ blank x (rt.trans ru) w).mpr (persist tags δ blank x rt ru
    ((read_visible tags δ blank x rt w).mp k))

variable (x : Tape Q Γ)

/-- A representative of a finite cut. Its choice is used only in the proof
of reachability. All representatives descend from the very same seed. -/
noncomputable def realize (c : Cut) :=
  build tags δ blank (Heap.initial x) c

theorem realize_reach (c : Cut) :
    Reach (seed tags δ blank x) (realize tags δ blank x c) :=
  make tags δ blank (Heap.represents_initial x) c

theorem realize_visible {c : Cut} (root : c.seen []) (w : List Bool) :
    visible tags.items.length (width tags) (realize tags δ blank x c) w ↔ c.seen w := by
  have ok := read_visible tags δ blank x (realize_reach tags δ blank x c) w
  have eq := membership tags δ blank (Heap.represents_initial x) root w
  constructor
  · intro hit
    apply eq.mp
    exact Option.isSome_iff_exists.mpr ⟨_,ok.mp hit⟩
  · intro mem
    obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp (eq.mpr mem)
    obtain ⟨u,i,_⟩ := Option.bind_eq_some_iff.mp hit
    exact Option.isSome_iff_exists.mpr ⟨u,i⟩

/-- Order embedding of finite rooted binary history trees into S reachability.
The forward implication uses persistence, while the backward implication
uses the two independently reducible command arms. -/
theorem order {c d : Cut} (hc : c.seen []) (hd : d.seen []) :
    Reach (realize tags δ blank x c) (realize tags δ blank x d) ↔ c.Includes d := by
  constructor
  · intro r w mem
    exact (realize_visible tags δ blank x hd w).mp
      (visible_mono tags δ blank x (realize_reach tags δ blank x c) r w
        ((realize_visible tags δ blank x hc w).mpr mem))
  · exact monotone tags δ blank (Heap.represents_initial x)

/-- If two cuts differ by one word, no intermediate reduct between
their representatives can show any other new word. -/
theorem single {c d : Cut} (hc : c.seen []) (hd : d.seen []) {w : List Bool}
    (add : ∀ v, d.seen v ↔ c.seen v ∨ v = w) :
    let t := realize tags δ blank x c
    let u := realize tags δ blank x d
    Reach t u ∧ ∀ z, Reach t z → Reach z u →
      visible tags.items.length (width tags) z = c.seen ∨
      visible tags.items.length (width tags) z = d.seen := by
  have inc : c.Includes d := fun v h => (add v).mpr (.inl h)
  refine ⟨(order tags δ blank x hc hd).mpr inc,?_⟩
  intro z a b
  have low (v : List Bool) (k : c.seen v) :=
    visible_mono tags δ blank x (realize_reach tags δ blank x c) a v
      ((realize_visible tags δ blank x hc v).mpr k)
  have high (v : List Bool) (k : visible tags.items.length (width tags) z v) :=
    (realize_visible tags δ blank x hd v).mp
      (visible_mono tags δ blank x ((realize_reach tags δ blank x c).trans a) b v k)
  by_cases present : visible tags.items.length (width tags) z w
  · right
    funext v
    apply propext
    refine ⟨high v,fun h => ?_⟩
    rcases (add v).mp h with old | rfl
    · exact low v old
    · exact present
  · left
    funext v
    apply propext
    refine ⟨fun h => ?_,low v⟩
    rcases (add v).mp (high v h) with old | rfl
    · exact old
    · exact (present h).elim

end Live.Branch
