import ShieldBlind

/-! A one-state transducer writes the complement and moves right. The first
new symbol cannot be located at a common address by any common sequence of
contraction addresses, even one chosen adaptively from redex activity. -/
namespace Shield.Blind
open TwoScans TwoScans.Term TwoScans.Frames
open DirectMemory MultiwayFork DirectS
open DirectMemory.Compiled (marker markerNat)
open MultiwayObstruction (Reach)
local infixl:70 " ⋄ " => Term.app
variable {a b c d t u v w l r x y : Term} {p : List Bool}


inductive Grows : Term → Term → Prop where
  | leaf (z : Term) : Grows s z
  | node {l r x y : Term} : Grows l x → Grows r y → Grows (l ⋄ r) (x ⋄ y)

theorem Grows.same (t : Term) : Grows t t := by
  induction t with
  | s => exact .leaf _
  | app _ _ i j => exact .node i j

theorem Link.shape (h : Link a b t u) (ab : Grows a b) : Grows t u := by
  induction h with
  | atom => exact .leaf _
  | join _ _ i j => exact .node i j
  | tag => exact .node (.same _) (.node (.leaf _) ab)
  | shield _ _ _ _ i j => exact .node i (.node (.node (.leaf _) ab) j)

theorem Grows.located (h : Grows t u) (f : atPath t p = some x)
    (g : atPath u p = some y) : Grows x y := by
  induction p generalizing t u with
  | nil => rw [Decode.at_nil] at f g; cases f; cases g; exact h
  | cons bit p ih =>
    cases h with
    | leaf => cases bit <;> simp [atPath] at f
    | node a b => cases bit
                  · exact ih a f g
                  · exact ih b f g

def mark : Mark Unit := ⟨(),true⟩
def blankCell : Desc Unit Bool := .baseEmpty mark
def old (j : Bool) : Desc Unit Bool := .base mark j blankCell
def new (j : Bool) := Desc.grown false mark (!j) (old j) blankCell
def raw (j : Bool) : Tape Unit Bool := ⟨mark,[j],[]⟩
def oldHeap (j : Bool) := Heap.initial (raw j)
def newHeap (j : Bool) : Heap Unit Bool := ⟨.zero,new j⟩
def rules : Choices Unit Bool
  | false => fun _ j => some ⟨(),!j,true⟩
  | true => fun _ _ => none

theorem correct (j : Bool) :
    Heap.machineStep (rules false) false (oldHeap j) = some (newHeap j) ∧
    Heap.tapeStep (rules false) false (raw j) = some ⟨mark,[],[!j]⟩ ∧
    (newHeap j).Represents ⟨mark,[],[!j]⟩ := by
  cases j <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def tags : Tags Unit Bool :=
  let all := Alphabet.tags (⟨[()],by intro z; cases z; simp⟩ : Alphabet Unit) Alphabet.bools
  ⟨(old false).tag :: (old true).tag :: (new true).tag :: (new false).tag :: all.items,
    by intro k; simp [all.cover]⟩

def src (j : Bool) := input tags rules false (raw j)
def wanted (j : Bool) := marker tags (newHeap j).opposite.tag
def targetCtx (j : Bool) := (book tags rules false).ctx (newHeap j)
theorem pair_inputs : Link s (s ⋄ s) (src false) (src true) := by
  let e := book tags rules false
  have lab : Link s (s ⋄ s) (label (marker tags (old false).tag))
      (label (marker tags (old true).tag)) := .tag
  have desc : Link s (s ⋄ s) (e.enc (old false)) (e.enc (old true)) :=
    .join (.join .atom lab) (.same _)
  exact .join (.join (.same _) (.join .atom desc)) (.same _)

theorem activities (ps : List (List Bool)) (t : Term) (r : Trace (src false) ps t) :
    ∃ u, Trace (src true) ps u ∧ Active t = Active u := by
  obtain ⟨u,i,j⟩ := pair_inputs.replay nf_s r
  exact ⟨u,i,j.activity nf_s (by simp)⟩

theorem no_common_marker {ps : List (List Bool)}
    (r : Trace (src false) ps t) (q : Trace (src true) ps u)
    (p : List Bool) (x : atPath t p = some (wanted false))
    (y : atPath u p = some (wanted true)) : False := by
  obtain ⟨z,i,j⟩ := pair_inputs.replay nf_s r
  cases i.unique q
  have order := (j.shape (.leaf _)).located x y
  change Grows (markerNat 3) (markerNat 2) at order
  unfold markerNat at order
  cases order with | node _ b => cases b with | node _ d => cases d

theorem no_common_record {ps : List (List Bool)}
    (r : Trace (src false) ps t) (q : Trace (src true) ps u)
    (p : List Bool) (x : atPath t p = some (targetCtx false))
    (y : atPath u p = some (targetCtx true)) : False := by
  let rel := [true,true,true,false,true,true,true]
  have sub (j) : atPath (targetCtx j) rel = some (wanted j) := Decode.at_nil _
  exact no_common_marker r q _ (path_append x (sub false)) (path_append y (sub true))

end Shield.Blind
