import LiveFair
import LiveRegular

/-!
Binary nondeterminism using the recursive Live memory. Both commands sit
in the *same* table entry. The command pair is itself stored in the old
environment, so the two branches can share the descriptor format. The
selector has two numerical dimensions and one requested action bit.
-/
namespace Live.Branch
open TwoScans TwoScans.Term TwoScans.Frames
open DirectMemory MultiwayFork DirectS Shield
open MultiwayObstruction (Reach)
open DirectMemory.Compiled (resultTag)
local infixl:70 " ⋄ " => Term.app

abbrev Rules (Q Γ : Type) := Bool → Q → Γ → Instruction Q Γ
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

variable (tags : Tags Q Γ) (δ : Rules Q Γ) (blank : Γ)

def fork (i j : Desc.Tag Q Γ) :=
  pair (leaf tags (δ false) blank i j) (leaf tags (δ true) blank i j)
def column (j : Desc.Tag Q Γ) := switch tags segU (fun i => fork tags δ blank i j)
theorem fork_nf (i j) : nf (fork tags δ blank i j)=true := by
  simp [fork,leaf_nf]
theorem fork_hot (i j) : Hot (fork tags δ blank i j) :=
  hot_pair (leaf_hot _ _ _ _ _) _
theorem column_nf (j) : nf (column tags δ blank j)=true :=
  switch_nf tags segU _ (fun i => fork_nf tags δ blank i j)
theorem column_hot (j) : Hot (column tags δ blank j) :=
  switch_hot tags segU _ (fun i => fork_hot tags δ blank i j)

def memory : Store Q Γ :=
  ⟨tags, switch tags segV (column tags δ blank),
   switch_nf tags segV _ (column_nf tags δ blank),
   switch_hot tags segV _ (column_hot tags δ blank),
   column tags δ blank, fork tags δ blank, column_nf tags δ blank, fork_nf tags δ blank,
   column_hot tags δ blank, fork_hot tags δ blank⟩

def prepare (n m : Nat) := R ⊙ₗ seek ⊙ₗ switchOut n m segV ⊙ₗ switchOut n m segU
def finish := installPath ⊙ₗ continueS
def choose (n m : Nat) (a : Bool) := prepare n m ⊙ₗ step a ⊙ₗ finish
def walk (n m : Nat) : List Bool → Sel
  | [] => some
  | a::w => choose n m a ⊙ₗ walk n m w

theorem simple (n m : Nat) (a : Bool) : Simple (choose n m a) :=
  Simple.seq (Simple.seq (Simple.step _) (Simple.seq simple_seek
    (Simple.seq (router_ok _ _ _) (router_ok _ _ _)))) (Simple.seq (Simple.step _)
    (Simple.seq (Simple.seq (Simple.step _) (Simple.seq (Simple.step _)
      (Simple.seq (Simple.step _) (Simple.step _)))) simple_continue))

theorem tracked (n m : Nat) (a : Bool) : Flow.Tracks (choose n m a) :=
  Flow.Tracks.seq (Flow.Tracks.seq (Flow.Tracks.next _) (Flow.Tracks.seq Flow.tracks_seek
    (Flow.Tracks.seq (Flow.Tracks.router _ _ _) (Flow.Tracks.router _ _ _))))
    (Flow.Tracks.seq (Flow.Tracks.next _)
    (Flow.Tracks.seq (Flow.Tracks.seq (Flow.Tracks.next _) (Flow.Tracks.seq (Flow.Tracks.next _)
      (Flow.Tracks.seq (Flow.Tracks.next _) (Flow.Tracks.next _)))) Flow.tracks_continue))

theorem walk_tracks (n m) (w) : Flow.Tracks (walk n m w) := by
  induction w with
  | nil => exact Flow.Tracks.id
  | cons a w ih => exact Flow.Tracks.seq (tracked n m a) ih

theorem walk_size (n m) (w) {t u : Term} (hit : walk n m w t = some u) :
    size u + w.length ≤ size t := by
  induction w generalizing t with
  | nil => cases hit; exact Nat.le_refl _
  | cons a w ih =>
    obtain ⟨_,i,j⟩ := Option.bind_eq_some_iff.mp hit
    have := (simple n m a).shrink i
    have := ih j
    rw [List.length_cons]; omega

def joint (h : Heap Q Γ) :=
  let e := memory tags δ blank
  fork tags δ blank h.focus.tag h.opposite.tag ⋄ e.box h.focus h.opposite
def arm (h : Heap Q Γ) (a : Bool) :=
  let e := memory tags δ blank
  leaf tags (δ a) blank h.focus.tag h.opposite.tag ⋄ e.box h.focus h.opposite
def call (h) := (memory tags δ blank).call h

theorem dispatch (h : Heap Q Γ) (lib : h.opposite.hasLibrary = true) :
    LateLink (call tags δ blank h) (prepare tags.items.length (width tags))
      (joint tags δ blank h) := by
  let e := memory tags δ blank
  let i := h.focus
  let j := h.opposite
  have v := switch_link (e.presentV i j) (e.na h) e.second e.ns e.hs
  have nk : nf (pack (e.second j.tag) (e.arg h))=true := by simp
  have u := switch_link (e.presentU i j) nk (fun a => e.leaf a j.tag)
    (fun a => e.nl a j.tag) (fun a => e.hl a j.tag)
  have first : Link (e.call h) R (e.next h) :=
    Live.project true (e.launch h) (hot_cap _)
  exact first.late.comp ((e.seek h lib).comp (v.comp u).late)

theorem split (h : Heap Q Γ) (a : Bool) :
    Link (joint tags δ blank h) (step a) (arm tags δ blank h a) := by
  let e := memory tags δ blank
  cases a <;> exact goPair _ (leaf_nf ..) (leaf_nf ..) (e.nb ..) (leaf_hot _ _ _ _ _)

theorem nextArm (a : Bool) {h h' : Heap Q Γ} (lib : h.opposite.hasLibrary=true)
    (mv : Heap.machineStep (delta (δ a)) blank h = some h') :
    LateLink (arm tags δ blank h a) finish (call tags δ blank h') := by
  let e := memory tags δ blank
  obtain ⟨m,hm⟩ : ∃ m, h.opposite.mark = some m := by
    cases hm : h.opposite.mark with
    | none => simp [Heap.machineStep,hm] at mv
    | some m => exact ⟨m,rfl⟩
  let i := δ a m.state (h.focus.top.getD blank)
  let turn := i.moveRight != m.rightward
  let st : Mark Q := ⟨i.nextState,i.moveRight⟩
  let new := Desc.grown turn st i.write h.focus h.opposite
  have eq : Heap.advance h turn st i.write = h' := by
    simpa [Heap.machineStep,hm,delta,i,turn,st] using mv
  subst h'
  have key : resultTag (delta (δ a)) blank (h.focus.tag,h.opposite.tag) = new.tag := by
    rw [show new.tag = Desc.newTag turn st i.write h.focus.tag h.opposite.tag from Desc.tag_grown ..]
    simp [resultTag,Desc.tag,hm,delta,turn,st,i]
  have first := install (head_nf tags (resultTag (delta (δ a)) blank
    (h.focus.tag,h.opposite.tag)) h.focus.tailEmpty) (head_hot _ _ _) (e.nb h.focus h.opposite)
  rw [key] at first
  have out := e.continuation h.focus h.opposite turn st i.write
    (x:=cellG (e.enc new)) (by simp) lib
  unfold arm leaf writeHead
  simp only [key]
  exact first.late.comp out

theorem one_step (a : Bool) {h h' : Heap Q Γ} (lib : h.opposite.hasLibrary=true)
    (mv : Heap.machineStep (delta (δ a)) blank h = some h') :
    LateLink (call tags δ blank h) (choose tags.items.length (width tags) a)
      (call tags δ blank h') :=
  (dispatch tags δ blank h lib).comp
    ((split tags δ blank h a).late.comp (nextArm tags δ blank a lib mv))

end Live.Branch
