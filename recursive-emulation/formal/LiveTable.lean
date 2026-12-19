import LiveDispatch
import LiveFlow
namespace Live
open TwoScans TwoScans.Term TwoScans.Frames
open DirectMemory MultiwayFork DirectS Shield
open MultiwayObstruction (Reach)
local infixl:70 " ⋄ " => Term.app
variable {a b c d t u v w l r x y : Term}
open DirectMemory.Compiled (marker)
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

open DirectMemory.Compiled (resultTag)
variable (tags : Tags Q Γ) (δ : Q → Γ → Instruction Q Γ) (blank : Γ)
def writeHead (i j : Desc.Tag Q Γ) :=
  head tags (resultTag (delta δ) blank (i,j)) i.endAfter
def leaf (i j : Desc.Tag Q Γ) := putHead (writeHead tags δ blank i j)
def second (j : Desc.Tag Q Γ) := switch tags segU (fun i => leaf tags δ blank i j)
def table := switch tags segV (second tags δ blank)
theorem leaf_nf (i j) : nf (leaf tags δ blank i j)=true := by
  simp [leaf,putHead,writeHead]
theorem leaf_hot (i j) : Hot (leaf tags δ blank i j) :=
  hot_feed (hot_feed hot_maker _) _
theorem second_nf (j) : nf (second tags δ blank j)=true :=
  switch_nf tags segU _ (fun i => leaf_nf tags δ blank i j)
theorem second_hot (j) : Hot (second tags δ blank j) :=
  switch_hot tags segU _ (fun i => leaf_hot tags δ blank i j)
def store : Store Q Γ :=
  ⟨tags, table tags δ blank,
    switch_nf tags segV _ (second_nf tags δ blank), switch_hot tags segV _ (second_hot tags δ blank),
    second tags δ blank,leaf tags δ blank,second_nf tags δ blank,leaf_nf tags δ blank,
    second_hot tags δ blank,leaf_hot tags δ blank⟩

def drive (n m : Nat) := switchOut n m segV ⊙ₗ switchOut n m segU ⊙ₗ installPath

theorem dispatch (h : Heap Q Γ) :
    let e := store tags δ blank
    let k := resultTag (delta δ) blank (h.focus.tag,h.opposite.tag)
    let d := pair (head tags k h.focus.tailEmpty) (e.box h.focus h.opposite)
    Link (e.tab ⋄ e.arg h) (drive tags.items.length (width tags)) (d ⋄ cellG d) := by
  let e := store tags δ blank
  let i := h.focus
  let j := h.opposite
  have v := switch_link (e.presentV i j) (e.na h) e.second e.ns e.hs
  have nk : nf (pack (e.second j.tag) (e.arg h))=true := by simp
  have u := switch_link (e.presentU i j) nk (fun a => e.leaf a j.tag)
    (fun a => e.nl a j.tag) (fun a => e.hl a j.tag)
  have last := install (head_nf tags (resultTag (delta δ) blank (i.tag,j.tag)) i.tailEmpty)
    (head_hot _ _ _) (e.nb i j)
  exact v.comp (u.comp last)
end Live
