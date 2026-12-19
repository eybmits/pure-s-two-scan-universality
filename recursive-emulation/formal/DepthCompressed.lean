import DepthSpace
import DepthComplete

/-! A reader can skip a stored normal form in one visit. Normality is a
bottom-up finite state attribute. The length bound counts visits in the
unfolded syntax after this pruning, so it needs no memoization of outputs. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
open Live.Stream (Token)
open Shield.Universal (code)

def prune : Term → List Token
  | s => []
  | app l r => if nf (l ⋄ r) then [] else (pick l).toList ++ prune l ++ prune r

def visits : Term → Nat
  | s => 1
  | app l r => if nf (l ⋄ r) then 1 else visits l + visits r + 1

theorem prune_eq (t : Term) : prune t = slide (code t) := by
  rw [slide_code]
  induction t with
  | s => rfl
  | app l r ih jh =>
    rw [prune]
    split
    · next n => rw [text_eq,(clean (scan_nf n)).1]; rfl
    · rw [ih,jh]; rfl

theorem Packed.visits_le {L i t} (p : Packed L t i) : visits t ≤ 2*i+1 := by
  induction p with
  | @share t h _ =>
    cases t with
    | s => exact le_rfl
    | app => rw [visits,ite_eq_left h]
  | fork _ _ ih jh =>
    rw [visits]
    split <;> omega

namespace Codebook
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
variable (e : Codebook Q Γ)
variable (v : Tape Q Γ)

/-- Uniform bound, independent even of the size of the stored program.
The precomputed normality bit of a node is inspected in one visit. -/
theorem reader_visits (j : Nat) : visits (e.snapshot v j) ≤ 4*j+3 := by
  let h := Heap.initial v
  let l := pad 25 (cell (e.enc h.focus))
  let r := cell (e.enc h.opposite)
  have st : Packed (nodes l ∪ nodes r) (e.snapshot v 0) 1 :=
    .fork (.share (show nf l=true by
      unfold l; rw [nf_pad]; exact (plainCell (e.plain _).normal).normal) Finset.subset_union_left)
      (.share (plainCell (e.plain h.opposite).normal).normal Finset.subset_union_right)
  have step (i) := innermost (e.all_steps v i).1
  obtain ⟨K,k,p,b⟩ := packed_cost (v:=e.snapshot v) step st j
  have n := p.visits_le
  have old : (nodes l ∪ nodes r).card ≤ K.card := by
    -- The initial library need never be discarded.
    exact Finset.card_le_card b.1
  omega

end Codebook
end DepthS
