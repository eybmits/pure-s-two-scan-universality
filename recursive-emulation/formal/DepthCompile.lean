import DepthPaths
import LiveFlow

/-! A compiler for arbitrary total two-stack tape machines. Each source row
has a normal payload. It can name the row, supply an output token, or do
both. The scheduler sees only the capacity and the depth of a fork. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app

def copies (turn : Bool) : Nat := if turn then 1 else 10
def mode (turn exhausted : Bool) : Nat := if turn then 24 else if exhausted then 2 else 6

/-- An index can quotient tags separately for the two uses of a cell. -/
structure Index (α : Type) where
  items : List α
  key : α → α
  covers : ∀ i, key i ∈ items

def Index.full {α} (a : Alphabet α) : Index α := ⟨a.items,id,a.cover⟩

structure Codebook (Q Γ : Type) where
  index : Bool → Index (Desc.Tag Q Γ)
  slots : Nat
  fits : ∀ b, (index b).items.length ≤ slots
  delta : Q → Γ → Instruction Q Γ
  blank : Γ
  label : Desc.Tag Q Γ → Desc.Tag Q Γ → Term
  normal : ∀ i j, nf (label i j) = true
  readSymbol : ∀ i, ((index false).key i).head = i.head
  readTail : ∀ i, ((index false).key i).endAfter = i.endAfter
  readMark : ∀ j, ((index true).key j).control = j.control
  readEmpty : ∀ j, ((index true).key j).head.isNone = j.head.isNone
  focusLabel : ∀ i j, label ((index false).key i) j = label i j
  oppositeLabel : ∀ i j, label i ((index true).key j) = label i j

namespace Codebook
open DirectMemory.Compiled (resultTag)
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
variable (e : Codebook Q Γ)
local notation "Key" => Desc.Tag Q Γ

def rank (op : Bool) (i : Key) := (e.index op).items.idxOf ((e.index op).key i)
theorem lt (op i) : e.rank op i < e.slots :=
  Nat.lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr ((e.index op).covers i)) (e.fits op)

def ports (i : Key) := pair (pulse e.slots false (e.rank false i)) (pulse e.slots true (e.rank true i))
def zero : Term := pair (pair s (e.ports (Desc.zero : Desc Q Γ).tag)) s
def front (i : Key) := pair (pad 19 (cell e.zero)) (e.ports i)

def written (i j : Key) := resultTag (Live.delta e.delta) e.blank (i,j)
def command (i j : Key) :=
  let w := e.written i j
  let turn := w.k == .turn
  entry (e.label i j) (assemble e.slots (copies turn) (mode turn i.endAfter) (e.front w))

theorem pPorts (i) : Plain (e.ports i) :=
  (pulse_plain _ _ _).pairing (pulse_plain _ _ _).normal

theorem pZero : Plain e.zero :=
  (plain_s.pairing (e.pPorts _).normal).pairing nf_s

theorem pFront (i) : Plain (e.front i) :=
  ((plainCell e.pZero.normal).padAll 19).pairing (e.pPorts i).normal

@[simp] theorem nCommand (i j) : nf (e.command i j) = true :=
  (nf_entry ..).trans (Bool.and_eq_true_iff.mpr
    ⟨e.normal i j,(plainAssemble (e.pFront _).normal _ _ _).normal⟩)

theorem focus_command (i j : Key) :
    e.command ((e.index false).key i) j = e.command i j := by
  simp only [command,written,resultTag,Desc.newTag,e.focusLabel,e.readSymbol,e.readTail]

theorem opposite_command (i j : Key) :
    e.command i ((e.index true).key j) = e.command i j := by
  simp only [command,written,resultTag,Desc.newTag,e.oppositeLabel,e.readMark,e.readEmpty]

end Codebook

/-- Only the payload of the final directory slot changes when we
compile two choices per instruction. Addressing and memory stay fixed. -/
structure Device (Q Γ : Type) extends Codebook Q Γ where
  row : Desc.Tag Q Γ → Desc.Tag Q Γ → Term
  rowNF : ∀ i j, nf (row i j)=true
  rowFocus : ∀ i j, row ((index false).key i) j=row i j
  rowOpposite : ∀ i j, row i ((index true).key j)=row i j

namespace Device
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
variable (e : Device Q Γ)
local notation "Key" => Desc.Tag Q Γ

def inner (j : Key) := rows (fun i => e.row i j) (e.index false).items
def outer := rows (fun j => booth (e.inner j)) (e.index true).items
def base (i : Key) (x : Term) := pair (e.front i) (pair (library e.outer) (pad 7 (cell x)))
def saved (j : Key) (x y : Term) := box e.outer (e.inner j) x y

def enc (e : Device Q Γ) : Desc Q Γ → Term
  | .zero => e.zero
  | u@(.baseEmpty _) => e.base u.tag e.zero
  | u@(.base _ _ t) => e.base u.tag (e.enc t)
  | u@(.grown b _ _ x y) =>
    record e.slots (copies b) (e.front u.tag) (e.saved y.tag (e.enc x) (e.enc y))

def call (h : Heap Q Γ) := cell (e.enc h.focus) ⋄ cell (e.enc h.opposite)
def seed (x : Tape Q Γ) :=
  let h := Heap.initial x
  pad 25 (cell (e.enc h.focus)) ⋄ cell (e.enc h.opposite)
def argument (h : Heap Q Γ) := e.saved h.opposite.tag (e.enc h.focus) (e.enc h.opposite)
omit [DecidableEq Q] [DecidableEq Γ] in
theorem opposite_inner (j : Key) :
    e.inner ((e.index true).key j) = e.inner j := by
  unfold inner
  rw [funext fun i => e.rowOpposite i j]

omit [DecidableEq Q] [DecidableEq Γ] in
theorem pInner (j) : Plain (e.inner j) := rows_plain (fun i => e.rowNF i j) _
omit [DecidableEq Q] [DecidableEq Γ] in
theorem pBooth (j) : Plain (booth (e.inner j)) := (plainCell (e.pInner j).normal).padAll _
omit [DecidableEq Q] [DecidableEq Γ] in
theorem pOuter : Plain e.outer :=
  rows_plain (fun j => (e.pBooth j).normal) _
omit [DecidableEq Q] [DecidableEq Γ] in
theorem pLibrary : Plain (library e.outer) := (plainCell e.pOuter.normal).padAll _

theorem pBase (i) {x} (px : Plain x) : Plain (e.base i x) :=
  (e.pFront i).pairing (e.pLibrary.pairing ((plainCell px.normal).padAll 7).normal).normal

omit [DecidableEq Q] [DecidableEq Γ] in
theorem pSaved (j) {x y} (px : Plain x) (py : Plain y) : Plain (e.saved j x y) :=
  plainBox e.pOuter (e.pInner _) px py

theorem plain (u) : Plain (e.enc u) := by
  induction u with
  | zero => exact e.pZero
  | baseEmpty => exact e.pBase _ e.pZero
  | base _ _ _ ih => exact e.pBase _ ih
  | grown b _ _ _ _ ih jh => exact plainRecord (e.pFront _) (e.pSaved _ ih jh) _ _

theorem pArgument (h) : Plain (e.argument h) := e.pSaved _ (e.plain _) (e.plain _)
theorem noEvents (h) : scan (e.call h) = [] :=
  (plainCell (e.plain _).normal).on (plainCell (e.plain _).normal).normal
theorem advancing (h) : nf (e.call h) = false := by simp [call,cell,B]

theorem start (x) : Via e.slots 0 (e.seed x) 25 (e.call (Heap.initial x)) 25 :=
  delay _ 0 25 (plainCell (e.plain _).normal).normal (plainCell (e.plain _).normal).normal

end Device

namespace Codebook
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
variable (e : Codebook Q Γ)

def device : Device Q Γ := ⟨e,e.command,e.nCommand,e.focus_command,e.opposite_command⟩
abbrev inner := e.device.inner
abbrev outer := e.device.outer
abbrev base := e.device.base
abbrev saved := e.device.saved
abbrev enc := e.device.enc
abbrev call := e.device.call
abbrev seed := e.device.seed
abbrev argument := e.device.argument

def emission (h : Heap Q Γ) : Event := (e.label h.focus.tag h.opposite.tag,e.argument h)

theorem plain (u) : Plain (e.enc u) := e.device.plain u
theorem pArgument (h) : Plain (e.argument h) := e.device.pArgument h
theorem noEvents (h) : scan (e.call h) = [] := e.device.noEvents h
theorem advancing (h) : nf (e.call h) = false := e.device.advancing h
theorem start (x) : Via e.slots 0 (e.seed x) 25 (e.call (Heap.initial x)) 25 := e.device.start x

end Codebook
end DepthS
