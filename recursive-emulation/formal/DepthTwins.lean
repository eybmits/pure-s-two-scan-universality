import DepthObservation
import DepthTape

/-! The two tables share their row coordinates. The choice at
a matching slot is made by ordinary innermost S contractions.
The extra delays put the real fork at phase one. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
namespace Branch
variable {X : Type} {N p q n : Nat} {t u v l r a b : Term}
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
local notation "Key" => Desc.Tag Q Γ
open DirectMemory.Compiled (resultTag)

structure Twins (Q Γ : Type) where
  book : Bool → Codebook Q Γ
  coords : ∀ b, (book b).index = (book false).index
  capacity : ∀ b, (book b).slots = (book false).slots

structure Config (Q Γ : Type) where
  heap : Heap Q Γ
  tape : Tape Q Γ
  rep : heap.Represents tape

def initial (x : Tape Q Γ) : Config Q Γ :=
  ⟨Heap.initial x,x,Heap.represents_initial x⟩

namespace Twins
variable (e : Twins Q Γ)

abbrev N₀ := (e.book false).slots

def row (i j : Key) := pad (e.N₀+127)
  (pair ((e.book false).command i j) ((e.book true).command i j))

def board : Device Q Γ where
  toCodebook := e.book false
  row := e.row
  rowNF := fun i j => by simp [row]
  rowFocus := by
    intro i j
    have eq (b : Bool) : (e.book b).command (((e.book false).index false).key i) j =
        (e.book b).command i j := by
      rw [←e.coords b]; exact (e.book b).focus_command i j
    simp only [row,eq]
  rowOpposite := by
    intro i j
    have eq (b : Bool) : (e.book b).command i (((e.book false).index true).key j) =
        (e.book b).command i j := by
      rw [←e.coords b]; exact (e.book b).opposite_command i j
    simp only [row,eq]

def instruction (c : Config Q Γ) (d : Bool) :=
  (e.book d).delta c.tape.control.state (c.tape.focus.head?.getD (e.book d).blank)

def turns (c : Config Q Γ) (d : Bool) :=
  (e.instruction c d).moveRight != c.tape.control.rightward

def next (c : Config Q Γ) (d : Bool) : Config Q Γ :=
  let v := e.instruction c d
  ⟨Heap.advance c.heap (e.turns c d) ⟨v.nextState,v.moveRight⟩ v.write,
   Heap.tapeAdvance c.tape v, Heap.represents_advance _ _ v c.rep⟩

def tag (c : Config Q Γ) (d : Bool) :=
  (e.book d).written c.heap.focus.tag c.heap.opposite.tag

omit [DecidableEq Q] [DecidableEq Γ] in
theorem written (c : Config Q Γ) (d : Bool) :
    e.tag c d = (e.next c d).heap.opposite.tag := by
  obtain ⟨mark,_,focus,_⟩ := c.rep
  simp only [tag,Codebook.written,resultTag,next,Heap.advance,Desc.tag_grown]
  simp [Desc.tag,mark,Live.delta,turns,instruction,←focus,Desc.top_contents]

def body (c : Config Q Γ) (d : Bool) :=
  let w := e.tag c d
  let turn := w.k == .turn
  assemble e.N₀ (copies turn) (mode turn c.heap.focus.tailEmpty) (e.board.front w)

def protocol : Protocol e.N₀ (Config Q Γ) where
  next := e.next
  label := fun c d => (e.book d).label c.heap.focus.tag c.heap.opposite.tag
  body := e.body
  arg := fun c => e.board.argument c.heap
  labNF := fun _ d => (e.book d).normal _ _
  bodyNF := fun _ _ => (plainAssemble (e.board.pFront _).normal _ _ _).normal
  argNF := fun _ => (e.board.pArgument _).normal

theorem same_front (d : Bool) (w : Key) :
    (e.book d).front w = e.board.front w := by
  change _ = (e.book false).front w
  simp only [Codebook.front,Codebook.zero,Codebook.ports,Codebook.rank,e.coords d,e.capacity d]

theorem same_command (c : Config Q Γ) (d : Bool) :
    (e.book d).command c.heap.focus.tag c.heap.opposite.tag = e.protocol.cmd c d := by
  simp only [Codebook.command,e.same_front d,e.capacity d]
  rfl

theorem fork_call (c : Config Q Γ) :
    ∃ n, Via e.N₀ 25 (e.board.call c.heap) 1 (e.protocol.fork c) n := by
  let f := e.protocol.cmd c false
  let g := e.protocol.cmd c true
  let x := e.protocol.arg c
  have n (d) : nf (e.protocol.cmd c d)=true := by
    rw [← e.same_command]; simp
  have nx := e.protocol.argNF c
  have nf0 : nf (pair f g)=true := by simp [f,g,n]
  have clear : raw (pair f g)=none := by
    change raw (pair (entry _ _) _) = _
    rw [entry,raw_pair_pair]
    rfl
  have atFork : Via e.N₀ 1 (pair f g ⋄ x) 1 (e.protocol.fork c) 1 :=
    .silent (forceRoot e.N₀ 1 nf0 nx) (scan_call nf0 nx clear) .done
  have wait0 := delay e.N₀ 2 (e.N₀+127) nf0 nx
  have wait1 := wait0.rebase (b:=1) (by unfold period; omega)
  have path := e.board.dispatch c.heap c.rep.2.1
  change Via e.N₀ _ _ 2 (e.row _ _ ⋄ _) _ at path
  rw [row,e.same_command c false,e.same_command c true] at path
  exact ⟨_,path.comp (wait1.comp atFork)⟩

end Twins
end Branch
end DepthS
