import DepthLocated

/-! Write the selected action's finite data into its badge. The decoder
reads the new control and cell as literal fields. It has no access to the
program, scanned symbol or predecessor state to compute a transition. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
namespace Branch
open Physical Cut
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
variable {N p q : Nat} {t u v : Term}
namespace Machine₂
variable (m : Machine₂ Q Γ)
local notation "Key" => Desc.Tag Q Γ

def flag (b : Bool) : Term := if b then s ⋄ s else s

def unflag (t : Term) : Bool := !leaf t

@[simp] theorem flag_nf (b) : nf (flag b)=true := by cases b <;> rfl
@[simp] theorem unflag_flag (b) : unflag (flag b)=b := by cases b <;> rfl

def message (d : Bool) (a b : Key) :=
  let book := (m.component d).table
  let w := book.written a b
  pair (flag d) (pair (flag (w.k == .turn)) (pair (book.front w) (book.label a b)))

theorem clear_message (d : Bool) (a b : Key) : nf (m.message d a b)=true := by
  let e := (m.component d).table
  have v := (e.pFront (e.written a b)).normal
  change nf (pair (flag d) (pair (flag ((e.written a b).k == .turn))
    (pair (e.front (e.written a b)) (e.label a b))))=true
  simp only [nf_pair,flag_nf,v,e.normal,Bool.and_self]

def notice (d : Bool) : Codebook Q Γ :=
  { (m.component d).table with
    label := m.message d
    normal := m.clear_message d
    focusLabel := fun _ _ => rfl
    oppositeLabel := by
      intro i j
      let e := (m.component d).table
      have g : e.written i ((e.index true).key j) = e.written i j := by
        simp only [Codebook.written,DirectMemory.Compiled.resultTag,Desc.newTag,e.readMark,e.readEmpty]
      unfold message
      dsimp only
      simp only [show (m.component d).table=e from rfl, g, e.oppositeLabel] }

def twin : Twins Q Γ where
  book := m.notice
  coords := fun _ => rfl
  capacity := fun _ => rfl

def field (z : Term) := rest (rest z)
def branch (z : Term) := unflag (first z)
def turned (z : Term) := unflag (first (rest z))
def value (z : Term) := symbol (rest (field z))

/-- The state reader takes only two key lists and an actual receipt.
The turn bit, mark and written symbol are present in its literal header.
The two longer strings come from its two operand subtrees. -/
def project (a : KeyList Q Γ) (r : Event) : Option (Tape Q Γ) := do
  let s ← a.control (field r.1)
  let c ← a.head (field r.1)
  let l := (a.stack (leftStack r.2)).tail
  let rgt := a.stack (rightStack r.2)
  pure ⟨s, if turned r.1 then rgt else l, c::(if turned r.1 then l else rgt)⟩

abbrev layout := interface m.states m.symbols m.blank
theorem layout_keys : m.layout = keys m.twin.board.toCodebook :=
  (same_interface (m.component false)).symm

theorem message_contents (x : Config Q Γ) (d : Bool) :
    let item := m.twin.protocol.item x d
    branch item.1=d ∧ turned item.1=m.twin.turns x d ∧
    value item.1=some (m.token x.tape [] d) ∧
    m.layout.control (field item.1)=some (m.twin.next x d).tape.control ∧
    m.layout.head (field item.1)=some (m.twin.instruction x d).write := by
  let e := m.twin
  let j := x.heap.focus.tag
  let k := x.heap.opposite.tag
  let z := e.tag x d
  let a := (m.component d).table
  have h : (e.protocol.item x d).1 =
      pair (flag d) (pair (flag (z.k == .turn)) (pair (e.board.front z) (a.label j k))) := by
    rw [←e.same_front d]
    rfl
  have hvalue : symbol (a.label j k)=some (m.token x.tape [] d) := m.arm_token x d
  let y := (e.next x d).heap.opposite
  have lab : z=y.tag := e.written x d
  have tr : (z.k == .turn)=e.turns x d := by
    rw [lab]
    have aux (b : Bool) (q : Mark Q) (c : Γ) (u v : Desc Q Γ) :
        ((Desc.grown b q c u v).tag.k == Kind.turn)=b := by cases b <;> rfl
    exact aux (e.turns x d) _ _ _ _
  have ft : portsAt (pair (e.board.front z) (a.label j k))=portsAt (e.board.enc y) := by
    rw [lab]; rfl
  have mk : m.layout.control (pair (e.board.front z) (a.label j k))=y.mark := by
    rw [m.layout_keys,←control_enc e.board y]
    unfold KeyList.control KeyList.lookup
    rw [ft]
  have sym : m.layout.head (pair (e.board.front z) (a.label j k))=y.top := by
    rw [m.layout_keys,←head_enc e.board y]
    unfold KeyList.head KeyList.lookup
    rw [ft]
  dsimp only
  rw [h]
  exact ⟨unflag_flag d,(unflag_flag _).trans tr,hvalue,mk,sym⟩

end Machine₂
end Branch
end DepthS
