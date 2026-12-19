import DepthCompressed

/-! Compact finite tables. The focus lookup needs the symbol and a tail
flag. The opposite lookup needs a control mark and an empty flag.
This also gives a direct interface for executable Mealy machines. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
open Live.Stream (Token)
open DirectTerminal (clock)
open Shield.Universal (code)
variable {Q Γ : Type}

def marks (a : Alphabet Q) : Alphabet (Mark Q) :=
  (a.prod Alphabet.bools).project (fun x => Mark.mk x.1 x.2)
    (fun x => (x.state,x.rightward)) (fun _ => rfl)

def focusKey (v : Option Γ × Bool) : Desc.Tag Q Γ := ⟨.zero,none,v.1,v.2⟩
def oppositeKey (blank : Γ) (v : Option (Mark Q) × Bool) : Desc.Tag Q Γ :=
  ⟨.zero,v.1,if v.2 then none else some blank,true⟩

def focusIndex (a : Alphabet Γ) : Index (Desc.Tag Q Γ) where
  items := (a.option.prod Alphabet.bools).items.map focusKey
  key := fun i => focusKey (i.head,i.endAfter)
  covers := fun _i => List.mem_map.mpr ⟨_,(a.option.prod Alphabet.bools).cover _,rfl⟩

def oppositeIndex (q : Alphabet Q) (blank : Γ) : Index (Desc.Tag Q Γ) where
  items := ((marks q).option.prod Alphabet.bools).items.map (oppositeKey blank)
  key := fun j => oppositeKey blank (j.control,j.head.isNone)
  covers := fun _j => List.mem_map.mpr ⟨_,((marks q).option.prod Alphabet.bools).cover _,rfl⟩

structure Machine (Q Γ : Type) where
  states : Alphabet Q
  symbols : Alphabet Γ
  delta : Q → Γ → Instruction Q Γ
  blank : Γ
  output : Q → Γ → Token

namespace Machine
variable (m : Machine Q Γ)

def table : Codebook Q Γ where
  index := fun b => if b then oppositeIndex m.states m.blank else focusIndex m.symbols
  slots := max (focusIndex (Q:=Q) m.symbols).items.length (oppositeIndex m.states m.blank).items.length
  fits := by intro b; cases b; exact Nat.le_max_left ..; exact Nat.le_max_right ..
  delta := m.delta
  blank := m.blank
  label := fun i j => glyph (match j.control with
    | none => .bad
    | some q => m.output q.state (i.head.getD m.blank))
  normal := fun _ _ => normal_glyph _
  readSymbol := fun _ => rfl
  readTail := fun _ => rfl
  readMark := fun _ => rfl
  readEmpty := by
    intro j
    change (if j.head.isNone then (none : Option Γ) else some m.blank).isNone=j.head.isNone
    cases j.head <;> rfl
  focusLabel := fun _ _ => rfl
  oppositeLabel := fun _ _ => rfl

theorem product_size {X Y} (a : Alphabet X) (b : Alphabet Y) :
    (a.prod b).items.length = a.items.length * b.items.length := by
  unfold Alphabet.prod
  dsimp only
  induction a.items with
  | nil => simp
  | cons _ l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem dimensions :
    (m.table.index false).items.length = 2*(m.symbols.items.length+1) ∧
    (m.table.index true).items.length = 2*(2*m.states.items.length+1) := by
  have two : Alphabet.bools.items.length=2 := rfl
  have om {α} (a : Alphabet α) : a.option.items.length = a.items.length+1 := by
    simp [Alphabet.option]
  have len : (marks m.states).items.length=m.states.items.length*2 := by
    simp only [marks,Alphabet.project,List.length_map,product_size,two]
  change ((m.symbols.option.prod Alphabet.bools).items.map (focusKey (Q:=Q))).length=_ ∧
    (((marks m.states).option.prod Alphabet.bools).items.map (oppositeKey m.blank)).length=_
  simp only [List.length_map,product_size,two,om,len]
  constructor <;> omega

theorem capacity : m.table.slots =
    max (2*(m.symbols.items.length+1)) (2*(2*m.states.items.length+1)) := by
  rw [←m.dimensions.1,←m.dimensions.2]; rfl

variable (v : Tape Q Γ)
def trace (i : Nat) : Token :=
  let t := clock (Live.tick m.delta m.blank) i v
  m.output t.control.state (t.focus.head?.getD m.blank)

variable [DecidableEq Q] [DecidableEq Γ]

theorem expected_output (i : Nat) :
    symbol (m.table.expected v i).1 = some (m.trace v i) := by
  obtain ⟨mk,_,fx,_⟩ := Live.flow_rep m.delta m.blank v i
  simp only [Codebook.expected,Codebook.emission,Codebook.heap,table,Desc.tag,mk,
    symbol_glyph,trace,←fx,Desc.top_contents]

theorem exact (j : Nat) :
    slide (code (m.table.snapshot v j)) = samples (m.trace v) (m.table.doneCount v j) := by
  rw [slide_code,text_eq,Codebook.completed]
  have h (l : List Nat) :
      (l.map (m.table.expected v)).filterMap (fun x => symbol x.1) = l.map (m.trace v) := by
    induction l with
    | nil => rfl
    | cons i l ih => simp [expected_output,ih]
  exact h _

theorem emits (j : Nat) :
    beacon <:+: code (m.table.snapshot v j) ↔
      ∃ i, m.table.fire v i < j ∧ m.trace v i=.stop := by
  change mark .stop <:+: _ ↔ _
  rw [←slide_iff,exact,samples,List.mem_map]
  simp only [List.mem_range,Codebook.fired_iff]

end Machine
end DepthS
