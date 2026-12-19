import DepthCompact

/-! The 40-state 20-symbol machine behind the executable word examples.
The state and symbol enumerations follow the order used in the example files.
True denotes the right stack or a rightward move. -/
namespace DepthS.Interpreter
open DirectMemory
open DirectTerminal (clock clock_succ)
open Live.Stream (Token)

inductive Op
  | pop (right : Bool)
  | push (right bit : Bool)
  deriving DecidableEq, Repr

def side : Op → Bool
  | .pop d | .push d _ => d

inductive Sym
  | blank | bit (b : Bool)
  | dollar | fence | dot | anchor | bar | endMark | next | plus | mark | cross | cursor
  | op (o : Op)
  deriving DecidableEq, Repr

inductive State
  | fetch | halt | trap | field | skip | bars | next | origin | first
  | rewind | findMark | tick | jump | cursor | advance | restore | finish | enter
  | select (b : Bool)
  | take (right : Bool)
  | back (right b : Bool)
  | mark (o : Op)
  | seek (o : Op)
  | start | emit
  deriving DecidableEq, Repr

abbrev Action := Instruction State Sym

def fieldRule (a : Sym) : Action :=
  match a with
  | .endMark => ⟨.halt,a,true⟩
  | .next => ⟨.next,a,true⟩
  | .bar => ⟨.origin,.mark,false⟩
  | _ => ⟨.trap,a,true⟩

def unwind (q dest : State) (a : Sym) : Action :=
  if a = .dollar then ⟨dest,a,true⟩ else ⟨q,a,false⟩

def boundary (d : Bool) : Sym := if d then .fence else .dollar

def rule (q : State) (a : Sym) : Action :=
  match q,a with
  | .halt,.dollar => ⟨.start,a,true⟩
  | .halt,_ => ⟨.halt,a,false⟩
  | .start,_ => ⟨.emit,a,false⟩
  | .emit,_ => ⟨.emit,a,false⟩
  | .fetch,.op o => ⟨.mark o,a,false⟩
  | .mark o,.dot => ⟨.seek o,.anchor,side o⟩
  | .seek o,_ =>
    if a ≠ .blank then ⟨.seek o,a,side o⟩
    else match o with
    | .pop d => ⟨.take d,.blank,!d⟩
    | .push d b => ⟨.back d false,.bit b,!d⟩
  | .take d,.bit b => ⟨.back d b,.blank,!d⟩
  | .take d,_ =>
    if a = boundary d then ⟨.back d false,a,!d⟩ else ⟨.trap,a,true⟩
  | .back _ b,.anchor => ⟨.select b,.dot,true⟩
  | .back d b,_ => ⟨.back d b,a,!d⟩
  | .select b,.op _ => ⟨if b then .skip else .field,a,true⟩
  | .skip,.endMark | .skip,.bar | .skip,.next => ⟨.bars,a,true⟩
  | .bars,.plus => ⟨.bars,a,true⟩
  | .bars,_ | .field,_ => fieldRule a
  | .next,_ => ⟨if a = .dot then .fetch else .next,a,true⟩
  | .origin,_ => unwind .origin .first a
  | .rewind,_ => unwind .rewind .findMark a
  | .jump,_ => unwind .jump .cursor a
  | .finish,_ => unwind .finish .enter a
  | .first,.dot => ⟨.rewind,.cursor,false⟩
  | .findMark,_ => ⟨if a = .mark then .tick else .findMark,a,true⟩
  | .tick,.cross => ⟨.tick,a,true⟩
  | .tick,.plus => ⟨.jump,.cross,false⟩
  | .tick,.endMark | .tick,.next | .tick,.bar | .tick,.dot | .tick,.cursor | .tick,.fence =>
    ⟨.restore,a,false⟩
  | .cursor,.cursor => ⟨.advance,.dot,true⟩
  | .cursor,_ => ⟨.cursor,a,true⟩
  | .advance,.dot => ⟨.rewind,.cursor,false⟩
  | .advance,_ => ⟨.advance,a,true⟩
  | .restore,.cross => ⟨.restore,.plus,false⟩
  | .restore,.mark => ⟨.finish,.bar,false⟩
  | .enter,.cursor => ⟨.fetch,.dot,true⟩
  | .enter,_ => ⟨.enter,a,true⟩
  | _,_ => ⟨.trap,a,true⟩

def label : State → Sym → Token
  | .start,_ => .start
  | .emit,.dollar => .bit true
  | .emit,.bit b => .bit b
  | .emit,_ => .stop
  | _,_ => .go

def operations : List Op :=
  [.pop false,.pop true,.push false false,.push false true,.push true false,.push true true]

theorem member (o : Op) : o ∈ operations := by
  cases o with
  | pop d => cases d <;> decide
  | push d b => cases d <;> cases b <;> decide

def symbols : Alphabet Sym where
  items := [.blank,.bit false,.bit true,.dollar,.fence,.dot,.anchor,.bar,.endMark,
    .next,.plus,.mark,.cross,.cursor] ++ operations.map .op
  cover a := by
    cases a with
    | bit b => cases b <;> decide
    | op o => exact List.mem_append_right _ (List.mem_map_of_mem (member o))
    | _ => decide

def states : Alphabet State where
  items := [.fetch,.halt,.trap,.field,.skip,.bars,.next,.origin,.first,.rewind,
    .findMark,.tick,.jump,.cursor,.advance,.restore,.finish,.enter,.select false,
    .select true,.take false,.take true,.back false false,.back false true,
    .back true false,.back true true] ++ operations.map .mark ++ operations.map .seek ++
    [.start,.emit]
  cover q := by
    cases q with
    | mark o | seek o => simp [member]
    | select b | take b => cases b <;> decide
    | back d b => cases d <;> cases b <;> decide
    | _ => decide

def machine : Machine State Sym := ⟨states,symbols,rule,.blank,label⟩

theorem dimensions : states.items.length = 40 ∧ symbols.items.length = 20 ∧
    machine.table.slots = 162 := by
  rw [Machine.capacity]
  decide

abbrev W := List Sym
abbrev Bits := List Bool
abbrev Config := Tape State Sym

def step := Live.tick rule .blank
def out (x : Config) := label x.control.state (x.focus.head?.getD .blank)

end DepthS.Interpreter
