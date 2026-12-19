import LiveDomain

/-! The stream alphabet and reader interface. Only the existence of a
guarded path to a fixed port is tested. The reader receives neither a
transition table nor a decoded tape. A missing lamp suspends the read. -/
namespace Live.Stream
open TwoScans TwoScans.Automata Turing.PartrecToTM2
open DirectMemory DirectTerminal DirectOutput
open DirectCertified (symbols)

inductive Token where
  | go | start | bit (b : Bool) | stop | bad
  deriving DecidableEq, Repr

def glyph : Option Γ' → Token
  | some .bit0 => .bit false
  | some .bit1 => .bit true
  | none => .stop
  | _ => .bad

variable {P : Type}

def emit (q : Physical P) (c : UniversalPost.Cell) : Token :=
  match q with
  | .live _ => .go
  | .signal => .start
  | .spent => glyph (c.2 K'.main)

abbrev Label (P : Type) := Desc.Tag (Physical P) UniversalPost.Cell

def display (k : Label P) : Token :=
  match k.control with
  | some m => emit m.state (k.head.getD default)
  | none => .bad

variable (P : Type) [FinStates P] [DecidableEq P]

def lit (t : Term) (k : Label P) : Bool :=
  (route (alarmPath ((symbols P).items.idxOf k)) t).isSome

def lamp (t : Term) : Option Token :=
  ((symbols P).items.find? (lit P t)).map display

def follow : Sel := locate (symbols P)

def traceAt (t : Term) (i : Nat) : Option Token :=
  (iter (follow P) i t).bind (lamp P)

def Matches (g : Nat → Option Token) (w : List Token) : Prop :=
  ∀ (j : Nat) (a : Token), w[j]? = some a → g j = some a

def frame (y : List Bool) : List Token :=
  .start :: .bit true :: (y.reverse.map Token.bit ++ [.stop])

def reports (t : Term) (y : List Bool) : Prop :=
  ∃ i : Nat, Matches (traceAt P t) (List.replicate i Token.go ++ frame y)
end Live.Stream
