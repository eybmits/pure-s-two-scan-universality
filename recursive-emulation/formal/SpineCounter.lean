import InterpReturn

namespace SpineCounter
inductive Cell where
  | bit (b : Bool)
  | aux
  | fence
  deriving DecidableEq, Repr

inductive Delta where
  | dec
  | stay
  | inc
  deriving DecidableEq, Repr

def shift (c : Nat) : Delta → Nat
  | .dec => c-1
  | .stay => c
  | .inc => c+1

structure Machine (Q : Type) where
  start : Q
  halt : Q → Bool
  rule : Q → Bool → Option Cell → Q × Delta × List Cell

structure Cfg (Q : Type) where
  state : Q
  count : Nat
  stack : List Cell

variable {Q : Type}
def Machine.step (m : Machine Q) (v : Cfg Q) : Cfg Q :=
  let (q,d,w) := m.rule v.state (v.count == 0) v.stack.head?
  ⟨q,shift v.count d,w ++ v.stack.tail⟩

def Machine.init (m : Machine Q) (xs : List Bool) : Cfg Q :=
  ⟨m.start,0,xs.reverse.map Cell.bit⟩

def Machine.atTime (m : Machine Q) (xs : List Bool) : Nat → Cfg Q
  | 0 => m.init xs
  | i+1 => m.step (m.atTime xs i)

end SpineCounter
