import Mathlib.Computability.Halting
import Mathlib.Data.Fintype.Card

/-! Independent statement of the serial result. This file imports only Mathlib.
An application is 1 followed by its two children. A bare S is 0.
The type of a transducer state must be finite in the specification below. -/
namespace PureSerial

abbrev Bits := List Bool
inductive Tree where
  | s
  | ap (l r : Tree)
open Tree

def code : Tree → Bits
  | s => [false]
  | ap l r => true :: (code l ++ code r)

def root : Tree → Tree → Option Tree
  | ap (ap s a) b, x => some (ap (ap a x) (ap b x))
  | _, _ => none

def right (depth : Nat) : Bool :=
  let d := depth % 290
  d == 0 || d == 2 || d == 6 || d == 8 || d == 10 ||
  (12 ≤ d && d ≤ 14) || d == 16 || d == 17 || d == 19 ||
  (21 ≤ d && d ≤ 24) || (26 ≤ d && d ≤ 28) || d == 30 ||
  (32 ≤ d && d ≤ 50) || d == 53 || d == 62 || d == 63

/-- Try children in priority order, then the root. Restart at depth zero. -/
def visit (d : Nat) : Tree → Option Tree
  | s => none
  | ap l r =>
    let a := fun _ : Unit => (visit (d+1) l).map (fun v => ap v r)
    let b := fun _ : Unit => (visit (d+1) r).map (ap l)
    if right d then b () <|> a () <|> root l r
    else a () <|> b () <|> root l r

structure Scanner (I Q : Type) where
  front : Bits
  start : Q
  read : Q → I → Q × Bits
  finish : Q → Option Bits

def Scanner.scan {I Q} (m : Scanner I Q) (q : Q) : List I → Option Bits
  | [] => m.finish q
  | a::w => (m.scan (m.read q a).1 w).map ((m.read q a).2 ++ ·)

def Scanner.apply {I Q} (m : Scanner I Q) (w : List I) :=
  (m.scan m.start w).map (m.front ++ ·)

def marker : Bits := [true,true,true,false,true,false,true,false,false,false]

/-- Every input has an infinite literal orbit. Each function has one program
for all inputs. There is no function parameter in the writer, order or reader. -/
def Claim : Prop :=
  ∃ (I Q : Type) (_ : Fintype I) (_ : Fintype Q)
    (E : Scanner (Option Bool) I) (D : Scanner Bool Q) (t : Bits → Bits → Nat → Tree),
    Fintype.card I = 21 ∧
    (∀ p x, E.apply (p.map some ++ none :: x.map some) = some (code (t p x 0))) ∧
    (∀ p x j, visit 0 (t p x j) = some (t p x (j+1))) ∧
    ∀ f : Bits →. Bits, Partrec f → ∃ p, ∀ x,
      (∀ j, marker <:+: code (t p x j) ↔ ∃ y, D.apply (code (t p x j)) = some y) ∧
      (∀ j y, D.apply (code (t p x j)) = some y → y ∈ f x ∧
        ∀ k ≥ j, D.apply (code (t p x k)) = some y) ∧
      (∀ y, y ∈ f x → ∃ j, D.apply (code (t p x j)) = some y)

end PureSerial
