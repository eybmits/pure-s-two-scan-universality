import Mathlib.Computability.Partrec
import Mathlib.Logic.Relation

/-! Independent specification. The only machine data allowed at the interface
are finite tables and constant binary strings. -/
namespace StandardS
abbrev Word := List Bool

inductive Term where
  | s
  | app (l r : Term)
open Term
local infixl:65 " ⋆ " => Term.app

def code : Term → Word
  | s => [false]
  | app l r => true :: (code l ++ code r)

inductive Step : Term → Term → Prop where
  | root (x y z) : Step (s ⋆ x ⋆ y ⋆ z) (x ⋆ z ⋆ (y ⋆ z))
  | left {l l'} (r) : Step l l' → Step (l ⋆ r) (l' ⋆ r)
  | right {r r'} (l) : Step r r' → Step (l ⋆ r) (l ⋆ r')
abbrev Reach := Relation.ReflTransGen Step

def fire : Term → Term → Option Term
  | app (app s x) y, z => some (x ⋆ z ⋆ (y ⋆ z))
  | _, _ => none

def normal : Term → Bool
  | s => true
  | app l r => (fire l r).isNone && normal l && normal r

def inner : Term → Term
  | s => s
  | app l r => if normal l && normal r then (fire l r).getD (l ⋆ r)
               else inner l ⋆ inner r

def outer : Term → Term
  | s => s
  | app l r => (fire l r).getD (outer l ⋆ outer r)

def develop : Term → Term
  | s => s
  | app (app (app s x) y) z => develop x ⋆ develop z ⋆ (develop y ⋆ develop z)
  | app l r => develop l ⋆ develop r

/-- Each round contracts a maximal family of disjoint redexes.
Equal subtrees use the same choice whenever a descent reaches them. -/
def Maximal (r : Term → Term) : Prop :=
  r s = s ∧ ∀ l u,
    (fire l u = some (r (l ⋆ u))) ∨
    (r (l ⋆ u) = r l ⋆ r u ∧ (normal l = true → normal u = true → fire l u = none))

structure Test (q : Nat) where
  leaf : Fin q
  fork : Fin q → Fin q → Fin q

def Test.run {q} (a : Test q) : Term → Fin q
  | s => a.leaf
  | app l r => a.fork (a.run l) (a.run r)

def Regular (P : Term → Prop) : Prop :=
  ∃ (q : Nat) (a : Test q) (accept : Fin q → Bool), ∀ t, accept (a.run t) = true ↔ P t

inductive Cmd (i : Nat) where
  | fail
  | stop
  | move (right : Bool) (next : Fin i) (bit : Option Bool)

structure Reader (q i : Nat) where
  label : Test q
  start : Fin i
  table : Fin i → Fin q → Cmd i

/-- Mark by a finite bottom-up pass. Follow just one path, emitting at most
one bit per edge. The main theorem uses emit, in path order. -/
def Reader.visit {q i} (m : Reader q i) : Term → Fin i → Option Word
  | s, j => match m.table j m.label.leaf with
    | .stop => some []
    | _ => none
  | app l r, j => match m.table j (m.label.run (l ⋆ r)) with
    | .stop => some []
    | .fail => none
    | .move false k b => (m.visit l k).map (b.toList ++ ·)
    | .move true k b => (m.visit r k).map (b.toList ++ ·)

def Reader.emit {q i : Nat} (m : Reader q i) (t : Term) := m.visit t m.start

def Reader.read {q i} (m : Reader q i) (t : Term) := (m.visit t m.start).map List.reverse

def Graph (read : Term → Option Word) (t : Term) (out : Part Word) : Prop :=
  ∀ y, (∃ n : Nat, read (inner^[n] t) = some y) ↔ y ∈ out

def Robust (read : Term → Option Word) (t : Term) (out : Part Word) : Prop :=
  (∀ u y, Reach t u → read u = some y →
    y ∈ out ∧ ∀ v, Reach u v → read v = some y) ∧
  (∀ y ∈ out, ∀ r, Maximal r ∨ r = develop →
    ∃ n : Nat, ∀ k ≥ n, read (r^[k] t) = some y) ∧
  (∀ y ∈ out, ∀ g : Nat → Term, g 0 = t → (∀ j, Reach (g j) (g (j+1))) →
    (∀ i, ∃ j ≥ i, Reach (develop (g i)) (g j)) →
    ∃ n, ∀ k ≥ n, read (g k) = some y)

/-! No stationarity, uniformity, history independence or computability
hypothesis on the choices. Each round selects a maximal disjoint family
of redexes. A root contraction excludes all descendants. Skipping an
available root requires some proper redex, and both children then use
maximal families, possibly with different policies on equal subtrees. -/

inductive Round : Term → Term → Prop where
  | leaf : Round s s
  | contract (x y z) : Round (s ⋆ x ⋆ y ⋆ z) (x ⋆ z ⋆ (y ⋆ z))
  | both {l r l' r'} : (normal l = true → normal r = true → fire l r = none) →
      Round l l' → Round r r' → Round (l ⋆ r) (l' ⋆ r')

/-- Count only complete rounds. Allow any finite sequence of ordinary
contractions before the first round, between rounds and after the last. -/
inductive Through : Nat → Term → Term → Prop where
  | zero {a b} : Reach a b → Through 0 a b
  | next {n a b c d} : Through n a b → Round b c → Reach c d → Through (n+1) a d

def Uniform (read : Term → Option Word) (t : Term) (out : Part Word) : Prop :=
  ∀ y ∈ out, ∃ n, ∀ k ≥ n, ∀ v, Through k t v → read v = some y

def RegularTests (read : Term → Option Word) : Prop :=
  ∀ n (δ : Fin n → Bool → Fin n) (b : Fin n) (A : Fin n → Bool),
    Regular (fun t => ∃ y, read t = some y ∧ A (y.foldl δ b) = true)

/-- The order has no parameters. Only the constant suffix depends on f.
Even the number of counted rounds needed can be chosen uniformly over
all sequences of choices and all finite intervening reductions. -/
def Result : Prop :=
  Maximal inner ∧ Maximal outer ∧
  (∀ a b, Round a b → Reach a b) ∧
  (∀ r, Maximal r → ∀ t, Round t (r t)) ∧
  (∀ t, Through 1 t (develop t)) ∧
    ∃ (q i : Nat) (m : Reader q i) (a : Word) (d : Bool → Word),
      Regular (fun t => (m.emit t).isSome = true) ∧ RegularTests m.emit ∧
      ∀ f : Word →. Word, Partrec f ↔ ∃ b : Word, ∀ x : Word,
      ∃ t, code t = a ++ x.flatMap d ++ b ∧ Graph m.emit t (f x) ∧
        Robust m.emit t (f x) ∧ Uniform m.emit t (f x)

end StandardS
