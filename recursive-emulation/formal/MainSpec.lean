import StandardSpec
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringMachine.Tape

/-!
# The results of "The S combinator is computation universal"

This file contains statements only. Together with `StandardSpec.lean` it
imports nothing but Mathlib. The proofs are in `MainTheorems.lean`.

From `StandardSpec.lean` we use the following definitions of Section 2.

* `Term`, `code`          terms and their codes
* `Step`, `Reach`         one contraction, and finitely many
* `inner`, `outer`        one round of parallel innermost and outermost reduction
* `Round`                 contraction of any maximal set of disjoint redexes
* `Through n t u`         a reduction from `t` to `u` that contains `n` rounds
* `Test`, `Regular`       finite tree automata and regular sets of terms
* `Reader`, `Reader.emit` finite readers `D` and their value `D(t)`
-/

namespace StandardS
open Turing (Tape)

/-! ## Reductions -/

/-- A sequence `g 0 ->* g 1 ->* ...` is cofinal if every reduct of `g 0`
reduces to one of its terms. -/
def Cofinal (g : ℕ → Term) : Prop :=
  (∀ i, Reach (g i) (g (i + 1))) ∧ ∀ u, Reach (g 0) u → ∃ i, Reach u (g i)

/-- Confluence of a relation, as recalled in Section 2.5. -/
def Confluent {X : Type*} (R : X → X → Prop) : Prop :=
  ∀ a b c, Relation.ReflTransGen R a b → Relation.ReflTransGen R a c →
    ∃ d, Relation.ReflTransGen R b d ∧ Relation.ReflTransGen R c d

/-- The reduction of S-terms is confluent. -/
def Confluence : Prop := Confluent Step

/-- Section 2.1: every round is a reduction, and the two usual parallel
orders proceed in rounds. -/
def Orders : Prop :=
  (∀ t u, Round t u → Reach t u) ∧ (∀ t, Round t (inner t)) ∧ (∀ t, Round t (outer t))

/-- Section 2.2: if `D` is a finite reader and `L` is a regular set of words,
then the terms `t` with `D(t)` in `L` form a regular set. The word automaton
has the states `Fin n`, the table `δ`, the start `b` and accepts by `F`. -/
def ReaderRegular : Prop := ∀ (q i : ℕ) (D : Reader q i), RegularTests D.emit

/-! ## Deterministic computation -/

/-- Theorem 1. -/
def Theorem1 : Prop :=
  ∃ (q i : ℕ) (D : Reader q i) (a : Word) (d : Bool → Word), ∀ f : Word →. Word,
    (Partrec f ↔ ∃ b : Word, ∀ x : Word, ∃ A : Term,
      code A = a ++ x.flatMap d ++ b ∧
      ∀ y, (∃ n, D.emit (inner^[n] A) = some y) ↔ y ∈ f x) ∧
    (Partrec f → ∃ b : Word, ∀ x : Word, ∃ A : Term,
      code A = a ++ x.flatMap d ++ b ∧
      (∀ y, (∃ n, D.emit (inner^[n] A) = some y) ↔ y ∈ f x) ∧
      -- (a)
      (∀ t y, Reach A t → D.emit t = some y →
        y ∈ f x ∧ ∀ u, Reach t u → D.emit u = some y) ∧
      -- (b)
      (∀ y ∈ f x, ∃ N, ∀ n ≥ N, ∀ t, Through n A t → D.emit t = some y) ∧
      -- (c)
      (∀ y ∈ f x, ∀ g : ℕ → Term, g 0 = A → Cofinal g →
        ∃ n, ∀ k ≥ n, D.emit (g k) = some y))

/-! ### The addendum: the reader is chosen before the instructions -/

/-- The label of a state: a dot, a letter, or the end mark `#`. -/
inductive Sign where
  | dot
  | letter (b : Bool)
  | stop

/-- A letter is a word of length one. The other labels count as the empty word. -/
def Sign.word : Sign → Word
  | .letter b => [b]
  | _ => []

/-- State and tape of a deterministic machine `n` steps after `y`. The table `δ` contains
the instructions. It gives for each state and symbol the new state, the symbol to write
and the direction. The blank is `default`. -/
def after {Q Γ : Type} [Inhabited Γ] (δ : Q → Γ → Q × Γ × Turing.Dir) (y : Q × Tape Γ) :
    ℕ → Q × Tape Γ
  | 0 => y
  | n + 1 =>
    let z := after δ y n
    let e := δ z.1 z.2.head
    (e.1, (z.2.write e.2.1).move e.2.2)

/-- The machine announces `y`: the labels of its states, from the start on and without the
dots, begin with `y #`. -/
def Announces {Q Γ : Type} [Inhabited Γ] (label : Q → Sign) (δ : Q → Γ → Q × Γ × Turing.Dir)
    (y₀ : Q × Tape Γ) (y : Word) : Prop :=
  ∃ n, label (after δ y₀ n).1 = .stop ∧ (∀ k < n, label (after δ y₀ k).1 ≠ .stop) ∧
    y = (List.range n).flatMap fun k => (label (after δ y₀ k).1).word

/-- Addendum to Theorem 1. The reader `D` is chosen when the states with their labels and
the symbols are known, but not yet the instructions `δ` and the start state `q₀`. -/
def Addendum : Prop :=
  ∀ (Q Γ : Type) [Fintype Q] [Fintype Γ] [Inhabited Γ] (label : Q → Sign),
    ∃ (q i : ℕ) (D : Reader q i), ∀ (δ : Q → Γ → Q × Γ × Turing.Dir) (q₀ : Q),
      ∃ (a b : Word) (d : Γ → Word), ∀ x : List Γ, ∃ A : Term,
        code A = a ++ x.flatMap d ++ b ∧
        -- (a)
        (∀ t y, Reach A t → D.emit t = some y →
          Announces label δ (q₀, Tape.mk₁ x) y ∧ ∀ u, Reach t u → D.emit u = some y) ∧
        -- (b)
        (∀ y, Announces label δ (q₀, Tape.mk₁ x) y →
          ∃ N, ∀ n ≥ N, ∀ t, Through n A t → D.emit t = some y) ∧
        -- (c)
        (∀ y, Announces label δ (q₀, Tape.mk₁ x) y → ∀ g : ℕ → Term, g 0 = A → Cofinal g →
          ∃ n, ∀ k ≥ n, D.emit (g k) = some y)

/-- No algorithm decides, given the code of a term, whether it satisfies `P`. -/
def Undecidable (P : Term → Prop) : Prop :=
  ¬ ComputablePred fun w : Word => ∃ t, code t = w ∧ P t

/-- Corollary 2. -/
def Corollary2 : Prop :=
  ∃ 𝒜 : Term → Prop, Regular 𝒜 ∧
    Undecidable (fun t => ∃ n, 𝒜 (inner^[n] t)) ∧
    Undecidable (fun t => ∃ u, Reach t u ∧ 𝒜 u)

/-! ## Nondeterministic computation -/

/-- A machine with two instructions for each state and symbol. The blank is
`default`. An instruction gives the new state, the symbol to write and the
direction. -/
abbrev Machine (Q Γ : Type) := Bool → Q → Γ → Q × Γ × Turing.Dir

/-- A state, and the tape as it is seen from the head. -/
abbrev Config (Q Γ : Type) [Inhabited Γ] := Q × Tape Γ

/-- The configuration after instruction `b`. -/
def Machine.move {Q Γ : Type} [Inhabited Γ] (M : Machine Q Γ) (b : Bool)
    (y : Config Q Γ) : Config Q Γ :=
  let e := M b y.1 y.2.head
  (e.1, (y.2.write e.2.1).move e.2.2)

/-- The label of the vertex `w` in the computation tree that starts at `y`. -/
def Machine.tree {Q Γ : Type} [Inhabited Γ] (M : Machine Q Γ) (y : Config Q Γ)
    (w : Word) : Config Q Γ :=
  w.foldl (fun z b => M.move b z) y

/-- Finite binary trees with labelled vertices. -/
inductive Tree (α : Type) where
  | empty
  | node (label : α) (left right : Tree α)

/-- The label of the vertex `w`, or `none` if `w` is not a vertex. -/
def Tree.get {α : Type} : Tree α → Word → Option α
  | .empty, _ => none
  | .node y _ _, [] => some y
  | .node _ l _, false :: w => l.get w
  | .node _ _ r, true :: w => r.get w

/-- `w` is a vertex. -/
def Tree.Has {α : Type} (I : Tree α) (w : Word) : Prop := (I.get w).isSome = true

/-- A nonempty finite part of the infinite tree `T`, with the labels of `T`.
A `Tree` contains with every vertex `wb` also the vertex `w`. -/
def PartOf {α : Type} (T : Word → α) (I : Tree α) : Prop :=
  I.Has [] ∧ ∀ w y, I.get w = some y → y = T w

/-- Inclusion of labelled trees. -/
def Tree.Sub {α : Type} (I J : Tree α) : Prop := ∀ w y, I.get w = some y → J.get w = some y

/-- `v` is a vertex of `J` that is not in `I`. -/
def Tree.New {α : Type} (I J : Tree α) (v : Word) : Prop := J.Has v ∧ ¬ I.Has v

/-- Statements (a) to (e) of Theorem 3 for the machine `M`, the configuration
`y₀` at the root and the term `A`. -/
def Emulates {Q Γ : Type} [Inhabited Γ] (V : Term → Tree (Config Q Γ))
    (M : Machine Q Γ) (y₀ : Config Q Γ) (A : Term) : Prop :=
  -- (a)
  (∀ t, Reach A t → PartOf (M.tree y₀) (V t)) ∧
  -- (b)
  (∀ t u, Reach A t → Reach t u → (V t).Sub (V u)) ∧
  -- (c)
  (∀ I : ℕ → Tree (Config Q Γ), (∀ i, PartOf (M.tree y₀) (I i)) →
    (∀ i, (I i).Sub (I (i + 1))) →
    ∃ (g : ℕ → Term) (n : ℕ → ℕ), g 0 = A ∧ (∀ j, Step (g j) (g (j + 1))) ∧
      StrictMono n ∧ (∀ i, V (g (n i)) = I i) ∧
      ∀ j v w, (V (g j)).New (V (g (j + 1))) v → (V (g j)).New (V (g (j + 1))) w → v = w) ∧
  -- (d)
  (∀ y z b, ((∃ w, M.tree y₀ w = y) ∧ M.move b y = z) ↔
    ∃ t u w, Reach A t ∧ Step t u ∧
      (∀ v, (V t).New (V u) v ↔ v = w ++ [b]) ∧
      (V t).get w = some y ∧ (V u).get (w ++ [b]) = some z) ∧
  -- (e)
  (∀ w, (∃ N, ∀ n ≥ N, ∀ t, Through n A t → (V t).Has w) ∧
    ∀ g : ℕ → Term, g 0 = A → Cofinal g → ∃ n, ∀ k ≥ n, (V (g k)).Has w)

/-- Theorem 3. The map `V` is chosen before the machine. For every regular set `W`
of words and every state `q` the terms `t` for which `V t` has a vertex in `W` whose
label has the state `q` form a regular set. Here `W` is given by a word automaton with
the states `Fin n`, the table `δ`, the start `i` and the set `F` of accepting states. -/
def Theorem3 : Prop :=
  ∀ (Q Γ : Type) [Fintype Q] [Fintype Γ] [Inhabited Γ],
    ∃ V : Term → Tree (Config Q Γ),
      (∀ (n : ℕ) (δ : Fin n → Bool → Fin n) (i : Fin n) (F : Fin n → Bool) (q : Q),
        Regular fun t => ∃ w y, F (w.foldl δ i) = true ∧ (V t).get w = some y ∧ y.1 = q) ∧
      ∀ (M : Machine Q Γ) (q₀ : Q), ∃ (a b : Word) (d : Γ → Word), ∀ x : List Γ,
        ∃ A : Term, code A = a ++ x.flatMap d ++ b ∧ Emulates V M (q₀, Tape.mk₁ x) A

/-! ## Two limits -/

/-- The machine Latch. Instruction `b` leads from state 0 to state `1 + b`.
The states 1 and 2 are never left. The head always moves to the right. -/
def latch : Machine (Fin 3) Unit := fun b q _ =>
  (if q = 0 then (if b then 2 else 1) else q, (), .right)

/-- The start of Latch: state 0 on the blank tape. -/
def latchStart : Config (Fin 3) Unit := (0, Tape.mk₁ [])

/-- Theorem 4. The partial function `D` has the value `none` where it is undefined. -/
def Theorem4 : Prop :=
  ∀ (X : Type) (R : X → X → Prop), Confluent R →
    ∀ (A : X) (D : X → Option (Config (Fin 3) Unit)),
      ¬ ((∀ b, ∃ t, Relation.ReflTransGen R A t ∧ D t = some (latch.move b latchStart)) ∧
         (∀ t, Relation.ReflTransGen R A t →
            ∃ u, Relation.ReflTransGen R t u ∧ (D u).isSome = true) ∧
         (∀ t u y z, Relation.ReflTransGen R A t → Relation.ReflTransGen R t u →
            D t = some y → D u = some z → ∃ w, latch.tree y w = z))

/-- A finite tree whose leaves are `S` or holes. -/
inductive Pattern where
  | hole
  | s
  | app (l r : Pattern)

/-- Put the term `t` into every hole. -/
def Pattern.fill (t : Term) : Pattern → Term
  | .hole => t
  | .s => .s
  | .app l r => .app (l.fill t) (r.fill t)

def Pattern.HasHole : Pattern → Prop
  | .hole => True
  | .s => False
  | .app l r => l.HasHole ∨ r.HasHole

/-- A copying rule. A label is active if `tree` gives it a pattern. -/
structure CopyingRule (q : ℕ) where
  label : Test q
  tree : Fin q → Option Pattern
  copies : ∀ k P, tree k = some P → P.HasHole

namespace CopyingRule
variable {q : ℕ} (R : CopyingRule q)

/-- `t` has an active label. -/
def active (t : Term) : Bool := (R.tree (R.label.run t)).isSome

/-- No subterm of `t` has an active label. -/
def quiet : Term → Bool
  | .s => !R.active .s
  | .app l r => !R.active (.app l r) && quiet l && quiet r

/-- Replace the whole term `t` if it is active. -/
def replace (t : Term) : Term := ((R.tree (R.label.run t)).map (Pattern.fill t)).getD t

/-- One round of parallel innermost replacement. It treats the active subterms
that have no active proper subterm. -/
def round : Term → Term
  | .s => R.replace .s
  | .app l r => if R.quiet l && R.quiet r then R.replace (.app l r)
                else .app (round l) (round r)

end CopyingRule

/-- Proposition 5. -/
def Proposition5 : Prop :=
  ∀ (q : ℕ) (R : CopyingRule q) (𝒜 : Term → Prop), Regular 𝒜 →
    Regular (fun t => ∃ n, 𝒜 (R.round^[n] t)) ∧
    ComputablePred fun w : Word => ∃ t, code t = w ∧ ∃ n, 𝒜 (R.round^[n] t)

end StandardS
