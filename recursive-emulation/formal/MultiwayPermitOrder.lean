import MultiwayPermissions
import Mathlib.Data.Finset.Lattice.Fold

/-! Coherent literal representatives of finite open permission sets. The
protected generator and canonical trie layout follow Filin, Appendix C.7. -/
namespace MultiwayPermitOrder
open TwoScans TwoScans.Term MultiwayObstruction MultiwayPermissions
local infixl:70 " ⋄ " => Term.app

inductive Trie where
  | leaf
  | node (l r : Trie)

def words : Trie → Finset Word
  | .leaf => ∅
  | .node l r => rootAnd (words l) (words r)

def trie : Nat → Finset Word → Trie
  | 0, _ => .leaf
  | n+1, I => if [] ∈ I then .node (trie n (children false I)) (trie n (children true I))
              else .leaf

abbrev Closed (I : Finset Word) := ∀ a b : Word, a++b ∈ I → a ∈ I

private theorem words_trie (d : Nat) (I : Finset Word) (closed : Closed I)
    (bound : ∀ w ∈ I, w.length < d) : words (trie d I) = I := by
  induction d generalizing I with
  | zero =>
    ext w
    have none (h : w ∈ I) := Nat.not_lt_zero _ (bound w h)
    simpa [trie,words] using none
  | succ d ih =>
    by_cases root : [] ∈ I
    · have sub (b : Bool) : words (trie d (children b I)) = children b I := by
        apply ih
        · intro a c mem
          exact (mem_children b I a).mpr (closed (b::a) c ((mem_children b I _).mp mem))
        · intro a mem
          exact Nat.lt_of_succ_lt_succ (bound (b::a) ((mem_children b I a).mp mem))
      ext w
      simp only [trie,root,ite_true,words,sub]
      cases w with
      | nil => simp [root]
      | cons b w => cases b <;> simp
    · ext w
      have none (h : w ∈ I) := root (closed [] w h)
      simpa [trie,root,words] using none

def nextM : Nat → Nat → Nat
  | 0, n => n+2
  | m+1, _ => m

def nextN : Nat → Nat → Nat
  | 0, n => n+1
  | _+1, n => n

def junk (m n : Nat) := C (nextN m n) ⋄ s ⋄ D (nextM m n) (nextN m n+2)

private theorem one_node (m n : Nat) :
    let z := D (nextM m n) (nextN m n+2)
    Reach (D m (n+2)) (frame z z (junk m n)) := by
  cases m with | zero => exact open_zero n | succ m => exact open_succ m n

def compile : Trie → Nat → Nat → Term
  | .leaf, m, n => D m (n+2)
  | .node l r, m, n =>
     frame (compile l (nextM m n) (nextN m n)) (compile r (nextM m n) (nextN m n))
       (junk m n)

private theorem exact_tree (t : Trie) (m n) : opened (compile t m n) = words t := by
  induction t generalizing m n with
  | leaf => exact unopened _ _
  | node l r il ir => simp [compile,words,opened_frame,il,ir]

private theorem reaches_tree (t : Trie) (m n) : Reach (D m (n+2)) (compile t m n) := by
  induction t generalizing m n with
  | leaf => exact .refl
  | node l r il ir => exact (one_node m n).trans (frame_both (il _ _) (ir _ _))

private theorem extends_tree (a b : Trie) (h : words a ⊆ words b) (m n) :
    Reach (compile a m n) (compile b m n) := by
  induction b generalizing a m n with
  | leaf =>
    cases a with
    | leaf => exact .refl
    | node l r =>
      have bad : [] ∈ (∅ : Finset Word) := h (empty_node (L:=words l) (R:=words r))
      contradiction
  | node l r il ir =>
    cases a with
    | leaf => exact reaches_tree _ m n
    | node c d =>
      have left : words c ⊆ words l := fun _ hw => left_node.mp (h (left_node.mpr hw))
      have right : words d ⊆ words r := fun _ hw => right_node.mp (h (right_node.mpr hw))
      exact frame_both (il c left _ _) (ir d right _ _)

def shape (I : Finset Word) : Trie := trie (I.sup List.length + 1) I

private theorem shape_eq (I : Finset Word) (closed : Closed I) : words (shape I) = I :=
  words_trie _ I closed (fun _ hw => Nat.lt_succ_of_le (Finset.le_sup (f:=List.length) hw))

/-- Computable literal target term for the requested permission ideal. -/
def canonical (I : Finset Word) := compile (shape I) 2 0

@[simp] theorem empty : canonical ∅ = generator := rfl

theorem «exact» (I : Finset Word) (closed : Closed I) : opened (canonical I) = I :=
  (exact_tree _ _ _).trans (shape_eq I closed)

theorem reachable (I : Finset Word) (_ : Closed I) : Reach generator (canonical I) :=
  reaches_tree _ 2 0

/-- Inclusion of finite prefix ideals is precisely ordinary reachability
between their canonical literal S representatives. -/
theorem embeds (I J : Finset Word) (ci : Closed I) (cj : Closed J) :
    Reach (canonical I) (canonical J) ↔ I ⊆ J := by
  constructor
  · intro h
    simpa only [MultiwayPermitOrder.exact I ci,MultiwayPermitOrder.exact J cj] using monotone h
  · intro h
    exact extends_tree (shape I) (shape J) (by simpa only [shape_eq I ci,shape_eq J cj] using h) 2 0

end MultiwayPermitOrder
#print axioms MultiwayPermitOrder.embeds
