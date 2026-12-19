import DepthQuery

/-! A bottom-up automaton stores its answer for every incoming
phase and every incoming state of the finite word automaton. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
namespace Branch
variable {X : Type} {N p q n : Nat} {t u v l r a b : Term}
open TwoScans.Automata
open DirectReader (normalFold normalFold_run)
open Generation (Phase pos next_pos)
variable {I Q : Type} {P : Term → Prop}

variable (A : DFA I) (B : Fold Q) (f : Q → Bool)

abbrev Answer (N : Nat) (I Q : Type) := ((Fin 4 × Bool) × Q) × (Phase N → I → Bool)

def question (N : Nat) : Fold (Answer N I Q) :=
  (normalFold.zip B).extend (fun _ _ => false) fun x y d i =>
    let k := pos N (d.val+1)
    if (d.val == 1) && !x.1.1.2 && !y.1.1.2 then
      x.2 k (A.read i false) || y.2 k (A.read i true)
    else
      x.2 k i || (A.accept i && f x.1.2) || y.2 k i

theorem question_run (e : ∀ t, f (B.run t)=true ↔ isLabel P t) (N p : Nat) (i : I) (t : Term) :
    ((question A B f N).run t).2 (pos N p) i=true ↔ query A P N p i t := by
  let F := question A B f N
  have base (x) : (F.run x).1 = (normalFold.run x,B.run x) :=
    (Fold.extend_base ..).trans (Fold.zip_run ..)
  induction t generalizing p i with
  | s =>
    have nil (w) : collect N p s w=[] := by rw [collect]
    change false=true ↔ _
    simp [query,nil]
  | app l r ih jh =>
    let k := pos N ((pos N p).val+1)
    change (if ((pos N p).val == 1) && !(F.run l).1.1.2 && !(F.run r).1.1.2 then
        (F.run l).2 k (A.read i false) || (F.run r).2 k (A.read i true)
      else
        (F.run l).2 k i || (A.accept i && f (F.run l).1.2) || (F.run r).2 k i) = true ↔ _
    rw [base l,base r,normalFold_run,normalFold_run,show k=pos N (p+1) from next_pos N p]
    have j : ((pos N p).val == 1 && !(nf l) && !(nf r)) = junction N p l r := rfl
    dsimp only
    rw [j]
    cases z : junction N p l r
    · simp only [Bool.false_eq_true,↓reduceIte,Bool.or_eq_true,Bool.and_eq_true,F,e,
        ih,jh,each A P i z]
    · simp only [↓reduceIte,Bool.or_eq_true,F,ih,jh,two A P i z]

theorem regular_query [FinStates I] (reg : Regular P) (N p) (i : I) :
    Regular (query A P N p i) := by
  classical
  obtain ⟨Q,q,B,f,h⟩ := regular_label reg
  let _ := q
  refine ⟨_,inferInstance,question A B f N,fun a => a.2 (pos N p) i,?_⟩
  exact question_run A B f h N p i

end Branch
end DepthS
