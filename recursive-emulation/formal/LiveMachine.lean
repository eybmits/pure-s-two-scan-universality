import LiveNext
import ShieldRegular

/-! Finite-state selection with a finite auxiliary label at each child.
The node transition never reads the label at its own root. This lets a
descendant search feed its result back as a child label in one bottom-up
pass, without any bound on the number of traversed records. -/
namespace Live
open TwoScans TwoScans.Term TwoScans.Automata

/-- An annotation machine for selector p. The three equations certify
that summary is computed from leaf and node and that out reports the
annotation of the selected descendant, or failure. -/
structure Annotator (p : Sel) (X S : Type) where
  leaf : S
  node : (S × X) → (S × X) → S
  out : S → Option X
  summary : (Term → X) → Term → S
  atLeaf : ∀ f, summary f s = leaf
  atNode : ∀ f l r, summary f (app l r) =
    node (summary f l,f l) (summary f r,f r)
  correct : ∀ f t, out (summary f t) = (p t).map f

/-- One finite machine for each finite annotation type, uniform over
every assignment of annotations to subtrees. -/
def Simple (p : Sel) : Prop :=
  ∀ (X : Type) [FinStates X], ∃ (S : Type) (_ : FinStates S), Nonempty (Annotator p X S)

namespace Simple
variable {p q r : Sel}

theorem fail : Simple (fun _ => none) := by
  intro X _
  exact ⟨Unit,inferInstance,⟨⟨(),fun _ _ => (),fun _ => none,
    fun _ _ => (),fun _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl⟩⟩⟩

theorem step (side : Bool) : Simple (Live.step side) := by
  intro X _
  let : FinStates StarlingAlgebra.State := ⟨StarlingAlgebra.states,StarlingAlgebra.member⟩
  let S := StarlingAlgebra.State × Option X
  let node (a b : S × X) : S :=
    (StarlingAlgebra.mul a.1.1 b.1.1,
     if a.1.1 = 34 then some (if side then b.2 else a.2) else none)
  refine ⟨S,inferInstance,⟨⟨(0,none),node,Prod.snd,
    (fun f t => (Shield.color t,(Live.step side t).map f)),fun _ => rfl,?_,fun _ _ => rfl⟩⟩⟩
  intro f l r
  cases side <;> simp [node,Live.step,Shield.pick,Shield.color,Shield.Dark]

/-- A product construction for two selectors evaluated at the same root. -/
private theorem combine (h : Simple p) (j : Simple q)
    (op : ∀ X : Type, Option X → Option X → Option X)
    (ok : ∀ (X : Type) (f : Term → X) t, op X ((p t).map f) ((q t).map f) = (r t).map f) :
    Simple r := by
  intro X inst
  obtain ⟨A,_,⟨a⟩⟩ := h X
  obtain ⟨B,_,⟨b⟩⟩ := j X
  let node (l r : (A × B) × X) :=
    (a.node (l.1.1,l.2) (r.1.1,r.2),b.node (l.1.2,l.2) (r.1.2,r.2))
  refine ⟨A × B,inferInstance,⟨⟨(a.leaf,b.leaf),node,
    (fun z => op X (a.out z.1) (b.out z.2)),
    (fun f t => (a.summary f t,b.summary f t)),?_,?_,?_⟩⟩⟩
  · intro f
    rw [a.atLeaf,b.atLeaf]
  · intro f l r
    rw [a.atNode,b.atNode]
  · intro f t
    simp only [a.correct,b.correct,ok]

theorem alt (h : Simple p) (j : Simple q) : Simple (Flow.alt p q) := by
  apply combine h j (fun _ x y => x.orElse fun _ => y)
  intro X f t
  unfold Flow.alt
  cases p t <;> rfl

theorem guard (h : Simple p) (j : Simple q) :
    Simple (fun t => if (p t).isSome then q t else none) := by
  apply combine h j (fun _ x y => if x.isSome then y else none)
  intro X f t
  cases p t <;> rfl

/-- First annotate every potential intermediate child by the result
of q there, including its definedness. Then run p on those labels. -/
theorem seq (h : Simple p) (j : Simple q) : Simple (seqS p q) := by
  intro X inst
  obtain ⟨A,_,⟨a⟩⟩ := h (Option X)
  obtain ⟨B,_,⟨b⟩⟩ := j X
  let node (l r : (A × B) × X) :=
    (a.node (l.1.1,b.out l.1.2) (r.1.1,b.out r.1.2),b.node (l.1.2,l.2) (r.1.2,r.2))
  refine ⟨A × B,inferInstance,⟨⟨(a.leaf,b.leaf),node,
    (fun z => (a.out z.1).join),
    (fun f t => (a.summary (fun u => (q u).map f) t,b.summary f t)),?_,?_,?_⟩⟩⟩
  · intro f
    rw [a.atLeaf,b.atLeaf]
  · intro f l r
    simp only [a.atNode,b.atNode,node,b.correct]
  · intro f t
    simp only [a.correct,seqS]
    cases p t <;> rfl

private theorem feedback (shr : Shrink q) {X : Type} (f : Term → X) (t : Term) :
    ((p t).map f).orElse (fun _ =>
      ((q t).map (fun u => (Live.loop p q u).map f)).join) =
    (Live.loop p q t).map f := by
  cases e : p t with
  | some x =>
    have hit : Live.loop p q t = some x := by rw [Live.loop,e]
    rw [hit]
    rfl
  | none =>
    cases m : q t with
    | none => rw [loop_stop m,e]; rfl
    | some x => rw [loop_go e m shr]; rfl

/-- The state consists of the finish machine and a continuation machine
that reads optional *loop results* on children. No self-reference occurs
in node. The witness function is justified by the local equations. -/
theorem loop (h : Simple p) (j : Simple q) (shr : Shrink q) : Simple (Live.loop p q) := by
  intro X inst
  obtain ⟨A,_,⟨a⟩⟩ := h X
  obtain ⟨B,_,⟨b⟩⟩ := j (Option X)
  let out (z : A × B) := (a.out z.1).orElse (fun _ => (b.out z.2).join)
  let node (l r : (A × B) × X) :=
    (a.node (l.1.1,l.2) (r.1.1,r.2),b.node (l.1.2,out l.1) (r.1.2,out r.1))
  let summary (f : Term → X) (t : Term) :=
    (a.summary f t,b.summary (fun u => (Live.loop p q u).map f) t)
  have spec (f t) : out (summary f t) = (Live.loop p q t).map f := by
    simp only [out,summary,a.correct,b.correct,feedback shr]
  refine ⟨A × B,inferInstance,⟨⟨(a.leaf,b.leaf),node,out,summary,?_,?_,spec⟩⟩⟩
  · intro f
    simp only [summary,a.atLeaf,b.atLeaf]
  · intro f l r
    simp only [node,spec]
    simp only [summary,a.atNode,b.atNode]

theorem defined (h : Simple p) : Regular (fun t => (p t).isSome = true) := by
  obtain ⟨A,i,⟨a⟩⟩ := h Unit
  let alg : Fold A := ⟨a.leaf,fun l r => a.node (l,()) (r,())⟩
  have eq (t) : alg.run t = a.summary (fun _ => ()) t := by
    induction t with
    | s => exact (a.atLeaf _).symm
    | app l r ih jh =>
      rw [Fold.run,ih,jh,a.atNode]
  refine ⟨A,i,alg,(fun z => (a.out z).isSome),?_⟩
  intro t
  simp [eq,a.correct]

theorem «until» (h : Simple p) (j : Simple q) (shr : Shrink q) :
    Regular (fun t => (Live.loop p q t).isSome = true) := (loop h j shr).defined

/-- The state at a root ignores all annotations except those at proper
subterms. In particular neither annotations outside the input nor its
own annotation can influence selection. -/
private theorem footprint {X S : Type} (a : Annotator p X S) {f g : Term → X}
    (t : Term) (eq : ∀ u, Occ u t → size u < size t → f u = g u) :
    a.summary f t = a.summary g t := by
  induction t with
  | s => rw [a.atLeaf,a.atLeaf]
  | app l r ih jh =>
    have left : size l < size (app l r) := Nat.lt_add_of_pos_right (sizePos r)
    have right : size r < size (app l r) := Nat.lt_add_of_pos_left (sizePos l)
    rw [a.atNode,a.atNode,
      ih (fun u ou lt => eq u (.left ou) (lt.trans left)),
      jh (fun u ou lt => eq u (.right ou) (lt.trans right)),
      eq l (.left .here) left,eq r (.right .here) right]

theorem strict_occ (h : Simple p) {t u : Term} (hit : p t = some u) :
    Occ u t ∧ size u < size t := by
  classical
  obtain ⟨_,_,⟨a⟩⟩ := h Bool
  by_contra absent
  have eq := footprint a (f:=fun v => decide (v=u)) (g:=fun _ => false) t (by
    intro v hv lt
    exact decide_eq_false (fun e => absent (e ▸ (show Occ v t ∧ size v < size t from ⟨hv,lt⟩))))
  have out := congrArg a.out eq
  simp [a.correct,hit] at out

theorem shrink (h : Simple p) : Shrink p := fun hit => (strict_occ h hit).2

/-- A regular condition on the *selected subtree* pulls back to a
regular condition on the input. -/
theorem pullback (h : Simple p) {L : Term → Prop} (reg : Regular L) :
    Regular (fun t => ∃ u, p t = some u ∧ L u) := by
  obtain ⟨X,inst,b,test,ok⟩ := reg
  obtain ⟨A,_,⟨a⟩⟩ := h X
  let alg : Fold (X × A) := b.extend a.leaf
    (fun l r => a.node (l.2,l.1) (r.2,r.1))
  have eq (t) : alg.run t = (b.run t,a.summary b.run t) := by
    induction t with
    | s => rw [a.atLeaf]; rfl
    | app l r ih jh => rw [Fold.run,ih,jh,a.atNode,Fold.run]; rfl
  refine ⟨X × A,inferInstance,alg,(fun z => (a.out z.2).any test),?_⟩
  intro t
  rw [eq]
  simp only [a.correct]
  cases p t <;> simp [ok]

end Simple

end Live
