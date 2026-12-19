import WordParser

/-! A finite-control tree-to-word transducer. A bottom-up fold labels
the tree once. The second pass follows one path, visiting at most one
child per step and issuing at most one bit per visit. -/
namespace Live.Reader
open TwoScans TwoScans.Term TwoScans.Automata Live.Downward

inductive Cmd (I : Type) where
  | fail
  | stop
  | move (side : Bool) (state : I) (bit : Option Bool)

variable {I Q : Type}

def push (b : Option Bool) (xs : Word) : Word :=
  match b with
  | none => xs
  | some d => d::xs

def Means (S : I → Term → Word → Prop) (t : Term) (w : Word) : Cmd I → Prop
  | .fail => False
  | .stop => w = []
  | .move d i b => match t with
    | s => False
    | app l r => ∃ xs, w = push b xs ∧ S i (Shield.pick d l r) xs

structure Machine (I Q : Type) where
  label : Fold Q
  table : I → Q → Cmd I
  initial : I

inductive Tree (Q : Type) where
  | tip (q : Q)
  | fork (q : Q) (l r : Tree Q)

def Tree.root : Tree Q → Q
  | .tip q | .fork q _ _ => q

def mark (a : Fold Q) : Term → Tree Q × Nat
  | s => (.tip a.leaf,1)
  | app l r =>
    let x := mark a l
    let y := mark a r
    (.fork (a.fork x.1.root y.1.root) x.1 y.1,x.2+y.2+1)

theorem marked (a : Fold Q) (t : Term) :
    (mark a t).1.root = a.run t ∧ (mark a t).2 + 1 = 2 * size t := by
  induction t with
  | s => exact ⟨rfl,rfl⟩
  | app l r ih jh =>
    constructor
    · change a.fork (mark a l).1.root (mark a r).1.root = a.fork (a.run l) (a.run r)
      rw [ih.1,jh.1]
    · change (mark a l).2 + (mark a r).2 + 1 + 1 = 2 * (size l + size r)
      omega
abbrev Result := Option Word × Nat
def issue (b : Option Bool) (v : Result) : Result :=
  (v.1.map (push b),v.2+1)

def scan (δ : I → Q → Cmd I) : Tree Q → I → Result
  | .tip q,i => match δ i q with
    | .stop => (some [],1)
    | _ => (none,1)
  | .fork q l r,i => match δ i q with
    | .fail => (none,1)
    | .stop => (some [],1)
    | .move false j b => issue b (scan δ l j)
    | .move true j b => issue b (scan δ r j)

def Machine.run (m : Machine I Q) (t : Term) : Result :=
  let z := mark m.label t
  let v := scan m.table z.1 m.initial
  (v.1.map List.reverse, z.2 + v.2 + (v.1.getD []).length)

def Fits (v : Result) (n : Nat) :=
  v.2 ≤ n ∧ (v.1.getD []).length < v.2

private theorem larger {v : Result} {n m : Nat} (h : Fits v n) (lt : n < m) (b : Option Bool) :
    Fits (issue b v) m := by
  rcases v with ⟨_|w,c⟩ <;> cases b <;> simp [Fits,issue,push] at * <;> omega

theorem scan_bound (m : Machine I Q) (t : Term) (i : I) :
    Fits (scan m.table (mark m.label t).1 i) (size t) := by
  induction t generalizing i with
  | s =>
    simp only [mark,scan,size]
    cases m.table i m.label.leaf <;> simp [Fits]
  | app l r ih jh =>
    have pl := sizePos l
    have pr := sizePos r
    simp only [mark,scan,size]
    generalize m.table i _ = a
    cases a with
    | move d j b =>
      cases d
      · exact larger (ih j) (by omega) b
      · exact larger (jh j) (by omega) b
    | _ => simp [Fits]; omega

/-- Count a table visit per node, a command per scan position, and
a final reversal step per bit. A move can emit at most one bit. -/
theorem linear (m : Machine I Q) (t : Term) : (m.run t).2 + 2 ≤ 4 * size t := by
  have a := (marked m.label t).2
  obtain ⟨b,c⟩ := scan_bound m t m.initial
  simp only [Machine.run]
  omega

theorem scan_correct (m : Machine I Q) (S : I → Term → Word → Prop)
    (specification : ∀ i t w, S i t w ↔ Means S t w (m.table i (m.label.run t)))
    (t : Term) (i : I) (w : Word) :
    (scan m.table (mark m.label t).1 i).1 = some w ↔ S i t w := by
  induction t generalizing i w with
  | s =>
    rw [specification]
    simp only [mark,scan,Fold.run]
    cases m.table i m.label.leaf <;> simp [Means,eq_comm]
  | app l r ih jh =>
    rw [specification]
    simp only [mark,scan,(marked m.label l).1,(marked m.label r).1,Fold.run]
    generalize m.table i _ = a
    cases a with
    | move d j b =>
      cases d <;> simp only [issue,Means,Shield.pick,Option.map_eq_some_iff,
        Bool.false_eq_true,↓reduceIte,ih,jh] <;> simp [and_comm,eq_comm]
    | _ => simp [Means,eq_comm]

/-- Simultaneous finite lookahead by a product of the finitely many
state-specific folds. -/
theorem simultaneous {X : Type} [FinStates I] (f : I → Term → X)
    (h : ∀ i, Local (f i)) :
    ∃ (Q : Type) (_ : FinStates Q) (a : Fold Q) (o : I → Q → X),
      ∀ i t, o i (a.run t) = f i t := by
  classical
  have aux (L : List I) :
      ∃ (Q : Type) (_ : FinStates Q) (a : Fold Q) (o : I → Q → X),
        ∀ i ∈ L, ∀ t, o i (a.run t) = f i t := by
    induction L with
    | nil => exact ⟨Unit,inferInstance,⟨(),fun _ _ => ()⟩,fun i _ => f i s,by simp⟩
    | cons i l ih =>
      obtain ⟨A,u,a,x,r⟩ := h i
      obtain ⟨B,v,b,y,k⟩ := ih
      refine ⟨A × B,inferInstance,a.zip b,fun j z => if j=i then x z.1 else y j z.2,?_⟩
      intro j hj t
      by_cases e : j = i
      · subst j; simp [Fold.zip_run,r]
      · simp [Fold.zip_run,e,k j ((List.mem_cons.mp hj).resolve_left e)]
  obtain ⟨Q,u,a,x,r⟩ := aux FinStates.enum
  exact ⟨Q,u,a,x,fun i => r i (FinStates.covers i)⟩

end Live.Reader
