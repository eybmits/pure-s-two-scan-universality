import WordCompiler

/-! Regular inverse images of the output function. Even though a word
can be arbitrarily long, asking any fixed regular question about it on
one snapshot only requires a finite tree automaton. -/
namespace Live.Reader
open TwoScans TwoScans.Term TwoScans.Automata
variable {I Q B : Type} (m : Machine I Q) (δ : B → Bool → B) (b : B)

private def finish (δ : B → Bool → B) (e : Option Bool) (x : B) :=
  match e with
  | none => x
  | some d => δ x d

private def post (δ : B → Bool → B) (b : B) (w : Word) := w.reverse.foldl δ b

private theorem update (e : Option Bool) (xs : Word) :
    post δ b (push e xs) = finish δ e (post δ b xs) := by
  cases e <;> simp [post,push,finish,List.foldl_append]

private def machineFold : Fold (Q × (I → Option B)) :=
  m.label.extend
    (fun i => match m.table i m.label.leaf with
      | .stop => some b
      | _ => none)
    (fun l r i =>
      match m.table i (m.label.fork l.1 r.1) with
      | .stop => some b
      | .fail => none
      | .move false j e => (l.2 j).map (finish δ e)
      | .move true j e => (r.2 j).map (finish δ e))

private theorem summary (t : Term) (i : I) :
    ((machineFold m δ b).run t).2 i =
      (scan m.table (mark m.label t).1 i).1.map (post δ b) := by
  have first (u) : ((machineFold m δ b).run u).1 = m.label.run u := Fold.extend_base ..
  induction t generalizing i with
  | s =>
    simp only [machineFold,Fold.run,Fold.extend,scan,mark]
    cases m.table i m.label.leaf <;> rfl
  | app l r ih jh =>
    rw [Fold.run]
    let f := machineFold m δ b
    change (match m.table i (m.label.fork (f.run l).1 (f.run r).1) with
      | .stop => some b
      | .fail => none
      | .move false j e => ((f.run l).2 j).map (finish δ e)
      | .move true j e => ((f.run r).2 j).map (finish δ e)) = _
    simp only [f,first,ih,jh,mark,scan,(marked m.label l).1,(marked m.label r).1]
    generalize m.table i _ = a
    cases a with
    | move d j e =>
      cases d <;> simp [issue,Option.map_map,Function.comp_def,update]
    | _ => rfl

theorem regular_inverse [FinStates I] [FinStates Q] [FinStates B] (accept : B → Bool) :
    Regular (fun t => ∃ w, (m.run t).1 = some w ∧ accept (w.foldl δ b) = true) := by
  classical
  refine ⟨Q × (I → Option B),inferInstance,machineFold m δ b,
    fun z => (z.2 m.initial).any accept,?_⟩
  intro t
  simp only [summary]
  simp only [Machine.run]
  cases (scan m.table (mark m.label t).1 m.initial).1 <;> simp [post]

theorem regular_domain [FinStates I] [FinStates Q] :
    Regular (fun t => (m.run t).1.isSome = true) := by
  simpa [Option.isSome_iff_exists] using regular_inverse m (fun u _ => u) () (fun _ => true)
end Live.Reader
