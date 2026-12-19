import ShieldCore

/-! Simultaneous disjoint contractions. Both innermost and outermost
selection preserve guarded forks and take every forced transition. -/
namespace Shield
open TwoScans TwoScans.Term TwoScans.Frames
open MultiwayObstruction (Reach)

structure Sweep where
  run : Term → Term
  steps : ∀ t, Reach t (run t)
  only : ∀ {a b}, Only a b → run a = b
  both : ∀ {l r}, Dark l → run (app l r) = app (run l) (run r)

/-- At an application, a sweep either contracts the root or recurs in
both children. An available root may be skipped only if a child can step. -/
private structure Selection (f : Term → Term) : Prop where
  leaf : f s = s
  node : ∀ l r,
    (∃ u, root l r = some u ∧ f (app l r) = u) ∨
    (f (app l r) = app (f l) (f r) ∧
      (nf l = true → nf r = true → root l r = none))

private theorem Selection.steps {f} (h : Selection f) (t : Term) : Reach t (f t) := by
  induction t with
  | s => rw [h.leaf]
  | app l r ih jh =>
    rcases h.node l r with ⟨u,hu,eq⟩|⟨eq,_⟩
    · rw [eq]
      exact .single (root_sound hu)
    · rw [eq]
      exact MultiwayCuts.pair_reach ih jh

private theorem Selection.both {f} (h : Selection f) {l r} (dark : Dark l) :
    f (app l r) = app (f l) (f r) := by
  rcases h.node l r with ⟨u,hu,_⟩|⟨eq,_⟩
  · unfold root at hu
    split at hu
    · exact (StarlingAlgebra.two_short _ _ dark).elim
    · contradiction
  · exact eq

/-- If every possible contraction returns the same tree, every finite
sequence does too. No assumption about absence of self-loops is needed. -/
private theorem stuck {a b} (same : ∀ u, Step a u → u = a) (ab : Reach a b) : b = a := by
  induction ab with
  | refl => rfl
  | tail _ step ih => exact same _ (ih ▸ step)

private theorem active {l r b} (h : Only (app l r) b)
    (skip : nf l = true → nf r = true → root l r = none) :
    (∃ u, Step l u) ∨ (∃ v, Step r v) := by
  by_contra absent
  have nl : nf l = true := (nf_iff_normal l).mpr fun u k => absent (.inl ⟨u,k⟩)
  have nr : nf r = true := (nf_iff_normal r).mpr fun v k => absent (.inr ⟨v,k⟩)
  exact fixed_step (by simp [nf,skip nl nr,nl,nr]) h.1

private theorem Selection.only {f} (sel : Selection f) {a b} (h : Only a b) : f a = b := by
  induction a generalizing b with
  | s => cases h.1
  | app l r ih jh =>
    rcases sel.node l r with ⟨u,hu,eq⟩|⟨eq,skip⟩
    · exact eq.trans (h.2 _ (root_sound hu))
    rw [eq]
    rcases active h skip with ⟨u,hu⟩|⟨v,hv⟩
    · have e := h.2 _ (.left r hu)
      have left : f l = u :=
        ih ⟨hu,fun _ k => (Term.app.inj ((h.2 _ (.left r k)).trans e.symm)).1⟩
      have right : f r = r :=
        stuck (fun _ k => (Term.app.inj ((h.2 _ (.right l k)).trans e.symm)).2) (sel.steps r)
      rw [left,right,e]
    · have e := h.2 _ (.right l hv)
      have left : f l = l :=
        stuck (fun _ k => (Term.app.inj ((h.2 _ (.left r k)).trans e.symm)).1) (sel.steps l)
      have right : f r = v :=
        jh ⟨hv,fun _ k => (Term.app.inj ((h.2 _ (.right l k)).trans e.symm)).2⟩
      rw [left,right,e]

private theorem innerSelection : Selection pi := by
  refine ⟨rfl,?_⟩
  intro l r
  rw [pi]
  split
  · next both =>
      obtain ⟨nl,nr⟩ := Bool.and_eq_true _ _ |>.mp both
      cases h : root l r with
      | none => exact .inr ⟨by simp [fixed nl,fixed nr],fun _ _ => rfl⟩
      | some u => exact .inl ⟨u,rfl,rfl⟩
  · next inactive =>
      exact .inr ⟨rfl,fun nl nr => (inactive (by simp [nl,nr])).elim⟩

/-- Maximal parallel innermost selection. -/
def inner : Sweep := ⟨pi,innerSelection.steps,innerSelection.only,innerSelection.both⟩

/-- A root contraction blocks descent into either operand. With no
root contraction the two operands are treated independently. -/
def outerRound : Term → Term
  | s => s
  | app l r =>
    match root l r with
    | some u => u
    | none => app (outerRound l) (outerRound r)

private theorem outerSelection : Selection outerRound := by
  refine ⟨rfl,?_⟩
  intro l r
  rw [outerRound]
  cases root l r with
  | none => exact .inr ⟨rfl,fun _ _ => rfl⟩
  | some u => exact .inl ⟨u,rfl,rfl⟩

/-- Maximal parallel outermost selection. -/
def outer : Sweep := ⟨outerRound,outerSelection.steps,outerSelection.only,outerSelection.both⟩

/-- The two concrete schedules disagree even on a tree with two nested
redexes. This witness does not use any compiler-specific assumptions. -/
theorem schedules_differ : ∃ t, inner.run t ≠ outer.run t := by
  let f := app (app s s) s
  exact ⟨app f (app f s),by decide⟩


end Shield
