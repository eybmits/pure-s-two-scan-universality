import FlexibleUniversal

/-! Non-vacuity on each individual input, including nonhalting computations.
A finite word read by physical depth suffices to realize arbitrarily many
different trajectories. Beyond its end the traversal uses the old default. -/
namespace DepthS.Flexible
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory Branch
local infixl:70 " ⋄ " => Term.app

def schedule (w : List Bool) : Policy := fun a => w[a.length]?.getD false

variable {N p q n k : Nat} {ρ : Policy} {X : Type} {M : Protocol N X}
  {t u v l r : Term} {h : X} {w : List Bool}

theorem cons_below (b c : Bool) (w : List Bool) :
    below (schedule (b::w)) c=schedule w := by
  funext a
  simp [below,schedule]

/-- Each child run is recoverable from the parent trajectory under the
chosen policy. No information about the run is fed to the traversal. -/
def Lifts (M : Protocol N X) (p : Nat) (t : Term) (q : Nat) (u : Term)
    (f : List Bool → List Bool) : Prop :=
  (∀ w, Focus M q (schedule w) u → Focus M p (schedule (f w)) t) ∧
  ∀ a b, Focus M q (schedule a) u → Focus M q (schedule b) u →
    orbit N p (schedule (f a)) t=orbit N p (schedule (f b)) t →
    orbit N q (schedule a) u=orbit N q (schedule b) u

variable {g f : List Bool → List Bool}

theorem Lifts.comp (a : Lifts M p t q u f) (b : Lifts M q u n v g) :
    Lifts M p t n v (f ∘ g) :=
  ⟨fun _ h => a.1 _ (b.1 _ h),fun _ _ i j eq =>
    b.2 _ _ i j (a.2 _ _ (b.1 _ i) (b.1 _ j) eq)⟩

theorem Lifts.forced (a : Forced N p t u) : Lifts M p t p u id := by
  refine ⟨fun _ h => .hop a h,fun _ _ _ _ eq => ?_⟩
  funext i
  have e := congrFun eq (i+1)
  simp only [orbit,id,Function.iterate_succ_apply,fixed a,Option.getD_some] at e
  exact e

theorem Lifts.shift (a : p % period N=q % period N) : Lifts M p t q t id := by
  refine ⟨fun _ h => .shift a h,fun _ _ _ _ eq => ?_⟩
  unfold orbit at *
  simpa only [phase a,id] using eq

theorem orbit_l (ok : M.Simulates) (a : Focus M (p+1) (below ρ false) l)
    (j : side N p ρ=false ∨ nf r=true) (i : Nat) :
    orbit N p ρ (l ⋄ r) i=orbit N (p+1) (below ρ false) l i ⋄ r := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨_,e,_,_⟩ := (orbit_step ok a i).1.step ok
    have d := left_pick j e
    unfold orbit at *
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,d,e]
    rfl

theorem orbit_r (ok : M.Simulates) (a : Focus M (p+1) (below ρ true) r)
    (j : side N p ρ=true ∨ nf l=true) (i : Nat) :
    orbit N p ρ (l ⋄ r) i=l ⋄ orbit N (p+1) (below ρ true) r i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨_,e,_,_⟩ := (orbit_step ok a i).1.step ok
    have d := right_pick j e
    unfold orbit at *
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,d,e]
    rfl

theorem Lifts.left (ok : M.Simulates)
    (j : ∀ w, side N p (schedule (false::w))=false ∨ nf r=true)
    (g : ∀ w, Focus M (p+1) (below (schedule (false::w)) false) l →
      Focus M p (schedule (false::w)) (l ⋄ r)) :
    Lifts M p (l ⋄ r) (p+1) l (false :: ·) := by
  refine ⟨fun w h => g w (by rwa [cons_below]),fun a b ha hb eq => ?_⟩
  funext i
  have e := congrFun eq i
  rw [orbit_l ok (by rwa [cons_below]) (j a),orbit_l ok (by rwa [cons_below]) (j b),
      cons_below,cons_below] at e
  exact (Term.app.inj e).1

theorem Lifts.right (ok : M.Simulates)
    (j : ∀ w, side N p (schedule (true::w))=true ∨ nf l=true)
    (g : ∀ w, Focus M (p+1) (below (schedule (true::w)) true) r →
      Focus M p (schedule (true::w)) (l ⋄ r)) :
    Lifts M p (l ⋄ r) (p+1) r (true :: ·) := by
  refine ⟨fun w h => g w (by rwa [cons_below]),fun a b ha hb eq => ?_⟩
  funext i
  have e := congrFun eq i
  rw [orbit_r ok (by rwa [cons_below]) (j a),orbit_r ok (by rwa [cons_below]) (j b),
      cons_below,cons_below] at e
  exact (Term.app.inj e).2

theorem via_lifts (ok : M.Simulates) (path : Via N p t q u n) :
    ∃ f, Lifts M p t q u f := by
  unfold Via at path
  generalize hw : ([] : List Event) = w at path
  induction path with
  | done => exact ⟨id,fun _ h => h,fun _ _ _ _ e => e⟩
  | hop a _ _ ih =>
    obtain ⟨_,g⟩ := ih hw
    exact ⟨_,(Lifts.forced a).comp g⟩
  | left j _ _ ih =>
    obtain ⟨_,g⟩ := ih hw
    exact ⟨_,(Lifts.left ok (fun _ => sideL _ j) (fun _ => .left j)).comp g⟩
  | right j _ _ _ ih =>
    obtain ⟨_,g⟩ := ih hw
    exact ⟨_,(Lifts.right ok (fun _ => sideR _ j) (fun _ => .right j)).comp g⟩
  | commit => contradiction
  | reset eq _ ih =>
    obtain ⟨_,g⟩ := ih hw
    exact ⟨_,(Lifts.shift eq).comp g⟩

def Many (M : Protocol N X) (p : Nat) (t : Term) (k : Nat) : Prop :=
  ∃ f : (Fin k → Bool) → List Bool,
    (∀ i, Focus M p (schedule (f i)) t) ∧
    Function.Injective (fun i => orbit N p (schedule (f i)) t)

theorem Lifts.many (a : Lifts M p t q u f) (b : Many M q u k) : Many M p t k := by
  obtain ⟨g,i,j⟩ := b
  exact ⟨f ∘ g,fun _ => a.1 _ (i _),fun _ _ e => j (a.2 _ _ (i _) (i _) e)⟩

theorem fanout (ok : M.Simulates) (h : X) (b : Bool)
    (a : Many M 1 (M.fork (M.next h b)) k) : Many M 2 (M.fresh h b) k := by
  obtain ⟨_,path⟩ := ok h b
  obtain ⟨_,lift⟩ := via_lifts ok path
  have g : Lifts M 2 (M.stamp h b ⋄ (M.body h b ⋄ M.arg h)) 3 (M.body h b ⋄ M.arg h)
      (true :: ·) :=
    Lifts.right ok (fun _ => sideR _ (.inl (at_two _))) (fun _ => .right (.inl (at_two _)))
  exact (Lifts.forced (commitMove M h b)).many (g.many (lift.many a))

theorem fork_lifts (ok : M.Simulates) (h : X) (b : Bool) :
    Lifts M 1 (M.fork h) 2 (M.fresh h b) (b :: ·) := by
  cases b
  · exact Lifts.left ok (fun _ => .inl (at_one _ _)) (fun _ => .choseL rfl (arm M h true))
  · exact Lifts.right ok (fun _ => .inl (at_one _ _)) (fun _ => .choseR rfl (arm M h false))

theorem diverge (M : Protocol N X) (h : X) (a b : List Bool) :
    orbit N 1 (schedule (false::a)) (M.fork h) ≠ orbit N 1 (schedule (true::b)) (M.fork h) := by
  have l := left_pick (r:=M.fresh h true) (ρ:=schedule (false::a)) (.inl (at_one _ _))
    (fixed (commitMove M h false) _)
  have r := right_pick (l:=M.fresh h false) (ρ:=schedule (true::b)) (.inl (at_one _ _))
    (fixed (commitMove M h true) _)
  intro e
  have g := congrFun e 1
  simp only [orbit,Function.iterate_one,Protocol.fork,l,r,Option.getD_some] at g
  exact different (commitMove M h false).2.1 (Term.app.inj g).1.symm

theorem many (ok : M.Simulates) (h : X) (k : Nat) : Many M 1 (M.fork h) k := by
  induction k generalizing h with
  | zero =>
    exact ⟨fun _ => [],fun _ => .fork _ _,fun _ _ _ => Subsingleton.elim _ _⟩
  | succ k ih =>
    choose f a b using fun d => fanout ok h d (ih _)
    let rest (i : Fin (k+1) → Bool) : Fin k → Bool := fun x => i x.succ
    let mask (i : Fin (k+1) → Bool) := i 0 :: f (i 0) (rest i)
    refine ⟨mask,fun i => (fork_lifts ok h (i 0)).1 _ (a _ _),?_⟩
    intro i j e
    change orbit N 1 (schedule (i 0 :: f (i 0) (rest i))) (M.fork h) =
      orbit N 1 (schedule (j 0 :: f (j 0) (rest j))) (M.fork h) at e
    have d : i 0=j 0 := by
      cases hi : i 0 <;> cases hj : j 0 <;> first | rfl | rw [hi,hj] at e
      · exact (diverge M h _ _ e).elim
      · exact (diverge M h _ _ e.symm).elim
    rw [d] at e
    have s : rest i=rest j :=
      b _ ((fork_lifts ok h (j 0)).2 _ _ (a _ _) (a _ _) e)
    funext x
    exact Fin.cases d (fun y => congrFun s y) x

theorem distinct {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] (m : Machine₂ Q Γ)
    (x : Tape Q Γ) (k : Nat) :
    ∃ f : (Fin k → Bool) → List Bool,
      Function.Injective (fun i => orbit m.slots 0 (schedule (f i)) (m.seed x)) := by
  obtain ⟨_,e⟩ := m.compiler.fork_call (Branch.initial x)
  obtain ⟨_,a⟩ := via_lifts m.compiler.simulates ((m.compiler.board.start x).comp e)
  obtain ⟨f,_,j⟩ := a.many (many m.compiler.simulates _ k)
  exact ⟨f,j⟩

/-- On each fixed seed, even depth-only schedules that revert to the old
order after a finite cutoff yield at least 2^k distinct trajectories for
every k. This makes no claim that the periods shrink. -/
theorem variation (p x : Word) (k : Nat) :
    ∃ f : (Fin k → Bool) → List Bool,
      Function.Injective (fun i => orbit 162 0 (schedule (f i)) (seed p x)) := by
  rw [←slots]
  exact distinct (twin Interpreter.machine) (Interpreter.Explicit.initial p x) k

end DepthS.Flexible
