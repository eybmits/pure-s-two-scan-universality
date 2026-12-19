import Anchors
import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Card

/-! Unrestricted pure-S confluence, a partial-reader obstruction, and exactly
what confluence forces when a finite set of reports is persistent. -/
namespace MultiwayObstruction
open TwoScans TwoScans.Term Relation
local infixl:70 " ⋄ " => Term.app
abbrev Reach := ReflTransGen Step

/-- Parallel reduction allows an arbitrary simultaneous family of redexes,
including residual redexes nested in the operands of a contracted root. -/
inductive Parallel : Term → Term → Prop where
  | leaf : Parallel s s
  | app {a b u v} : Parallel a b → Parallel u v → Parallel (a ⋄ u) (b ⋄ v)
  | fire {x x' y y' z z'} : Parallel x x' → Parallel y y' → Parallel z z' →
      Parallel (s ⋄ x ⋄ y ⋄ z) (x' ⋄ z' ⋄ (y' ⋄ z'))

def develop : Term → Term
  | .s => s
  | .app (.app (.app .s x) y) z => develop x ⋄ develop z ⋄ (develop y ⋄ develop z)
  | .app a b => develop a ⋄ develop b

theorem Parallel.same (t : Term) : Parallel t t := by
  induction t with
  | s => exact .leaf
  | app f x hf hx => exact .app hf hx

private theorem pair_inv {x y t} (h : Parallel (s ⋄ x ⋄ y) t) :
    ∃ a b, t = s ⋄ a ⋄ b ∧ Parallel x a ∧ Parallel y b := by
  cases h with
  | app hf harg =>
    cases hf with
    | app hs hx => cases hs; exact ⟨_,_,rfl,hx,harg⟩

/-- Every parallel reduct of t develops in one further parallel step to
the same canonically defined development of t. -/
theorem Parallel.triangle {a b} (h : Parallel a b) : Parallel b (develop a) := by
  induction h with
  | leaf => exact .leaf
  | fire hx hy hz ix iy iz => exact .app (.app ix iz) (.app iy iz)
  | @app f f' r r' hf hr ihf ihr =>
    cases f with
    | s => exact .app ihf ihr
    | app g y =>
      cases g with
      | s => exact .app ihf ihr
      | app head x =>
        cases head with
        | app _ _ => exact .app ihf ihr
        | s =>
          obtain ⟨a,b,rfl,_,_⟩ := pair_inv hf
          obtain ⟨a',b',eq,ia,ib⟩ := pair_inv ihf
          change s ⋄ develop x ⋄ develop y = s ⋄ a' ⋄ b' at eq
          cases eq
          exact .fire ia ib ihr

theorem step_parallel {x y} (h : Step x y) : Parallel x y := by
  induction h with
  | root a b c => exact .fire (.same _) (.same _) (.same _)
  | left _ _ ih => exact .app ih (.same _)
  | right _ _ ih => exact .app (.same _) ih

private theorem both {a b u v} (ab : Reach a b) (uv : Reach u v) : Reach (a ⋄ u) (b ⋄ v) :=
  (ab.lift (· ⋄ u) (fun _ _ p => Step.left u p)).trans
    (uv.lift (b ⋄ ·) (fun _ _ p => Step.right b p))

theorem parallel_steps {x y} (p : Parallel x y) : Reach x y := by
  induction p with
  | leaf => exact .refl
  | app _ _ p q => exact both p q
  | fire _ _ _ x y z => exact ((both (both (both .refl x) y) z).tail (.root _ _ _))

theorem confluent {seed a b : Term} (ha : Reach seed a) (hb : Reach seed b) :
    ∃ c, Reach a c ∧ Reach b c := by
  have lift := ReflTransGen.mono (r:=Step) (p:=Parallel) (fun _ _ h => step_parallel h)
  obtain ⟨c,ac,bc⟩ := church_rosser (r:=Parallel)
    (fun x _ _ ha hb => ⟨develop x, .single ha.triangle, .single hb.triangle⟩)
    (lift seed a ha) (lift seed b hb)
  have back := reflTransGen_closed (r:=Parallel) (p:=Step) (fun _ _ h => parallel_steps h)
  exact ⟨c,back a c ac,back b c bc⟩

/-- Even a partial single-valued reader is impossible when every reachable
term admits some future observation. No fairness of a particular path is
assumed: the same continuation of the common reduct serves both branches. -/
theorem no_live_partial_decoder {X : Type*} (R : X → X → Prop)
    (seed : Term) (decode : Term → Option X) {l r : X}
    (different : ¬∃ z, R l z ∧ R r z)
    (leftShown : ∃ p, Reach seed p ∧ decode p = some l)
    (rightShown : ∃ q, Reach seed q ∧ decode q = some r)
    (sound : ∀ a b x y, Reach seed a → Reach a b →
      decode a = some x → decode b = some y → R x y)
    (live : ∀ u, Reach seed u → ∃ v y, Reach u v ∧ decode v = some y) : False := by
  obtain ⟨p,hp,dp⟩ := leftShown
  obtain ⟨q,hq,dq⟩ := rightShown
  obtain ⟨u,pu,qu⟩ := confluent hp hq
  obtain ⟨v,y,uv,dv⟩ := live u (hp.trans pu)
  exact different ⟨y,sound p v l y hp (pu.trans uv) dp dv,
    sound q v r y hq (qu.trans uv) dq dv⟩

/-- Permanent information can coexist. From any existing reduct one can
reach a common descendant containing any chosen finite collection of
individually attainable reports. This grants eventual possibility, not
exactness, fairness, or a guarantee along every path. -/
theorem finite_reports_coexist {X : Type*} [DecidableEq X] (seed : Term) (record : Term → Finset X)
    (persistent : ∀ a b, Reach seed a → Reach a b → record a ⊆ record b)
    (s : Finset X) (possible : ∀ x ∈ s, ∃ t, Reach seed t ∧ x ∈ record t)
    {u : Term} (hu : Reach seed u) : ∃ v, Reach u v ∧ s ⊆ record v := by
  induction s using Finset.induction generalizing u with
  | empty => exact ⟨u,.refl,Finset.empty_subset _⟩
  | @insert x s xs ih =>
    obtain ⟨v,uv,ss⟩ := ih (fun y hy => possible y (Finset.mem_insert_of_mem hy)) hu
    obtain ⟨w,hw,hx⟩ := possible x (Finset.mem_insert_self x s)
    obtain ⟨z,vz,wz⟩ := confluent (hu.trans uv) hw
    exact ⟨z,uv.trans vz, Finset.insert_subset (persistent w z hw wz hx)
      (ss.trans (persistent v z (hu.trans uv) vz))⟩

/-- A fixed cap on the number of stored reports is incompatible with more
than that many distinct permanently recordable histories. -/
theorem no_uniform_width {X : Type*} [DecidableEq X] (seed : Term) (record : Term → Finset X)
    (persistent : ∀ a b, Reach seed a → Reach a b → record a ⊆ record b)
    (K : Nat) (cap : ∀ t, Reach seed t → (record t).card ≤ K)
    (s : Finset X) (many : K < s.card)
    (possible : ∀ x ∈ s, ∃ t, Reach seed t ∧ x ∈ record t) : False := by
  obtain ⟨t,ht,hs⟩ := finite_reports_coexist seed record persistent s possible (u:=seed) .refl
  exact (Nat.not_lt_of_ge (Nat.le_trans (Finset.card_le_card hs) (cap t ht))) many

/-! Quotient of a concrete nondeterministic tape machine: initial state
offers two instructions which preserve the scanned symbol and both move
right from the blank tape. Their distinct destination states both halt.
The tape at each of the three reachable control states is fixed. -/
inductive ForkState where | start | left | right deriving DecidableEq

inductive ForkStep : ForkState → ForkState → Prop where
  | left : ForkStep .start .left
  | right : ForkStep .start .right

private theorem terminal_fixed {q v : ForkState} (terminal : q ≠ .start)
    (path : ReflTransGen ForkStep q v) : v = q := by
  induction path with
  | refl => rfl
  | tail _ edge ih => cases ih; cases edge <;> contradiction

/-- An explicit three-configuration counterexample to faithful decoding by
any total function on the full cone; the closure permits arbitrary stutter. -/
theorem no_total_fork (seed : Term) (decode : Term → ForkState)
    (sound : ∀ a b, Reach seed a → Reach a b → ReflTransGen ForkStep (decode a) (decode b))
    (complete : ∀ x, ReflTransGen ForkStep .start x → ∃ t, Reach seed t ∧ decode t = x) :
    False := by
  obtain ⟨l,hl,dl⟩ := complete _ (.single ForkStep.left)
  obtain ⟨r,hr,dr⟩ := complete _ (.single ForkStep.right)
  obtain ⟨u,lu,ru⟩ := confluent hl hr
  have lhs := sound l u hl lu
  have rhs := sound r u hr ru
  rw [dl] at lhs
  rw [dr] at rhs
  have impossible : ForkState.left = .right :=
    (terminal_fixed (by decide : ForkState.left ≠ .start) lhs).symm.trans
      (terminal_fixed (by decide : ForkState.right ≠ .start) rhs)
  cases impossible

end MultiwayObstruction
#print axioms MultiwayObstruction.confluent
#print axioms MultiwayObstruction.no_total_fork
#print axioms MultiwayObstruction.no_live_partial_decoder
#print axioms MultiwayObstruction.finite_reports_coexist
#print axioms MultiwayObstruction.no_uniform_width
