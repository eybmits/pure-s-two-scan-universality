import MultiwayChain
import StarlingAlgebra

/- The algebra is used only to recognize a protected application and to prove
that no enclosing contraction can cross it. The terms use S alone. -/
namespace Shield
open TwoScans TwoScans.Term TwoScans.Frames DirectS
open MultiwayObstruction (Reach)
open DirectMemory MultiwayFork
local infixl:70 " ⋄ " => Term.app
open StarlingAlgebra (State mul)
def color : Term → State
  | .s => 0
  | .app a b => mul (color a) (color b)
def Dark (d : Term) := color d = 34

theorem kept {x y} (h : Step x y) : color x = color y := by
  induction h with
  | root => exact StarlingAlgebra.model .. 
  | left _ _ ih | right _ _ ih => simp only [color,ih]

variable {e t u p f g h x y z d j : Term}
theorem Dark.after (a : Dark d) (r : Step d u) : Dark u := (kept r).symm.trans a
theorem Dark.push (a : Dark d) (t : Term) : Dark (d ⋄ t) := by
  unfold Dark at *
  rw [color,a]
  cases color t <;> rfl

theorem Dark.split (a : Dark d) (r : Step (d ⋄ x) t) :
    (∃ d', t = d' ⋄ x ∧ Step d d') ∨ (∃ x', t = d ⋄ x' ∧ Step x x') := by
  cases r with
  | root => exact (StarlingAlgebra.two_short _ _ a).elim
  | left _ k => exact .inl ⟨_,rfl,k⟩
  | right _ k => exact .inr ⟨_,rfl,k⟩


theorem pair_move {a b d} (r : Step (pair a b) d) :
    (∃ a', d = pair a' b ∧ Step a a') ∨ (∃ b', d = pair a b' ∧ Step b b') := by
  cases r with
  | left _ k => cases k with
    | left _ j => cases j
    | right _ j => exact .inl ⟨_,rfl,j⟩
  | right _ k => exact .inr ⟨_,rfl,k⟩


theorem fixed_step (a : nf t = true) (b : Step t u) : False := (nf_iff_normal _).mp a _ b

def Hot (d : Term) := ∀ x, Dark (d ⋄ x)
theorem pair_cold (a b) : ¬ Dark (pair a b) := StarlingAlgebra.two_short _ _
theorem hot_pair {a} (h : Hot a) (b) : Hot (pair a b) := by
  intro x
  exact (kept (Step.root a b x)).trans ((h x).push (b ⋄ x))

def lock := pair (pair (pair (pair s s) s) s) s
@[simp] theorem nf_lock : nf lock = true := by simp [lock]
theorem hot_lock : Hot lock := by
  intro x
  exact StarlingAlgebra.blocks (color x)

def cap := pair lock s
def cellG (u : Term) := pair (s ⋄ cap) (s ⋄ u)
def label (k : Term) := pair lock (s ⋄ k)
def descG (k a : Term) := pair (label k) a
def envG (u v : Term) := pair v (pair v (pair u (cellG v)))
def maker := pair (pair A (s ⋄ (s ⋄ cap))) (s ⋄ (s ⋄ cap))
def put (k : Term) := feed (s ⋄ label k) (feed s maker)

@[simp] theorem nf_cap : nf cap = true := by simp [cap]
@[simp] theorem nf_cellG (u) : nf (cellG u) = nf u := by simp [cellG]
@[simp] theorem nf_label (k) : nf (label k) = nf k := by simp [label]
@[simp] theorem nf_descG (k a) : nf (descG k a) = (nf k && nf a) := by simp [descG]
@[simp] theorem nf_envG (u v) : nf (envG u v) = (nf u && nf v) := by
  simp [envG]
@[simp] theorem nf_maker : nf maker = true := by simp [maker]
@[simp] theorem nf_put (k) : nf (put k) = nf k := by simp [put]

def w1 (x : Term) := pair A (s ⋄ (s ⋄ cap)) ⋄ x
def w2 (x : Term) := (A ⋄ x) ⋄ ((s ⋄ (s ⋄ cap)) ⋄ x)
def w3 (x : Term) := let n := (s ⋄ (s ⋄ cap)) ⋄ x; pair n (x ⋄ n)
theorem m1 (x) : Step (maker ⋄ x) (w1 x ⋄ ((s ⋄ (s ⋄ cap)) ⋄ x)) := .root ..
theorem m2 (x) : Step (w1 x) (w2 x) := .root ..
theorem m3 (x) : Step (w2 x) (w3 x) := .root ..
theorem m4 (x) : let n := (s ⋄ (s ⋄ cap)) ⋄ x
                 Step (w3 x ⋄ n) ((n ⋄ n) ⋄ ((x ⋄ n) ⋄ n)) := .root ..

theorem hot_cap : Hot cap := hot_pair hot_lock _
theorem hot_cell (u) : Hot (cellG u) := by
  intro x
  exact (kept (Step.root ..)).trans ((kept (Step.root ..)).trans ((hot_cap _).push _))
theorem hot_label (k) : Hot (label k) := hot_pair hot_lock _
theorem hot_desc (k a) : Hot (descG k a) := hot_pair (hot_label _) _
theorem hot_maker : Hot maker := by
  intro x
  let n := (s ⋄ (s ⋄ cap)) ⋄ x
  have hn : Hot n := by
    intro z
    exact (kept (Step.root ..)).trans ((kept (Step.root ..)).trans ((hot_cap _).push _))
  exact (kept (m1 x)).trans ((kept (.left n (m2 x))).trans
    ((kept (.left n (m3 x))).trans ((kept (m4 x)).trans ((hn n).push _))))
theorem hot_feed {k} (hk : Hot k) (a) : Hot (feed a k) := by
  intro x
  exact (kept (Step.root ..)).trans ((kept (Step.root ..)).trans ((hk _).push _))
theorem hot_put (k) : Hot (put k) := hot_feed (hot_feed hot_maker _) _

theorem Dark.future (a : Dark d) (r : Reach d u) : Dark u := by
  induction r with | refl => exact a | tail _ h ih => exact ih.after h

theorem Dark.cone (a : Dark d) (r : Reach (d ⋄ x) t) :
    ∃ b c, t = b ⋄ c ∧ Reach d b ∧ Reach x c := by
  induction r with
  | refl => exact ⟨_,_,rfl,.refl,.refl⟩
  | tail _ st ih =>
    obtain ⟨l,r,rfl,ll,rr⟩ := ih
    rcases (a.future ll).split st with ⟨_,rfl,s1⟩ | ⟨_,rfl,s1⟩
    · exact ⟨_,_,rfl,ll.tail s1,rr⟩
    · exact ⟨_,_,rfl,ll,rr.tail s1⟩

/-- A forced prefix consists of unique contractions with a non-dark left child. -/
def Cold (t : Term) := ∀ a b, t = a ⋄ b → ¬Dark a
def Only (a b : Term) := Step a b ∧ ∀ t, Step a t → t = b
theorem unique_root {a b c} (ha : nf a = true) (hb : nf b = true) (hc : nf c = true) :
    Only (pair a b ⋄ c) ((a ⋄ c) ⋄ (b ⋄ c)) := by
  refine ⟨.root ..,?_⟩
  intro t h
  cases h with
  | root => rfl
  | left _ p => exact (fixed_step (by simp [ha,hb]) p).elim
  | right _ p => exact (fixed_step hc p).elim

theorem Only.left {a b} (r : Only a b) (redex : ∃ f g z, a = pair f g ⋄ z) (hx : nf x = true) :
    Only (a ⋄ x) (b ⋄ x) := by
  obtain ⟨f,g,z,rfl⟩ := redex
  refine ⟨.left _ r.1,?_⟩
  intro t h
  cases h with
  | left _ p => rw [r.2 _ p]
  | right _ p => exact (fixed_step hx p).elim


inductive Forced : Term → Term → Prop
  | endAt {a : Term} : Forced a a
  | more {a b c : Term} : Cold a → Only a b → Forced b c → Forced a c

theorem cold_pair (a b c) : Cold (pair a b ⋄ c) := by
  rintro _ _ eq
  cases eq
  exact pair_cold _ _
end Shield
