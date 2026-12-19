import ExactMultiway
/-! Contracting an S-redex at the same address on two inputs. The guard keeps
an inert token inert even when the labelled item is used as a function. -/
namespace Shield.Blind
open TwoScans TwoScans.Term TwoScans.Frames
open DirectMemory MultiwayFork DirectS
open DirectMemory.Compiled (marker markerNat)
open MultiwayObstruction (Reach)
local infixl:70 " ⋄ " => Term.app
variable {a b c d t u v w l r x y : Term} {p : List Bool}


inductive At : List Bool → Term → Term → Prop where
  | root (x y z) : At [] (pair x y ⋄ z) ((x ⋄ z) ⋄ (y ⋄ z))
  | left {l l' p} (r) : At p l l' → At (false::p) (l ⋄ r) (l' ⋄ r)
  | right {r r' p} (l) : At p r r' → At (true::p) (l ⋄ r) (l ⋄ r')

theorem At.step (e : At p t u) : Step t u := by
  induction e with
  | root => exact .root ..
  | left _ _ i => exact .left _ i
  | right _ _ i => exact .right _ i

theorem locate (e : Step t u) : ∃ p, At p t u := by
  induction e with
  | root => exact ⟨_,.root ..⟩
  | left _ _ i => obtain ⟨_,k⟩ := i; exact ⟨_,.left _ k⟩
  | right _ _ i => obtain ⟨_,k⟩ := i; exact ⟨_,.right _ k⟩

inductive Link (a b : Term) : Term → Term → Prop where
  | atom : Link a b s s
  | join {l r u v : Term} : Link a b l u → Link a b r v → Link a b (l ⋄ r) (u ⋄ v)
  | tag : Link a b (label a) (label b)
  | shield {l x m y : Term} : Dark l → Dark m → Link a b l m → Link a b x y →
      Link a b (l ⋄ pair a x) (m ⋄ pair b y)

theorem Link.same (z) : Link a b z z := by
  induction z with
  | s => exact .atom
  | app _ _ i j => exact .join i j

theorem Link.flip (h : Link a b t u) : Link b a u t := by
  induction h with
  | atom => exact .atom
  | join _ _ i j => exact .join i j
  | tag => exact .tag
  | shield hl hm _ _ i j => exact .shield hm hl i j

theorem Link.fire (h : Link a b (pair x y) l) (q : Link a b t u) :
    ∃ z, At [] (l ⋄ u) z ∧ Link a b ((x ⋄ t) ⋄ (y ⋄ t)) z := by
  cases h with
  | tag =>
    exact ⟨_,.root ..,.shield (hot_lock _) (hot_lock _) (.join (.same _) q) q⟩
  | shield dl => exact (StarlingAlgebra.one_short _ dl).elim
  | join lf ry =>
    cases lf with
    | join k lx =>
      cases k
      exact ⟨_,.root ..,.join (.join lx q) (.join ry q)⟩
    | shield dl => exact (by have bad : (0 : StarlingAlgebra.State) ≠ 34 := by decide
                             exact (bad dl).elim)

theorem Link.mimic (h : Link a b t u) (ha : nf a=true)
    (e : At p t v) : ∃ z, At p u z ∧ Link a b v z := by
  induction h generalizing p v with
  | atom => cases e
  | tag => exact (fixed_step (by simp [ha]) e.step).elim
  | join i j ih jh =>
    cases e with
    | root => exact i.fire j
    | left _ f =>
      obtain ⟨_,k,r⟩ := ih f
      exact ⟨_,.left _ k,.join r j⟩
    | right _ f =>
      obtain ⟨_,k,r⟩ := jh f
      exact ⟨_,.right _ k,.join i r⟩
  | shield dl dm i j ih jh =>
    cases e with
    | root => exact (pair_cold _ _ dl).elim
    | left _ f =>
      obtain ⟨_,k,r⟩ := ih f
      exact ⟨_,.left _ k,.shield (dl.after f.step) (dm.after k.step) r j⟩
    | right _ f =>
      cases f with
      | left _ h => exact (fixed_step (by simp [ha]) h.step).elim
      | right _ h =>
        obtain ⟨_,k,r⟩ := jh h
        exact ⟨_,.right _ (.right _ k),.shield dl dm i r⟩

def Active (t : Term) (p : List Bool) := ∃ v, At p t v

theorem Link.activity (h : Link a b t u) (ha : nf a=true) (hb : nf b=true) :
    Active t = Active u := by
  funext p
  apply propext
  constructor
  · rintro ⟨_,e⟩; obtain ⟨_,k,_⟩ := h.mimic ha e; exact ⟨_,k⟩
  · rintro ⟨_,e⟩; obtain ⟨_,k,_⟩ := h.flip.mimic hb e; exact ⟨_,k⟩

inductive Trace : Term → List (List Bool) → Term → Prop where
  | start (x : Term) : Trace x [] x
  | more {x y z : Term} {p : List Bool} {ps : List (List Bool)} : At p x y → Trace y ps z → Trace x (p::ps) z

variable {ps : List (List Bool)}
theorem Trace.unique (h : Trace t ps v) (k : Trace t ps w) : v = w := by
  have det {a b c p} (x : At p a b) (y : At p a c) : b = c := by
    induction x generalizing c with
    | root => cases y; rfl
    | left _ _ i => cases y; congr 1; apply i; assumption
    | right _ _ i => cases y; congr 1; apply i; assumption
  induction h generalizing w with
  | start => cases k; rfl
  | more e _ i => cases k with
    | more f r => cases det e f; exact i r

theorem Link.replay (h : Link a b t u) (ha : nf a=true)
    (e : Trace t ps v) : ∃ z, Trace u ps z ∧ Link a b v z := by
  induction e generalizing u with
  | start => exact ⟨_,.start _,h⟩
  | more f _ i =>
    obtain ⟨_,k,r⟩ := h.mimic ha f
    obtain ⟨_,s,m⟩ := i r
    exact ⟨_,.more k s,m⟩
end Shield.Blind
