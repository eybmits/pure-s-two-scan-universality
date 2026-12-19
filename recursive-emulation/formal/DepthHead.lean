import DepthSpine

/-! Lift the symbolic head invariant through the initial normal context. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
open TwoScans.Automata
namespace Head
open Live.HeadOrder (run)
local notation "lo" => Live.HeadOrder.contract
open Expr
local infixl:70 " ◇ " => Expr.ap

variable {l r a b c x y z u v t : Expr}

/-- Prior to the infinite head reduction, the rule can leave a passive
normal left arm and continue on the right. -/
inductive Moving : Expr → Prop
  | head {x : Expr} : Spine x → Moving x
  | wrap {x t : Expr} : Fixed x → Moving t → Moving (par x t)
  | before {t u : Expr} : Good t → HeadStep t u → Moving u → Moving t

theorem Moving.good (h : Moving t) : Good t := by
  induction h with
  | head p => exact p.good
  | wrap f _ ih => exact f.1.pair ih
  | before g _ _ _ => exact g

theorem Moving.advance (h : Moving t) :
    ∃ v, Moving v ∧ ∀ σ, Valid σ → lo (ev σ t) = some (ev σ v) := by
  induction h with
  | head p =>
    obtain ⟨v,e,hv⟩ := p.advance
    exact ⟨_,.head hv,fun σ _ => e.step σ⟩
  | before _ e m _ => exact ⟨_,m,fun σ _ => e.step σ⟩
  | @wrap x t f _ ih =>
    obtain ⟨u,i,e⟩ := ih
    refine ⟨_,.wrap f i,?_⟩
    intro σ hs
    have left : lo (s ⋄ ev σ x) = none := (Live.HeadOrder.stop_iff _).mpr
      ((nf_iff_normal _).mp (by simp [nf,root,f.2 σ hs]))
    change lo (s ⋄ ev σ x ⋄ ev σ t) = some (s ⋄ ev σ x ⋄ ev σ u)
    rw [Live.HeadOrder.contract,left,e σ hs]
    rfl

theorem twice (hx : Fixed x) (hy : Fixed y) (m : Moving (y ◇ par x y)) :
    Moving (send x ◇ y) := by
  have p := hx.pair hy
  exact .before (hx.1.box.ap hy.1) (.root ..)
    (.before ((hy.1.delay).ap p.1) (.root ..) (.wrap p m))

def delays : Nat → Expr → Expr
  | 0,t => t
  | k+1,t => slow (delays k t)

theorem padded (hx : Fixed x) (hy : Fixed y) (m : Moving (x ◇ y)) (n : Nat) :
    Moving (delays n x ◇ y) := by
  induction n with
  | zero => exact m
  | succ n ih =>
    have f (i) : Fixed (delays i x) := by
      induction i with
      | zero => exact hx
      | succ _ e => exact e.delay
    exact .before ((f n).1.delay.ap hy.1) (.root ..) (.wrap hy ih)

def start := delays 25 (send (base false)) ◇ send (base true)

theorem infinite : Moving start :=
  padded (block false).box (block true).box
    (twice (block false) (block true).box
      (twice (block true) hFixed (.head (beginBlock false (block true).box.1 .q)))) _

/-- At each time a single expression over the seven holes works for every
substitution. In particular every step is real and the six-token scan is empty. -/
theorem uniform (i : Nat) :
    ∃ t, Moving t ∧ ∀ σ, Valid σ → Live.HeadOrder.run (ev σ start) i = ev σ t := by
  induction i with
  | zero => exact ⟨_,infinite,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨t,m,g⟩ := ih
    obtain ⟨u,p,e⟩ := m.advance
    refine ⟨_,p,fun σ h => ?_⟩
    rw [Live.HeadOrder.run,g σ h,e σ h]
    rfl

theorem step (σ : Val) (h : Valid σ) (i : Nat) :
    lo (Live.HeadOrder.run (ev σ start) i) = some (Live.HeadOrder.run (ev σ start) (i+1)) ∧
    slide (Shield.Universal.code (Live.HeadOrder.run (ev σ start) i)) = [] := by
  obtain ⟨t,m,g⟩ := uniform i
  obtain ⟨u,p,e⟩ := m.advance
  rw [Live.HeadOrder.run,g σ h,e σ h,slide_code]
  exact ⟨rfl,(m.good σ h).1⟩

end Head
end DepthS
