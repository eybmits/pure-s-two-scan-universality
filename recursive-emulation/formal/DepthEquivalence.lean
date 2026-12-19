import DepthTip

/-! A weak bisimulation with the usual *single* history tree.
Here the observation changes by one input-independent choice at
a time. The canonicity of the answer concerns every reachable
starting point of a macrostep, including intermediate terms. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
namespace Branch
variable {X : Type} {N p q n : Nat} {t u v l r a b : Term}
variable {h : X} {d : Bool} {C D : Cut} {s₀ : Sector X} {M : Protocol N X}
open Sector Cut

variable {w v₀ : List Bool}

theorem Align.advance (ok : M.Simulates) (z : Align M (.root h) (chain w) 0 t)
    (a : Line N 0 t u) : tip N u w ∨ ∃ d, tip N u (w++[d]) := by
  obtain ⟨D,k,g⟩ := z.sound ok a.race
  have thin := (z.compare ok (chain_thin w) a.race k).mp a
  obtain ⟨v,rfl⟩ := thin.maximal k.nonempty
  rcases g with eq|e
  · rw [chain_inj eq]; exact .inl k.visible_iff
  obtain ⟨d,rfl⟩ := chain_grow e
  exact .inr ⟨d,k.visible_iff⟩

/-- A nonempty macrostep with exactly the old observation before
the last contraction. All the steps are taken in the line relation. -/
inductive Jump (N : Nat) (w : List Bool) : Term → Term → Prop
  | last {t u : Term} : tip N t w → Line N 0 t u → Jump N w t u
  | more {t v u : Term} : tip N t w → Line N 0 t v → Jump N w v u → Jump N w t u

theorem Jump.travel (g : Jump N w t u) : Travel N 0 t u := by
  induction g with
  | last _ m => exact .single m
  | more _ m _ ih => exact .head m ih

theorem Burst.narrow (ok : M.Simulates) (z : Burst M (.root h) (chain w) 0 t u)
    (end₀ : Align M (.root h) (chain v₀) 0 u) : Jump N w t u := by
  generalize se : Sector.root h = a at z
  generalize pe : 0 = p₀ at z
  generalize ce : chain w=B at z
  induction z with
  | last j m =>
    subst a; subst p₀; subst B
    exact .last j.visible_iff ((j.compare ok (chain_thin _) m end₀).mpr (chain_thin _))
  | @more _ v _ j m z ih =>
    subst a; subst p₀; subst B
    have mid : Align M (.root h) (chain w) 0 v := by
      cases z with
      | last k _ | more k _ _ => exact k
    exact .more j.visible_iff ((j.compare ok (chain_thin _) m mid).mpr (chain_thin _))
      (ih end₀)

theorem Align.choose (ok : M.Simulates) (z : Align M (.root h) (chain w) 0 t) (b : Bool) :
    ∃ u, Jump N w t u ∧ tip N u (w++[b]) := by
  obtain ⟨u,path,g⟩ := z.lift ok (chain_edge w b)
  exact ⟨u,path.narrow ok g,g.visible_iff⟩

theorem Align.endpoints (ok : M.Simulates) (z : Align M (.root h) (chain w) 0 t)
    (v : List Bool) : (∃ u, Travel N 0 t u ∧ tip N u v) ↔ w <+: v := by
  refine (z.lines ok (chain_thin _) (chain v)).trans ?_
  simp [chain_le,chain_thin]

variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

namespace Machine₂
variable (m : Machine₂ Q Γ) (x : Tape Q Γ)

theorem line_state (p : Travel m.slots 0 (m.seed x) t) :
    ∃ w, Align m.compiler.protocol (.root (initial x)) (chain w) 0 t := by
  obtain ⟨C,z,g⟩ := (m.compiler.start x).travel m.compiler.simulates thinBud p
  obtain ⟨w,rfl⟩ := g.maximal z.nonempty
  exact ⟨_,z⟩

theorem origin : tip m.slots (m.seed x) [] := (m.compiler.start x).visible_iff

theorem linear_graph (p : Travel m.slots 0 (m.seed x) t) :
    ∃ w, tip m.slots t w ∧ (∀ v, tip m.slots t v → v=w) ∧
      (∀ u, Line m.slots 0 t u → tip m.slots u w ∨ ∃ d, tip m.slots u (w++[d])) ∧
      (∀ d, ∃ u, Jump m.slots w t u ∧ tip m.slots u (w++[d])) ∧
      (∀ v, (∃ u, Travel m.slots 0 t u ∧ tip m.slots u v) ↔ w <+: v) := by
  obtain ⟨w,k⟩ := m.line_state x p
  have ok := m.compiler.simulates
  exact ⟨_,k.visible_iff,fun _ g => g.unique k.visible_iff,fun _ => k.advance ok,
    k.choose ok,k.endpoints ok⟩

end Machine₂
end Branch
end DepthS
