import DepthCompare

/-! A nonempty thin cut has a unique maximal history. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
namespace Branch
variable {X : Type} {N p q n : Nat} {t u v l r a b : Term}
variable {h : X} {d : Bool} {C D : Cut} {s₀ : Sector X} {M : Protocol N X}
open Sector Cut

def chain : List Bool → Cut
  | [] => bud
  | false::w => node (chain w) empty
  | true::w => node empty (chain w)

variable {w v₀ : List Bool}

theorem chain_start (w) : chain w ≠ empty := by
  cases w with
  | nil => intro e; contradiction
  | cons b w => cases b <;> simp [chain]

theorem chain_thin (w) : Thin (chain w) := by
  induction w with
  | nil => exact thinBud
  | cons d w ih => cases d <;> simp [chain,Thin,ih]

theorem chain_iff (w v : List Bool) : (chain w).contains v=true ↔ v <+: w := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => simp [chain,bud,Cut.contains]
    | cons b v => simp [chain,bud,Cut.contains]
  | cons b w ih =>
    cases v with
    | nil => cases b <;> simp [chain,Cut.contains]
    | cons d v => cases b <;> cases d <;> simp [chain,Cut.contains,ih]

theorem chain_le : Includes (chain w) (chain v₀) ↔ w <+: v₀ := by
  constructor
  · intro h
    exact (chain_iff _ _).mp (h w ((chain_iff w w).mpr (List.prefix_refl _)))
  · intro h y g
    exact (chain_iff _ _).mpr (((chain_iff _ _).mp g).trans h)

theorem chain_inj (g : chain w=chain v₀) : w=v₀ := by
  have a : w <+: v₀ := chain_le.mp (by rw [g]; exact fun _ h => h)
  have b : v₀ <+: w := chain_le.mp (by rw [g]; exact fun _ h => h)
  exact a.eq_of_length (Nat.le_antisymm a.length_le b.length_le)

theorem Thin.maximal (g : Thin C) (h : C ≠ empty) : ∃ w, C=chain w := by
  induction C with
  | empty => contradiction
  | node l r ih jh =>
    by_cases left : l=empty
    · subst l
      by_cases right : r=empty
      · subst r; exact ⟨[],rfl⟩
      obtain ⟨w,e⟩ := jh g.2.1 right
      exact ⟨true::w,by rw [chain,e]⟩
    · obtain ⟨w,e⟩ := ih g.1 left
      exact ⟨false::w,by rw [chain,e,g.2.2.resolve_left left]⟩

theorem chain_edge (w : List Bool) (d : Bool) :
    Add (chain w) (w++[d]) (chain (w++[d])) := by
  induction w with
  | nil => cases d; exact .left .here; exact .right .here
  | cons b w ih => cases b; exact .left ih; exact .right ih

theorem chain_grow (g : grow (chain w) (chain v₀)) : ∃ d, v₀=w++[d] := by
  obtain ⟨v,a⟩ := g
  obtain ⟨z,d,rfl,parent⟩ := a.parent (chain_start _)
  have before := (chain_iff _ _).mp parent
  have now : z++[d] <+: v₀ :=
    (chain_iff _ _).mp (by rw [a.exact]; simp)
  have old : w <+: v₀ := chain_le.mp (grows_iff.mp (.single ⟨_,a⟩))
  have small : w.length < (z++[d]).length := by
    by_contra opposite
    have q : z++[d] <+: w := by
      rw [List.prefix_iff_eq_take.mp old]
      exact List.prefix_take_iff.mpr ⟨now,Nat.le_of_not_gt opposite⟩
    have yes := (chain_iff _ _).mpr q
    rw [a.fresh] at yes; contradiction
  have eq := before.eq_of_length (by simp at small; have := before.length_le; omega)
  subst z
  refine ⟨d,chain_inj ?_⟩
  apply Cut.ext
  intro u
  rw [a.exact,(chain_edge w d).exact]

def tip (N : Nat) (t : Term) (w : List Bool) := shows N t (chain w)

theorem tip.unique (a : tip N t w) (b : tip N t v₀) : w=v₀ :=
  chain_inj (shows.unique a b)

theorem tip.visible (a : tip N t w) (v) : visible N t v=true ↔ v <+: w :=
  (congrArg (· = true) (a v)).to_iff.trans (chain_iff _ _)

end Branch
end DepthS
