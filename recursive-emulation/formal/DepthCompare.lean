import DepthThin

/-! The two subgraphs have exactly the same paths when one restricts
the interleaving graph to cuts that are chains. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
namespace Branch
variable {X : Type} {N p q n : Nat} {t u v l r a b : Term}
variable {h : X} {d : Bool} {C D : Cut} {s₀ : Sector X} {M : Protocol N X}
open Sector Cut

abbrev Travel (N p : Nat) := Relation.ReflTransGen (Line N p)

theorem Thin.smaller (g : Thin D) (incl : Includes C D) : Thin C := by
  induction C generalizing D with
  | empty => trivial
  | node l r ih jh =>
    cases D with
    | empty => have := incl [] rfl; contradiction
    | node a b =>
      have i : Includes l a := fun w h => incl (false::w) h
      have j : Includes r b := fun w h => incl (true::w) h
      refine ⟨ih g.1 i,jh g.2.1 j,?_⟩
      rcases g.2.2 with rfl|rfl
      · left; cases l with
        | empty => rfl
        | node => have := i [] rfl; contradiction
      · right; cases r with
        | empty => rfl
        | node => have := j [] rfl; contradiction

theorem travel_reach (k : Travel N p t u) : Reach N p t u := by
  induction k with
  | refl => exact .refl
  | tail _ m ih => exact ih.tail m.race

theorem Align.compare (ok : M.Simulates) (z : Align M (.root h) C 0 t)
    (thin : Thin C) (k : Race N 0 t u) (y : Align M (.root h) D 0 u) :
    Line N 0 t u ↔ Thin D := by
  obtain ⟨_,x,a⟩ := z.linear ok thin k
  rw [←x.unique y]; exact a

theorem Align.travel (ok : M.Simulates) (z : Align M (.root h) C 0 t)
    (thin : Thin C) (m : Travel N 0 t u) :
    ∃ D, Align M (.root h) D 0 u ∧ Thin D := by
  induction m with
  | refl => exact ⟨_,z,thin⟩
  | tail _ e ih =>
    obtain ⟨_,j,k⟩ := ih
    obtain ⟨_,g,f⟩ := j.linear ok k e.race
    exact ⟨_,g,f.mp e⟩

theorem Align.replay (ok : M.Simulates) (z : Align M (.root h) C 0 t)
    (m : Reach N 0 t u) (y : Align M (.root h) D 0 u) (thin : Thin D) :
    Travel N 0 t u := by
  induction m generalizing D with
  | refl => exact .refl
  | tail k e ih =>
    obtain ⟨A,a,_⟩ := z.path ok k
    obtain ⟨B,b,r⟩ := a.path ok (.single e)
    have le : Includes A D := (b.unique y) ▸ grows_iff.mp r
    have q := thin.smaller le
    exact (ih a q).tail ((a.compare ok q e y).mpr thin)

theorem Align.lines (ok : M.Simulates) (z : Align M (.root h) C 0 t)
    (thin : Thin C) (D) :
    (∃ u, Travel N 0 t u ∧ shows N u D) ↔ Includes C D ∧ Thin D := by
  constructor
  · rintro ⟨u,k,g⟩
    obtain ⟨E,a,r⟩ := z.travel ok thin k
    exact ⟨(z.exact ok D).mp ⟨u,travel_reach k,g⟩,(g.unique a.visible_iff).symm ▸ r⟩
  · rintro ⟨le,k⟩
    obtain ⟨u,p,a⟩ := z.extend ok (grows_iff.mpr le)
    exact ⟨u,z.replay ok p a k,a.visible_iff⟩

end Branch
end DepthS
