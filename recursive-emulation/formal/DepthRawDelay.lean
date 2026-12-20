import DepthRawIdle

/-! After two forced initial contractions the left subtree can progress
independently. Replay an arbitrary segment with a prescribed dark left
subtree. This provides a real step even between identical observations. -/
namespace Live.Branch.Raw
open TwoScans TwoScans.Term
open DirectMemory MultiwayFork DirectS Shield
open MultiwayObstruction (Reach)
open DepthS.Branch (Machine₂)
open DepthS.Branch.Machine₂ (point)
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
variable {s₀ t u v : Term} {w : History} {d : Bool}
local infixl:70 " ⋄ " => Term.app
variable {l r : Term}

namespace Delay
variable (e : Store Q Γ) (h : Heap Q Γ)

def first := pair cap (cellG (e.enc h.opposite)) ⋄ e.ctx h
def clock := cap ⋄ e.ctx h

theorem one : Only (e.call h) (first e h) :=
  unique_root (by simp) (by simp) (by simp)

theorem two : Only (first e h) (clock e h ⋄ e.next h) :=
  unique_root nf_cap (by simp) (e.nc h)

def rest (t : Term) := if Dark (left t) then right t else e.next h

theorem at_start : rest e h (e.call h)=e.next h := by
  apply ite_eq_right
  exact pair_cold _ _

theorem at_first : rest e h (first e h)=e.next h := by
  apply ite_eq_right
  exact pair_cold _ _

theorem at_pair (a : Dark l) (v : Term) : rest e h (l ⋄ v)=v :=
  ite_eq_left a

theorem projects (k : Reach (e.call h) t) (j : Step t u) :
    rest e h t=rest e h u ∨ Step (rest e h t) (rest e h u) := by
  rcases (one e h).cases' k with rfl|b
  · rw [(one e h).2 u j, at_start, at_first]; exact Or.inl rfl
  rcases (two e h).cases' b with rfl|c
  · rw [(two e h).2 u j, at_first, at_pair _ _ (show Dark (clock e h) from hot_cap _)]; exact Or.inl rfl
  obtain ⟨z,v,rfl,m,_⟩ := (hot_cap (e.ctx h)).cone c
  have a := (hot_cap _).future m
  rw [at_pair _ _ a]
  rcases a.split j with ⟨_,rfl,i⟩|⟨_,rfl,i⟩
  · rw [at_pair _ _ (a.after i)]; exact Or.inl rfl
  · rw [at_pair _ _ a]; exact Or.inr i

variable (a : Tags Q Γ)

theorem off (y z w : Term) : R (pair y z ⋄ w)=none := by
  simp [R,step,pair_cold]

theorem sees (d : Dark l) (k : Reach (e.call h) t) :
    view a (l ⋄ rest e h t)=view a t := by
  apply same_right
  have on (v) : R (l ⋄ v)=some v := by rw [R,step,ite_eq_left d]; rfl
  have shut : R (e.next h)=none := off ..
  rcases (one e h).cases' k with rfl|b
  · rw [at_start]
    change _ = prepare _ _ (pair _ _ ⋄ _)
    simp [prepare,seqS,seek,off,on,shut]
  rcases (two e h).cases' b with rfl|c
  · rw [at_first]
    change _ = prepare _ _ (pair _ _ ⋄ _)
    simp [prepare,seqS,seek,off,on,shut]
  obtain ⟨z,v,rfl,m,_⟩ := (hot_cap (e.ctx h)).cone c
  have g := (hot_cap _).future m
  have at_old : R (z ⋄ v)=some v := by rw [R,step,ite_eq_left g]; rfl
  rw [at_pair _ _ g]
  simp only [prepare,seqS,on,at_old]

theorem idle (d : Dark l) (i : Step l r) (v : Term) : atomic a (l ⋄ v) (r ⋄ v) := by
  have eq : view a (l ⋄ v)=view a (r ⋄ v) := by
    apply same_right
    have e : R (l ⋄ v)=R (r ⋄ v) := by simp [R,step,d,d.after i,Shield.pick]
    simp only [prepare,seqS,e]
  exact ⟨.left _ i,fun _ _ g _ => (g.1 (eq.symm ▸ g.2)).elim⟩

theorem transfer (d : Dark l) (k : Reach (e.call h) t) (p : Many a t u) :
    Many a (l ⋄ rest e h t) (l ⋄ rest e h u) ∧ Reach (e.call h) u := by
  induction p with
  | refl => exact ⟨.refl,k⟩
  | @tail v u _ j ih =>
    obtain ⟨s,r⟩ := ih
    refine ⟨?_,r.tail j.1⟩
    rcases projects e h r j.1 with f|f
    · rwa [← f]
    · refine s.tail ⟨.right _ f,?_⟩
      simp only [change,sees e h a d r,sees e h a d (r.tail j.1)]
      exact j.2

theorem initial : Many a (e.call h) (clock e h ⋄ rest e h (e.call h)) := by
  have d : Dark (clock e h) := hot_cap _
  have s := sees e h a d .refl
  have f := sees e h a d (.single (one e h).1)
  rw [at_start] at s ⊢
  rw [at_first] at f
  refine Relation.ReflTransGen.tail (.single ⟨(one e h).1,?_⟩) ⟨(two e h).1,?_⟩
  · simp only [change,← s,← f]
    exact fun _ _ g _ => (g.1 g.2).elim
  · simp only [change,← f]
    exact fun _ _ g _ => (g.1 g.2).elim

end Delay

end Live.Branch.Raw
