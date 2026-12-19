import DepthAlign
import Mathlib.Logic.Relation

/-! Every requested vacant child can be exposed in isolation from
every aligned term. All strict intermediate states have the old cut. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
namespace Branch
variable {X : Type} {N p q n : Nat} {t u v l r a b : Term}
variable {h : X} {d : Bool} {C D : Cut} {s₀ : Sector X} {M : Protocol N X}
open Sector Cut

inductive Burst (M : Protocol N X) (s : Sector X) (C : Cut) (p : Nat) :
    Term → Term → Prop
  | last {t u : Term} : Align M s C p t → Race N p t u → Burst M s C p t u
  | more {t v u : Term} : Align M s C p t → Race N p t v →
      Burst M s C p v u → Burst M s C p t u

abbrev Reach (N p : Nat) := Relation.ReflTransGen (Race N p)

theorem Burst.reach (g : Burst M s₀ C p t u) : Reach N p t u := by
  induction g with
  | last _ m => exact .single m
  | more _ m _ ih => exact .head m ih

theorem Burst.map {s₁ : Sector X} (g : Burst M s₀ C p t u) (f : Term → Term)
    (keep : ∀ {y}, Align M s₀ C p y → Align M s₁ D q (f y))
    (move : ∀ {y z}, Race N p y z → Race N q (f y) (f z)) :
    Burst M s₁ D q (f t) (f u) := by
  induction g with
  | last a m => exact .last (keep a) (move m)
  | more a m _ ih => exact .more (keep a) (move m) ih

theorem Align.lift (ok : M.Simulates) (z : Align M s₀ C p t) {w : List Bool}
    (add : Add C w D) : ∃ u, Burst M s₀ C p t u ∧ Align M s₀ D p u := by
  induction z generalizing w D with
  | fresh h d =>
    cases add
    exact ⟨_,.last (.fresh _ _) (commitMove M h d).2.1, commitNext ok h d⟩
  | done e ih =>
    obtain ⟨_,path,k⟩ := ih add
    exact ⟨_,path.map (fun v => _ ⋄ v) (fun j => .done j)
      (fun a => .right (.inl (at_two _)) a),.done k⟩
  | split a b ih jh =>
    cases add with
    | left m =>
      obtain ⟨_,path,k⟩ := ih m
      exact ⟨_,path.map (fun v => v ⋄ _) (fun j => .split j b)
        (fun s => .left (.inl (tie_pref (tie_one _))) s),.split k b⟩
    | right m =>
      obtain ⟨_,path,k⟩ := jh m
      exact ⟨_,path.map (fun v => _ ⋄ v) (fun j => .split a j)
        (fun s => .right (.inr (.inl (tie_one _))) s),.split a k⟩
  | silent f x a ih =>
    obtain ⟨_,path,k⟩ := ih add
    exact ⟨_,.more (.silent f x a) f.2.1 path,k⟩
  | left j g _ ih =>
    obtain ⟨_,path,k⟩ := ih add
    exact ⟨_,path.map (fun v => v ⋄ _) (fun a => .left j g a)
      (fun a => .left (relax j) a),.left j g k⟩
  | right j g e _ ih =>
    obtain ⟨_,path,k⟩ := ih add
    exact ⟨_,path.map (fun v => _ ⋄ v) (fun a => .right j g e a)
      (fun a => .right (allowR j) a),.right j g e k⟩
  | shift j _ ih =>
    obtain ⟨_,path,k⟩ := ih add
    exact ⟨_,path.map id (fun a => .shift j a) (fun a => a.phase j),.shift j k⟩

theorem Align.path (ok : M.Simulates) (z : Align M s₀ C p t) (m : Reach N p t u) :
    ∃ D, Align M s₀ D p u ∧ Relation.ReflTransGen grow C D := by
  induction m with
  | refl => exact ⟨_,z,.refl⟩
  | tail _ step ih =>
    obtain ⟨d,k,path⟩ := ih
    obtain ⟨e,g,h⟩ := k.sound ok step
    refine ⟨_,g,?_⟩
    rcases h with rfl|a
    · exact path
    · exact path.tail a

theorem Align.extend (ok : M.Simulates) (z : Align M s₀ C p t)
    (m : Relation.ReflTransGen grow C D) :
    ∃ u, Reach N p t u ∧ Align M s₀ D p u := by
  induction m with
  | refl => exact ⟨_,.refl,z⟩
  | tail _ step ih =>
    obtain ⟨u,path,k⟩ := ih
    obtain ⟨w,h⟩ := step
    obtain ⟨v,pair,g⟩ := k.lift ok h
    exact ⟨_,path.trans pair.reach,g⟩

theorem Reach.genuine (m : Reach N p t u) : Relation.ReflTransGen Step t u := by
  induction m with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail e.inner.step

end Branch
end DepthS
