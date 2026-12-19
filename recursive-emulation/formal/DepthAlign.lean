import DepthCut

/-! A concrete execution invariant. A vacant edge is an actual
unapplied choice of redex, ready to take one step. A filled edge
retains the exact label and argument in its left child. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
namespace Branch
variable {X : Type} {N p q n : Nat} {t u v l r a b : Term}
variable {h : X} {d : Bool} {C D : Cut} {s₀ : Sector X} {M : Protocol N X}
open Sector Cut

inductive Align (M : Protocol N X) : Sector X → Cut → Nat → Term → Prop
  | fresh (h : X) (d : Bool) : Align M (.arm h d) .empty 2 (M.fresh h d)
  | done {h : X} {d : Bool} {t : Term} {C : Cut} : Align M (.root (M.next h d)) C 3 t →
      Align M (.arm h d) C 2 (M.stamp h d ⋄ t)
  | split {h : X} {l r : Term} {C D : Cut} : Align M (.arm h false) C 2 l → Align M (.arm h true) D 2 r →
      Align M (.root h) (.node C D) 1 (l ⋄ r)
  | silent {p : Nat} {h : X} {t u : Term} : Forced N p t u → scan t=[] →
      Align M (.root h) bud p u → Align M (.root h) bud p t
  | left {p : Nat} {h : X} {l r : Term} {C : Cut} : (strictL N p ∨ nf r=true) → scan r=[] →
      Align M (.root h) C (p+1) l → Align M (.root h) C p (l ⋄ r)
  | right {p : Nat} {h : X} {l r : Term} {C : Cut} : (priority N p=true ∨ nf l=true) → eye l=none → scan l=[] →
      Align M (.root h) C (p+1) r → Align M (.root h) C p (l ⋄ r)
  | shift {p q : Nat} {h : X} {C : Cut} {t : Term} : p % period N=q % period N →
      Align M (.root h) C q t → Align M (.root h) C p t

theorem Align.busy (z : Align M s₀ C p t) : nf t=false := by
  induction z with
  | fresh => exact nf_redex ..
  | done _ ih | left _ _ _ ih | right _ _ _ _ ih | split _ _ ih _ => simp [nf,ih]
  | silent a _ _ _ => exact active a.1
  | shift _ _ ih => exact ih

theorem Align.nonempty (z : Align M (.root h) C p t) : C ≠ empty := by
  generalize hs : Sector.root h = a at z
  induction z with
  | fresh | done => contradiction
  | split | silent => intro m; contradiction
  | left _ _ _ ih | right _ _ _ _ ih | shift _ _ ih => exact ih hs

theorem Align.via (g : Via N p t q u n) (z : Align M (.root h) bud q u) :
    Align M (.root h) bud p t := by
  unfold Via at g
  generalize hw : ([] : List Event) = w at g
  induction g with
  | done => exact z
  | hop m e _ ih => exact .silent m e (ih z hw)
  | left j g _ ih => exact .left j g (ih z hw)
  | right j g e _ ih => exact .right j g e (ih z hw)
  | commit => contradiction
  | reset j _ ih => exact .shift j (ih z hw)

theorem Align.begin (h : X) : Align M (.root h) bud 1 (M.fork h) :=
  .split (.fresh _ _) (.fresh _ _)

theorem Align.start (g : Via N p t 1 (M.fork h) n) :
    Align M (.root h) bud p t := Align.via g (.begin h)

theorem commitMove (M : Protocol N X) (h d) :
    Forced N 2 (M.fresh h d) (M.stamp h d ⋄ (M.body h d ⋄ M.arg h)) :=
  forceRoot N 2 (by simp [M.labNF,M.bodyNF]) (M.argNF h)

theorem commitNext (ok : M.Simulates) (h d) :
    Align M (.arm h d) bud 2 (M.stamp h d ⋄ (M.body h d ⋄ M.arg h)) := by
  obtain ⟨_,m⟩ := ok h d
  exact .done (Align.start m)

theorem at_two (N) : priority N 2=true := by rw [pref_small _ (by decide)]; decide

/-- On every permitted contraction the observed cut either stays
fixed or grows by exactly one authorized edge. -/
theorem Align.sound (ok : M.Simulates) (z : Align M s₀ C p t) (m : Race N p t u) :
    ∃ D, Align M s₀ D p u ∧ (C=D ∨ grow C D) := by
  induction z generalizing u with
  | fresh h d =>
    rw [(commitMove M h d).2.2 _ m]
    exact ⟨_,commitNext ok _ _,.inr ⟨_,.here⟩⟩
  | done g ih =>
    obtain ⟨v,rfl,a⟩ := m.onlyR g.busy (.inl (at_two _))
    obtain ⟨_,a,b⟩ := ih a
    exact ⟨_,.done a,b⟩
  | split x y ih jh =>
    cases m with
    | root a _ => have := x.busy; rw [a] at this; contradiction
    | left _ a =>
      obtain ⟨_,g,k⟩ := ih a
      refine ⟨_,.split g y,?_⟩
      rcases k with rfl|⟨w,z⟩
      · exact .inl rfl
      · exact .inr ⟨_,.left z⟩
    | right _ a =>
      obtain ⟨_,g,k⟩ := jh a
      refine ⟨_,.split x g,?_⟩
      rcases k with rfl|⟨w,z⟩
      · exact .inl rfl
      · exact .inr ⟨_,.right z⟩
  | silent f _ z _ => rw [f.2.2 _ m]; exact ⟨_,z,.inl rfl⟩
  | left j g z ih =>
    obtain ⟨_,rfl,a⟩ := m.onlyL z.busy j
    obtain ⟨_,b,c⟩ := ih a
    exact ⟨_,.left j g b,c⟩
  | right j g e z ih =>
    obtain ⟨_,rfl,a⟩ := m.onlyR z.busy j
    obtain ⟨_,b,c⟩ := ih a
    exact ⟨_,.right j g e b,c⟩
  | shift j _ ih =>
    obtain ⟨_,b,c⟩ := ih (m.phase j.symm)
    exact ⟨_,.shift j b,c⟩

end Branch
end DepthS
