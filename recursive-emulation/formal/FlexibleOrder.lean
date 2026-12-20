import DepthLineOutput
import DepthAddress

/-! Address postorders with independently chosen priorities at the free phase.
The parameter receives only the address. It need not be periodic or computable.
Specializing to a finite address automaton gives a finite-state traversal. -/
namespace DepthS.Flexible
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory Branch
open Address (Path Site)
local infixl:70 " ⋄ " => Term.app

abbrev Policy := Path → Bool
def below (ρ : Policy) (b : Bool) : Policy := fun w => ρ (b::w)
def side (N p : Nat) (ρ : Policy) : Bool :=
  if p % period N = 1 then ρ [] else priority N p

def pick (N : Nat) (p : Nat) (ρ : Policy) : Term → Option Term
  | s => none
  | app l r =>
    if nf l && nf r then root l r
    else if nf l || (!nf r && side N p ρ) then
      (pick N (p+1) (below ρ true) r).map (app l)
    else (pick N (p+1) (below ρ false) l).map (fun v => v ⋄ r)

def Before (N d : Nat) (ρ : Policy) : Path → Path → Prop
  | _, [] => True
  | [], _::_ => False
  | a::p, b::q => if a=b then Before N (d+1) (below ρ a) p q else a = side N d ρ

variable {N d : Nat} {ρ : Policy} {p q w : Path} {t u v l r : Term}

theorem refl (N d : Nat) (ρ : Policy) (p : Path) : Before N d ρ p p := by
  induction p generalizing d ρ with
  | nil => trivial
  | cons a p ih => simp [Before,ih]

theorem total (N d : Nat) (ρ : Policy) (p q : Path) : Before N d ρ p q ∨ Before N d ρ q p := by
  induction p generalizing d ρ q with
  | nil => exact .inr (by cases q <;> trivial)
  | cons a p ih =>
    cases q with
    | nil => exact .inl trivial
    | cons b q =>
      by_cases e : a=b
      · subst b; simpa [Before] using ih (d+1) (below ρ a) q
      · cases a <;> cases b <;> cases h : side N d ρ <;> simp_all [Before]

theorem antisymm (a : Before N d ρ p q) (b : Before N d ρ q p) : p=q := by
  induction p generalizing d ρ q with
  | nil => cases q <;> simp_all [Before]
  | cons x p ih =>
    cases q with
    | nil => contradiction
    | cons y q =>
      by_cases e : x=y
      · subst y
        simp only [Before,↓reduceIte] at a b
        rw [ih a b]
      · simp only [Before,ite_eq_right e,ite_eq_right (Ne.symm e)] at a b
        exact (e (a.trans b.symm)).elim

theorem trans (a : Before N d ρ p q) (b : Before N d ρ q w) : Before N d ρ p w := by
  induction p generalizing d ρ q w with
  | nil => cases q <;> cases w <;> simp_all [Before]
  | cons x p ih =>
    cases w with
    | nil => trivial
    | cons z w =>
      cases q with
      | nil => contradiction
      | cons y q =>
        by_cases e : x=y
        · subst y
          simp only [Before,↓reduceIte] at a
          by_cases f : x=z
          · subst z
            simp only [Before,↓reduceIte] at b ⊢
            exact ih a b
          · simpa only [Before,ite_eq_right f] using b
        · simp only [Before,ite_eq_right e] at a
          by_cases f : x=z
          · subst z
            simp only [Before,ite_eq_right (Ne.symm e)] at b
            exact (e (a.trans b.symm)).elim
          · simp only [Before,ite_eq_right f]; exact a

def First (N d : Nat) (ρ : Policy) (t u : Term) : Prop :=
  ∃ p, Site t p u ∧ ∀ q v, Site t q v → Before N d ρ p q

theorem First.unique (h : First N d ρ t u) (k : First N d ρ t v) : u=v := by
  obtain ⟨p,a,i⟩ := h
  obtain ⟨q,b,j⟩ := k
  have e := antisymm (i _ _ b) (j _ _ a)
  subst q
  exact a.unique b


theorem picked (e : pick N d ρ t = some u) : First N d ρ t u := by
  induction t generalizing d ρ u with
  | s => contradiction
  | app l r ih jh =>
    rw [pick] at e
    split at e
    · rename_i h
      obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
      unfold root at e
      split at e
      · cases e
        refine ⟨[],.root ..,?_⟩
        intro q v k
        cases k with
        | root => trivial
        | left _ k => simp [k.busy] at hl
        | right _ k => simp [k.busy] at hr
      · contradiction
    · split at e
      · rename_i p
        obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp e
        obtain ⟨w,hw,least⟩ := jh hv
        refine ⟨_,.right _ hw,?_⟩
        intro q x k
        cases k with
        | root => trivial
        | left _ k =>
          have pr : side N d ρ = true := by simpa [k.busy,hw.busy] using p
          simp [Before,pr]
        | right _ k => simpa [Before] using least _ _ k
      · rename_i p
        obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp e
        obtain ⟨w,hw,least⟩ := ih hv
        refine ⟨_,.left _ hw,?_⟩
        intro q x k
        cases k with
        | root => trivial
        | left _ k => simpa [Before] using least _ _ k
        | right _ k =>
          have pr : side N d ρ = false := by simpa [k.busy,hw.busy] using p
          simp [Before,pr]

theorem phase {p q : Nat} (j : p % period N=q % period N) (ρ : Policy) (t : Term) :
    pick N p ρ t=pick N q ρ t := by
  induction t generalizing p q ρ with
  | s => rfl
  | app l r ih jh =>
    have eq : (p+1) % period N = (q+1) % period N := by
      rw [Nat.add_mod p,Nat.add_mod q,j]
    rw [pick,pick,side,side,priority,priority,j,ih eq,jh eq]

theorem available (N p : Nat) (ρ : Policy) (off : nf t=false) :
    ∃ u, pick N p ρ t=some u ∧ Race N p t u := by
  induction t generalizing p ρ with
  | s => contradiction
  | app l r ih jh =>
    rw [pick]
    cases a : nf l <;> cases b : nf r
    · cases k : side N p ρ
      · obtain ⟨u,h,m⟩ := ih (p+1) (below ρ false) a
        have j : priority N p=false := by
          by_cases z : tie N p
          · exact tie_pref z
          · unfold tie at z; simpa [side,z] using k
        exact ⟨_,by simp [h],.left (.inl j) m⟩
      · obtain ⟨u,h,m⟩ := jh (p+1) (below ρ true) b
        have j : priority N p=true ∨ tie N p := by
          by_cases z : tie N p
          · exact .inr z
          · exact .inl (by unfold tie at z; simpa [side,z] using k)
        exact ⟨_,by simp [h],.right (j.imp id Or.inl) m⟩
    · obtain ⟨u,h,m⟩ := ih (p+1) (below ρ false) a
      exact ⟨_,by simp [h],.left (.inr b) m⟩
    · obtain ⟨u,h,m⟩ := jh (p+1) (below ρ true) b
      exact ⟨_,by simp [h],.right (.inr (.inr a)) m⟩
    · have h : (root l r).isNone=false := by simpa [nf,a,b] using off
      unfold root at h
      split at h
      · exact ⟨_,rfl,.root a b⟩
      · contradiction

theorem fixed {p : Nat} (f : Forced N p t v) (ρ : Policy) : pick N p ρ t=some v := by
  obtain ⟨u,h,k⟩ := available N p ρ f.2.1.busy
  rwa [←f.2.2 _ k]

end DepthS.Flexible
