import DepthGraph

/-! A rank counts the remaining contractions in all unfinished silent
segments. A newly exposed action deposits the full cost of its own
continuation. Interleaving never changes this accounting. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
namespace Branch
variable {X : Type} {N p q n : Nat} {t u v l r a b : Term}
variable {h : X} {d : Bool} {C D : Cut} {s₀ : Sector X} {M : Protocol N X}
open Sector Cut

inductive Fuel (M : Protocol N X) : Sector X → Cut → Nat → Term → Nat → Prop
  | fresh (h : X) (d : Bool) : Fuel M (.arm h d) .empty 2 (M.fresh h d) 0
  | done {h : X} {d : Bool} {t : Term} {C : Cut} {k : Nat} :
      Fuel M (.root (M.next h d)) C 3 t k → Fuel M (.arm h d) C 2 (M.stamp h d ⋄ t) k
  | split {h : X} {l r : Term} {C D : Cut} {i j : Nat} :
      Fuel M (.arm h false) C 2 l i → Fuel M (.arm h true) D 2 r j →
      Fuel M (.root h) (.node C D) 1 (l ⋄ r) (i+j)
  | silent {p : Nat} {h : X} {t u : Term} {k : Nat} : Forced N p t u → scan t=[] →
      Fuel M (.root h) bud p u k → Fuel M (.root h) bud p t (k+1)
  | left {p : Nat} {h : X} {l r : Term} {C : Cut} {k : Nat} :
      (strictL N p ∨ nf r=true) → scan r=[] →
      Fuel M (.root h) C (p+1) l k → Fuel M (.root h) C p (l ⋄ r) k
  | right {p : Nat} {h : X} {l r : Term} {C : Cut} {k : Nat} :
      (priority N p=true ∨ nf l=true) → eye l=none → scan l=[] →
      Fuel M (.root h) C (p+1) r k → Fuel M (.root h) C p (l ⋄ r) k
  | shift {p q : Nat} {h : X} {C : Cut} {t : Term} {k : Nat} : p % period N=q % period N →
      Fuel M (.root h) C q t k → Fuel M (.root h) C p t k

theorem Fuel.forget (z : Fuel M s₀ C p t n) : Align M s₀ C p t := by
  induction z with
  | fresh => exact .fresh _ _
  | done _ ih => exact .done ih
  | split _ _ ih jh => exact .split ih jh
  | silent f x _ ih => exact .silent f x ih
  | left j g _ ih => exact .left j g ih
  | right j g e _ ih => exact .right j g e ih
  | shift j _ ih => exact .shift j ih

theorem Align.fuel (z : Align M s₀ C p t) : ∃ n, Fuel M s₀ C p t n := by
  induction z with
  | fresh => exact ⟨_,.fresh _ _⟩
  | done _ ih => obtain ⟨_,k⟩ := ih; exact ⟨_,.done k⟩
  | split _ _ ih jh =>
    obtain ⟨_,l⟩ := ih
    obtain ⟨_,r⟩ := jh
    exact ⟨_,.split l r⟩
  | silent f x _ ih => obtain ⟨_,k⟩ := ih; exact ⟨_,.silent f x k⟩
  | left j g _ ih => obtain ⟨_,k⟩ := ih; exact ⟨_,.left j g k⟩
  | right j g e _ ih => obtain ⟨_,k⟩ := ih; exact ⟨_,.right j g e k⟩
  | shift j _ ih => obtain ⟨_,k⟩ := ih; exact ⟨_,.shift j k⟩

theorem Fuel.start (g : Via N p t 1 (M.fork h) n) :
    Fuel M (.root h) bud p t n := by
  suffices ∀ {q u k}, Via N p t q u n → Fuel M (.root h) bud q u k →
      Fuel M (.root h) bud p t (k+n) by
    simpa using this g (Fuel.split (.fresh h false) (.fresh h true))
  clear g
  intro q u k a b
  unfold Via at a
  generalize hw : ([] : List Event) = w at a
  induction a with
  | done => exact b
  | hop m e _ ih => exact .silent m e (ih b hw)
  | left j g _ ih => exact .left j g (ih b hw)
  | right j g e _ ih => exact .right j g e (ih b hw)
  | commit => contradiction
  | reset j _ ih => exact .shift j (ih b hw)

def Protocol.Timed (M : Protocol N X) (f : X → Bool → Nat) :=
  ∀ h d, Via N 3 (M.body h d ⋄ M.arg h) 1 (M.fork (M.next h d)) (f h d)

theorem Protocol.clock (ok : M.Simulates) : ∃ f, M.Timed f := by
  let f := fun h d => Classical.choose (ok h d)
  exact ⟨f,fun h d => Classical.choose_spec (ok h d)⟩

def target (M : Protocol N X) : Sector X → X
  | .root h => h
  | .arm h d => M.next h d

def price (f : X → Bool → Nat) : Sector X → Nat
  | .root _ => 0
  | .arm h d => f h d + 1

def cost (M : Protocol N X) (f : X → Bool → Nat) (s : Sector X) : Cut → Nat
  | empty => 0
  | node l r => price f s +
      cost M f (.arm (target M s) false) l + cost M f (.arm (target M s) true) r

theorem cost_arm (M : Protocol N X) (f : X → Bool → Nat) (h d)
    (ne : C ≠ empty) :
    cost M f (.arm h d) C = f h d + 1 + cost M f (.root (M.next h d)) C := by
  cases C with
  | empty => contradiction
  | node => simp [cost,price,target,Nat.add_assoc]

end Branch
end DepthS
