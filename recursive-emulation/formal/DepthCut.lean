import DepthRoute

/-! A cut records visible action histories. The root is visible from
the start. One source move fills exactly one vacant child. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
namespace Branch
variable {X : Type} {N p q n : Nat} {t u v l r a b : Term}

inductive Cut
  | empty
  | node (left right : Cut)
  deriving DecidableEq

namespace Cut

def bud := node empty empty

def contains : Cut → List Bool → Bool
  | empty, _ => false
  | node _ _, [] => true
  | node l r, b::bs => contains (if b then r else l) bs

inductive Add : Cut → List Bool → Cut → Prop
  | here : Add empty [] bud
  | left {l r l' : Cut} {w : List Bool} : Add l w l' → Add (node l r) (false::w) (node l' r)
  | right {l r r' : Cut} {w : List Bool} : Add r w r' → Add (node l r) (true::w) (node l r')

def grow (c c' : Cut) := ∃ w, Add c w c'

variable {C D : Cut} {w : List Bool}

theorem Add.exact (h : Add C w D) (v : List Bool) :
    D.contains v = (decide (w=v) || C.contains v) := by
  induction h generalizing v with
  | here => cases v with
    | nil => rfl
    | cons b w => cases b <;> simp [bud,contains]
  | left _ ih =>
    cases v with
    | nil => rfl
    | cons b v => cases b <;> simp [contains,ih]
  | right _ ih =>
    cases v with
    | nil => rfl
    | cons b v => cases b <;> simp [contains,ih]

theorem Add.fresh (h : Add C w D) : C.contains w=false := by
  induction h with
  | here => rfl
  | left _ ih | right _ ih => exact ih

theorem absent {C : Cut} (h : C.contains []=false) : C=empty := by
  cases C with
  | empty => rfl
  | node => contradiction

theorem edge (parent : C.contains w=true) (d : Bool)
    (fresh : C.contains (w++[d])=false) : ∃ D, Add C (w++[d]) D := by
  induction w generalizing C with
  | nil =>
    cases C with
    | empty => contradiction
    | node l r =>
      cases d
      · have : l=empty := absent fresh
        subst l; exact ⟨_,.left .here⟩
      · have : r=empty := absent fresh
        subst r; exact ⟨_,.right .here⟩
  | cons b w ih =>
    cases C with
    | empty => contradiction
    | node l r =>
      cases b
      · obtain ⟨t,h⟩ := ih (C:=l) parent fresh
        exact ⟨_,.left h⟩
      · obtain ⟨t,h⟩ := ih (C:=r) parent fresh
        exact ⟨_,.right h⟩

theorem Add.parent (h : Add C w D) (hc : C ≠ empty) :
    ∃ v d, w=v++[d] ∧ C.contains v=true := by
  induction h with
  | here => contradiction
  | @left l r l' w m ih =>
    by_cases q : l=empty
    · subst l; cases m; exact ⟨[],false,rfl,rfl⟩
    obtain ⟨v,d,e,j⟩ := ih q
    exact ⟨false::v,d,by simp [e],j⟩
  | @right l r r' w m ih =>
    by_cases q : r=empty
    · subst r; cases m; exact ⟨[],true,rfl,rfl⟩
    obtain ⟨v,d,e,j⟩ := ih q
    exact ⟨true::v,d,by simp [e],j⟩

theorem ext (h : ∀ w, C.contains w=D.contains w) : C=D := by
  induction C generalizing D with
  | empty => exact (absent (h []).symm).symm
  | node l r ih jh =>
    cases D with
    | empty => have := h []; contradiction
    | node l' r' =>
      rw [ih (D:=l') (fun w => h (false::w)),jh (D:=r') (fun w => h (true::w))]

end Cut

/-- A finite compiler interface. The set X of represented source
configurations may itself be infinite. -/
structure Protocol (N : Nat) (X : Type) where
  next : X → Bool → X
  label : X → Bool → Term
  body : X → Bool → Term
  arg : X → Term
  labNF : ∀ h d, nf (label h d)=true
  bodyNF : ∀ h d, nf (body h d)=true
  argNF : ∀ h, nf (arg h)=true

variable (M : Protocol N X)

def Protocol.cmd (h : X) (d : Bool) := entry (M.label h d) (M.body h d)
def Protocol.fresh (h : X) (d : Bool) := M.cmd h d ⋄ M.arg h
def Protocol.fork (h : X) := M.fresh h false ⋄ M.fresh h true
def Protocol.stamp (h : X) (d : Bool) := badge (M.label h d) ⋄ M.arg h
def Protocol.item (h : X) (d : Bool) : Event := (M.label h d,M.arg h)

/-- Each chosen action leads silently to a fresh independent pair
of actions for the correct successor configuration. -/
def Protocol.Simulates := ∀ h d, ∃ n, Via N 3 (M.body h d ⋄ M.arg h) 1
    (M.fork (M.next h d)) n

inductive Sector (X : Type)
  | root (h : X)
  | arm (h : X) (d : Bool)

end Branch
end DepthS
