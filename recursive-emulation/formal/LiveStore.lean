import LiveWire
import LiveTrace
namespace Live
open TwoScans TwoScans.Term TwoScans.Frames
open DirectMemory MultiwayFork DirectS Shield
open MultiwayObstruction (Reach)
local infixl:70 " ⋄ " => Term.app
variable {a b c d t u v w l r x y : Term}
open DirectMemory.Compiled (marker)
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

def segV := [false,false,false]
def segU := [true,true,true,true,false,false,true,false]
def mask {α : Type} [DecidableEq α] (l : Alphabet α) (key : α) :=
  l.items.map fun i => decide (i = key)

/-- Five structural actions and three output actions, encoded as gates. -/
def lamps (k : Desc.Tag Q Γ) (exhausted : Bool) : List Bool :=
  let base := k.k == .base || k.k == .baseEmpty
  let turn := k.k == .turn
  [base,!base,base,k.k == .straight,turn, turn,!turn && exhausted,!turn && !exhausted]

def head (tags : Tags Q Γ) (k : Desc.Tag Q Γ) (exhausted : Bool) :=
  pair (strip segV (mask tags k)) (pair (strip segU (mask tags k))
    (pair (strip [] (lamps k exhausted)) (s ⋄ marker tags k)))

@[simp] theorem head_nf (tags : Tags Q Γ) (k : Desc.Tag Q Γ) (z) :
    nf (head tags k z) = true := by simp [head,Compiled.marker]
theorem head_hot (tags : Tags Q Γ) (k : Desc.Tag Q Γ) (z) :
    Hot (head tags k z) := hot_pair (strip_hot _ _) _

def pack (cmd h : Term) := pair cap (pair cmd h)
@[simp] theorem nf_pack (cmd h : Term) : nf (pack cmd h) = (nf cmd && nf h) := by
  simp [pack]
theorem hot_pack (cmd h) : Hot (pack cmd h) := hot_pair hot_cap _

structure Store (Q Γ : Type) [DecidableEq Q] [DecidableEq Γ] where
  tags : Tags Q Γ
  tab : Term
  normal : nf tab=true
  hot : Hot tab
  second : Desc.Tag Q Γ → Term
  leaf : Desc.Tag Q Γ → Desc.Tag Q Γ → Term
  ns : ∀ i, nf (second i)=true
  nl : ∀ i j, nf (leaf i j)=true
  hs : ∀ i, Hot (second i)
  hl : ∀ i j, Hot (leaf i j)

namespace Store
attribute [simp] ns nl normal
variable (e : Store Q Γ)
def zero := pair (head e.tags (Desc.zero : Desc Q Γ).tag false) s
def lib := pair e.tab (cellG e.zero)
def enc (e : Store Q Γ) : Desc Q Γ → Term
  | .zero => e.zero
  | w@(.baseEmpty _) => pair (head e.tags w.tag false) (pair e.lib (cellG e.zero))
  | w@(.base _ _ t) => pair (head e.tags w.tag false) (pair e.lib (cellG (e.enc t)))
  | w@(.grown _ _ _ a b) =>
    pair (head e.tags w.tag a.tailEmpty)
      (pack (e.leaf a.tag b.tag) (pack (e.second b.tag) (envG (e.enc a) (e.enc b))))

def call (h : Heap Q Γ) := cellG (e.enc h.focus) ⋄ cellG (e.enc h.opposite)
def ctx (h : Heap Q Γ) := pair (e.enc h.focus) (cellG (e.enc h.opposite))
def arg (h : Heap Q Γ) := envG (e.enc h.focus) (e.enc h.opposite)
def next (h : Heap Q Γ) := cellG (e.enc h.opposite) ⋄ e.ctx h
def box (a b : Desc Q Γ) :=
  pack (e.leaf a.tag b.tag) (pack (e.second b.tag) (envG (e.enc a) (e.enc b)))

@[simp] theorem nz : nf e.zero=true := by simp [zero]
@[simp] theorem nlib : nf e.lib=true := by simp [lib]
@[simp] theorem ne (u) : nf (e.enc u)=true := by
  induction u <;> simp [enc, *]
@[simp] theorem nc (h) : nf (e.ctx h)=true := by simp [ctx]
@[simp] theorem na (h) : nf (e.arg h)=true := by simp [arg]
@[simp] theorem nb (a b) : nf (e.box a b)=true := by simp [box]
theorem he (u) : Hot (e.enc u) := by
  cases u <;> exact hot_pair (head_hot _ _ _) _
theorem hlib : Hot e.lib := hot_pair e.hot _
theorem launch (h) : Forced (e.call h) ((cap ⋄ e.ctx h) ⋄ e.next h) :=
  force_cell (e.ne _) (by simp)

end Store
end Live
