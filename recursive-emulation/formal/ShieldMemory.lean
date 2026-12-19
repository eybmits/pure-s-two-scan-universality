import ShieldRoute
namespace Shield
open TwoScans TwoScans.Term TwoScans.Frames DirectS
open MultiwayObstruction (Reach)
open DirectMemory MultiwayFork
local infixl:70 " ⋄ " => Term.app
open MultiwayProduct (SetOfWords History)
open DirectMemory.Compiled (Key marker resultTag directory address)
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]


structure Book (Q Γ : Type) [DecidableEq Q] [DecidableEq Γ] where
  tags : Tags Q Γ
  tab : Term
  normal : nf tab=true
  hot : Hot tab

namespace Book
def zero (e : Book Q Γ) := descG (marker e.tags (Desc.zero : Desc Q Γ).tag) s
def lib (e : Book Q Γ) := pair e.tab (cellG e.zero)
def enc (e : Book Q Γ) : Desc Q Γ → Term
  | .zero => e.zero
  | w@(.baseEmpty _) => descG (marker e.tags w.tag) (pair e.lib (cellG e.zero))
  | w@(.base _ _ t) => descG (marker e.tags w.tag) (pair e.lib (cellG (e.enc t)))
  | w@(.grown _ _ _ a b) => descG (marker e.tags w.tag) (envG (e.enc a) (e.enc b))

def call (e : Book Q Γ) (h : Heap Q Γ) := cellG (e.enc h.focus) ⋄ cellG (e.enc h.opposite)
def ctx (e : Book Q Γ) (h : Heap Q Γ) := pair (e.enc h.focus) (cellG (e.enc h.opposite))
def arg (e : Book Q Γ) (h : Heap Q Γ) := envG (e.enc h.focus) (e.enc h.opposite)
def next (e : Book Q Γ) (h : Heap Q Γ) := cellG (e.enc h.opposite) ⋄ e.ctx h
def key (h : Heap Q Γ) : Key Q Γ := (h.focus.tag,h.opposite.tag)
variable (e : Book Q Γ)
@[simp] theorem nz : nf e.zero=true := by simp [zero,Compiled.marker]
@[simp] theorem nl : nf e.lib=true := by simp [lib,e.normal]
@[simp] theorem ne (u) : nf (e.enc u)=true := by
  induction u <;> simp [enc,Compiled.marker, *]
@[simp] theorem nc (h) : nf (e.ctx h)=true := by simp [ctx]
@[simp] theorem na (h) : nf (e.arg h)=true := by simp [arg]
theorem he (u) : Hot (e.enc u) := by cases u <;> exact hot_desc _ _
theorem hl : Hot e.lib := hot_pair e.hot _

theorem peek_enc (u) : peek e.tags (e.enc u) = some u.tag := by
  cases u <;> exact Decode.lookup_marker _ _
theorem key_read (h) {l} (r : Reach (cap ⋄ e.ctx h) l) : keyOf e.tags l = some (key h) := by
  unfold keyOf
  rw [old_stable (e.nc h) r]
  change (do return (← peek e.tags (e.enc h.focus), ← peek e.tags (e.enc h.opposite))) = _
  rw [e.peek_enc,e.peek_enc]; rfl

theorem launch (h) : Forced (e.call h) ((cap ⋄ e.ctx h) ⋄ e.next h) :=
  force_cell (e.ne _) (by simp)

theorem env3 (u v : Desc Q Γ) {x} (hx : nf x=true) (side : Bool) (op : Op Q Γ) :
    Route (envG (e.enc u) (e.enc v) ⋄ x) (read e.tags ([true,true,side],op))
      ((if side then cellG (e.enc v) else e.enc u) ⋄ x) (read e.tags ([],op)) := by
  apply Route.comp (goPair e.tags (e.ne v) (by simp) hx (e.he v) true [true,side] op)
  apply Route.comp (goPair e.tags (e.ne v) (by simp) hx (e.he v) true [side] op)
  cases side <;> exact goPair e.tags (e.ne u) (by simp) hx (e.he u) _ [] op

def libExit (target : Option (Key Q Γ)) : Mode Q Γ :=
  match target with
  | none => ([true],.check)
  | some a => ([false],.fork a)

theorem library (v : Desc Q Γ) (goal : Option (Key Q Γ)) {x}
    (hx : nf x=true) (has : v.hasLibrary=true) :
    Route (e.enc v ⋄ x) (read e.tags ([],.lib goal)) (e.lib ⋄ x) (read e.tags (libExit goal)) := by
  induction v with
  | zero => contradiction
  | baseEmpty m | base m _ _ _ =>
    cases goal <;>
      apply Route.comp (goTag e.tags (.lib _) (by trivial) _ (by simp) hx) <;>
      exact goPair e.tags e.nl (by simp) hx e.hl false _ _
  | grown b m c u v _ hv =>
    apply Route.comp (goTag e.tags (.lib goal) (by trivial) _ (by simp) hx)
    have r := goPair e.tags (b:=pair (e.enc v) (pair (e.enc u) (cellG (e.enc v)))) (e.ne v) (by simp) hx
      (e.he v) false [] (.lib goal)
    cases b <;> exact r.comp (hv has)

theorem pop (u : Desc Q Γ) {x} (hx : nf x=true) (has : u.tailEmpty=false) :
    Route (e.enc u ⋄ x) (read e.tags ([],.pop)) (cellG (e.enc u.tail) ⋄ x) (read e.tags cp) := by
  induction u with
  | zero | baseEmpty => contradiction
  | base m a t _ =>
    have ht : t.empty=false := has
    simp only [Desc.tail, Desc.canonical, ht, Bool.false_eq_true, ↓reduceIte]
    apply Route.comp (goTag e.tags .pop (by trivial) _ (by simp) hx)
    exact goPair e.tags e.nl (by simp) hx e.hl true [] .check
  | grown b m c u v hu _ =>
    cases b with
    | false =>
      have ht : v.empty=false := has
      simp only [Desc.tail, Desc.canonical, ht, Bool.false_eq_true, ↓reduceIte]
      apply Route.comp (goTag e.tags .pop (by trivial) _ (by simp) hx)
      exact e.env3 u v hx true .check
    | true =>
      apply Route.comp (goTag e.tags .pop (by trivial) _ (by simp) hx)
      exact (e.env3 u v hx false .pop).comp (hu has)

theorem continuation (u v : Desc Q Γ) (b : Bool) (m : Mark Q) (c : Γ) {x}
    (hx : nf x=true) (has : v.hasLibrary=true) :
    Route (envG (e.enc u) (e.enc v) ⋄ x)
      (read e.tags (afterTag (.built u.tailEmpty) (Desc.grown b m c u v).tag))
      (cellG (e.enc (if b then v else u.tail)) ⋄ x) (read e.tags cp) := by
  cases b with
  | true => exact e.env3 u v hx true .check
  | false =>
    cases ht : u.tailEmpty with
    | false => exact (e.env3 u v hx false .pop).comp (e.pop u hx ht)
    | true =>
      rw [Desc.tail_eq_zero ht]
      apply Route.comp (goPair e.tags (e.ne v) (by simp) hx (e.he v) false [] (.lib none))
      exact (e.library v none hx has).comp (goPair e.tags e.normal (by simp) hx e.hot true [] .check)

theorem seek (h : Heap Q Γ) (has : h.opposite.hasLibrary=true) :
    Route (e.next h) (read e.tags (goKey (key h)))
      (e.tab ⋄ e.arg h) (read e.tags ([],.fork (key h))) := by
  let op : Op Q Γ := .lib (some (key h))
  let m := cellG (e.enc h.opposite)
  let j := pair (e.enc h.opposite) (e.ctx h)
  have hm : nf m=true := by simp [m]
  have hj : nf j=true := by simp [j]
  have r1 := goCell e.tags (e.ne h.opposite) (e.nc h) [true,true,false] op
  have r2 := goPair e.tags (e.ne h.focus) hm hj (e.he _) true [true,false] op
  have r3 := goCell e.tags (e.ne h.opposite) hj [false] op
  have r4 := goPair e.tags (e.ne h.opposite) (e.nc h) (e.na h) (e.he _) false [] op
  have r5 := e.library h.opposite (some (key h)) (e.na h) has
  have r6 := goPair e.tags e.normal (show nf (cellG e.zero)=true by simp) (e.na h) e.hot false [] (.fork (key h))
  exact ((((r1.comp r2).comp r3).comp r4).comp r5).comp r6
end Book
end Shield
