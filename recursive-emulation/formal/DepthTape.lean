import DepthLookup

/-! Continuation of the machine after one write. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
def popDepth {Q Γ} : Desc Q Γ → Nat
  | .grown true _ _ u _ => popDepth u + 1
  | .grown false _ _ _ _ => 1
  | _ => 0

def resumeCost {Q Γ} (N : Nat) (h : Heap Q Γ) (turn : Bool) :=
  if turn then N+127 else if h.focus.tailEmpty then 21 else
    period N * popDepth h.focus + N + 145

def submitCost {Q Γ} (N : Nat) (h : Heap Q Γ) (turn : Bool) :=
  if turn then 3*N+407+period N else if h.focus.tailEmpty then 3*N+416 else
    3*N+416+period N*(popDepth h.focus+1)

def tickCost {Q Γ} (N : Nat) (h h' : Heap Q Γ) :=
  submitCost N h (h'.opposite.kind == Kind.turn) + dispatchCost N h

namespace Device
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
variable (e : Device Q Γ)
variable {x y t a b : Term}
local notation "Key" => Desc.Tag Q Γ

theorem pop (u : Desc Q Γ) (more : u.tailEmpty=false) (nx : nf x=true) :
    Via e.slots 16 (e.enc u ⋄ x) 25 (cell (e.enc u.tail) ⋄ x) (period e.slots * popDepth u + 9) := by
  induction u with
  | zero | baseEmpty => contradiction
  | base m c u =>
    have eq : (Desc.base m c u).tail = u := by
      change u.empty = false at more
      simp [Desc.tail,Desc.canonical,more]
    rw [eq]
    have f := plainCell (e.plain u).normal
    have a := preferR (N:=e.slots) (d:=16) (by depth_choice)
      (e.pFront (Desc.base m c u).tag) (e.pLibrary.pairing (f.padAll 7).normal) nx
    have b := preferR (N:=e.slots) (d:=17) (by depth_choice) e.pLibrary (f.padAll 7) nx
    exact a.comp (b.comp (delay e.slots 18 7 f.normal nx))
  | grown b m c u v ih _ =>
    have ps := e.pSaved v.tag (e.plain u) (e.plain v)
    cases b with
    | true =>
      have first := popTurn (N:=e.slots) (e.pFront (Desc.grown true m c u v).tag) ps nx
      have second := oldFocus (N:=e.slots) e.pOuter (e.pInner v.tag) (e.plain u) (e.plain v) nx
      exact (first.comp (second.comp (ih more))).cost (by
        rw [popDepth,Nat.mul_succ]; unfold period; omega)
    | false =>
      have eq : (Desc.grown false m c u v).tail = v := by
        change v.empty=false at more
        simp [Desc.tail,Desc.canonical,more]
      rw [eq]
      have first := popStraight (N:=e.slots) (e.pFront (Desc.grown false m c u v).tag) ps nx
      exact (first.comp (oldCell e.pOuter (e.pInner v.tag) (e.plain u) (e.plain v) nx)).cost
        (by rw [popDepth,Nat.mul_one]; unfold period; omega)

theorem exhausted (i : Key) (pt : Plain t) (nx : nf x=true) :
    Via e.slots 4 (pair (e.front i) t ⋄ x) 25 (cell e.zero ⋄ x) 21 := by
  have a := preferL (N:=e.slots) (d:=4) (by depth_choice) (e.pFront i) pt nx
  have g := plainCell e.pZero.normal
  have b := preferL (N:=e.slots) (d:=5) (by depth_choice) (g.padAll 19)
    (e.pPorts i) nx
  exact a.comp (b.comp (delay e.slots 6 19 g.normal nx))

theorem resume (h : Heap Q Γ) (b : Bool) (m : Mark Q) (c : Γ) :
    let w := Desc.grown b m c h.focus h.opposite
    Via e.slots (mode b h.focus.tailEmpty+2) (e.enc w ⋄ cell (e.enc w))
      25 (e.call (Heap.advance h b m c)) (resumeCost e.slots h b) := by
  let u := h.focus
  let v := h.opposite
  have ps := e.pSaved v.tag (e.plain u) (e.plain v)
  cases b with
  | true =>
    let w := Desc.grown true m c u v
    have nx := (plainCell (e.plain w).normal).normal
    have a := continueTurn (N:=e.slots) (e.pFront w.tag) ps nx
    exact (a.comp (oldCell e.pOuter (e.pInner v.tag) (e.plain u) (e.plain v) nx)).cost
      (by simp [resumeCost]; omega)
  | false =>
    let w := Desc.grown false m c u v
    have nx := (plainCell (e.plain w).normal).normal
    dsimp only [resumeCost,Bool.false_eq_true,↓reduceIte]
    cases ex : h.focus.tailEmpty with
    | false =>
      have a := continueStraight (N:=e.slots) (e.pFront w.tag) ps nx
      have b := oldFocus (N:=e.slots) e.pOuter (e.pInner v.tag) (e.plain u) (e.plain v) nx
      exact (a.comp (b.comp (e.pop u ex nx))).cost (by simp [u]; omega)
    | true =>
      change Via _ 4 _ 25 (cell (e.enc h.focus.tail) ⋄ cell (e.enc w)) 21
      rw [Desc.tail_eq_zero ex]
      exact e.exhausted w.tag (ps.stored e.slots 10) nx

end Device

namespace Codebook
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
variable (e : Codebook Q Γ)
local notation "Key" => Desc.Tag Q Γ

theorem submit (h : Heap Q Γ) (b : Bool) (m : Mark Q) (c : Γ)
    (written : e.written h.focus.tag h.opposite.tag =
      (Desc.grown b m c h.focus h.opposite).tag) :
    Route e.slots 2 (e.command h.focus.tag h.opposite.tag ⋄ e.argument h)
      [e.emission h] 25 (e.call (Heap.advance h b m c)) (submitCost e.slots h b) := by
  let w := Desc.grown b m c h.focus h.opposite
  have tr : (w.tag.k == Kind.turn) = b := by cases b <;> rfl
  have flag : h.focus.tag.endAfter = h.focus.tailEmpty := rfl
  have pre : priority e.slots (mode b h.focus.tailEmpty)=true := by
    cases b <;> cases h.focus.tailEmpty <;> depth_choice
  have post : strictL e.slots (mode b h.focus.tailEmpty+1) := by
    cases b <;> cases h.focus.tailEmpty <;> depth_choice
  have p := e.pFront w.tag
  have k := plainAssemble p.normal e.slots (copies b) (mode b h.focus.tailEmpty)
  have f := enter (N:=e.slots) (d:=2) (by depth_choice)
    (e.normal h.focus.tag h.opposite.tag) k.normal (e.pArgument h).normal
  have g := install p (e.pArgument h) (copies b) pre post
  simp only [command,written,show (Desc.grown b m c h.focus h.opposite).tag = w.tag from rfl,
    tr,flag]
  exact (f.thenVia (g.comp (e.device.resume h b m c))).cost (by
    cases b <;> cases ex : h.focus.tailEmpty <;>
      simp [device,mode,copies,resumeCost,submitCost,ex,Nat.mul_succ,period] <;> omega)

theorem one {h h' : Heap Q Γ} (lib : h.opposite.hasLibrary=true)
    (step : Heap.machineStep (Live.delta e.delta) e.blank h = some h') :
    Route e.slots 25 (e.call h) [e.emission h] 25 (e.call h') (tickCost e.slots h h') := by
  obtain ⟨m,hm⟩ : ∃ m, h.opposite.mark = some m := by
    cases hm : h.opposite.mark with
    | none => simp [Heap.machineStep,hm] at step
    | some m => exact ⟨m,rfl⟩
  let i := e.delta m.state (h.focus.top.getD e.blank)
  let b := i.moveRight != m.rightward
  let m' : Mark Q := ⟨i.nextState,i.moveRight⟩
  have eq : Heap.advance h b m' i.write = h' := by
    simpa [Heap.machineStep,hm,Live.delta,i,b,m'] using step
  subst h'
  have wr : e.written h.focus.tag h.opposite.tag =
      (Desc.grown b m' i.write h.focus h.opposite).tag := by
    rw [Desc.tag_grown]
    simp [written,Compiled.resultTag,Desc.tag,hm,Live.delta,i,b,m']
  have dir : ((Heap.advance h b m' i.write).opposite.kind == Kind.turn) = b := by
    cases b <;> rfl
  rw [tickCost,dir]
  exact (e.dispatch h lib).comp (e.submit h b m' i.write wr)

end Codebook
end DepthS
