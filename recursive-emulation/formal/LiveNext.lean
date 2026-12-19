import LiveMemory
import LiveTable
namespace Live
open TwoScans TwoScans.Term TwoScans.Frames
open DirectMemory MultiwayFork DirectS Shield
open MultiwayObstruction (Reach)
local infixl:70 " ⋄ " => Term.app
variable {a b c d t u v w l r x y : Term}
open DirectMemory.Compiled (marker)
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

def seek := R ⊙ₗ R ⊙ₗ R ⊙ₗ L ⊙ₗ library ⊙ₗ L
def successor (n m : Nat) := R ⊙ₗ seek ⊙ₗ drive n m ⊙ₗ continueS

theorem Store.seek (e : Store Q Γ) (h : Heap Q Γ) (has : h.opposite.hasLibrary=true) :
    LateLink (e.next h) Live.seek (e.tab ⋄ e.arg h) := by
  let m := cellG (e.enc h.opposite)
  let j := pair (e.enc h.opposite) (e.ctx h)
  have hm : nf m=true := by simp [m]
  have hj : nf j=true := by simp [j]
  have r1 := cell (e.ne h.opposite) (e.nc h)
  have r2 := rgt (e.ne h.focus) hm hj (e.he _)
  have r3 := cell (e.ne h.opposite) hj
  have r4 := lft (e.ne h.opposite) (e.nc h) (e.na h) (e.he _)
  have r5 := e.library h.opposite (e.na h) has
  have r6 := lft e.normal (show nf (cellG e.zero)=true by simp) (e.na h) e.hot
  exact r1.late.comp (r2.late.comp (r3.late.comp (r4.late.comp (r5.comp r6.late))))

open DirectMemory.Compiled (resultTag)
variable (tags : Tags Q Γ) (δ : Q → Γ → Instruction Q Γ) (blank : Γ)
theorem one_step {h h' : Heap Q Γ} (lib : h.opposite.hasLibrary=true)
    (mv : Heap.machineStep (delta δ) blank h = some h') :
    let e := store tags δ blank
    LateLink (e.call h) (successor tags.items.length (width tags)) (e.call h') := by
  let e := store tags δ blank
  obtain ⟨m,hm⟩ : ∃ m, h.opposite.mark = some m := by
    cases hm : h.opposite.mark with
    | none => simp [Heap.machineStep,hm] at mv
    | some m => exact ⟨m,rfl⟩
  let i := δ m.state (h.focus.top.getD blank)
  let turn := i.moveRight != m.rightward
  let st : Mark Q := ⟨i.nextState,i.moveRight⟩
  let new := Desc.grown turn st i.write h.focus h.opposite
  have eq : Heap.advance h turn st i.write = h' := by
    simpa [Heap.machineStep,hm,delta,i,turn,st] using mv
  subst h'
  have key : resultTag (delta δ) blank (h.focus.tag,h.opposite.tag) = new.tag := by
    rw [show new.tag = Desc.newTag turn st i.write h.focus.tag h.opposite.tag from Desc.tag_grown ..]
    simp [resultTag,Desc.tag,hm,delta,turn,st,i]
  have first := Live.dispatch tags δ blank h
  dsimp only at first
  rw [key] at first
  have out := e.continuation h.focus h.opposite turn st i.write
    (x:=cellG (e.enc new)) (by simp) lib
  have a : Link (e.call h) R (e.next h) :=
    Live.project true (e.launch h) (hot_cap _)
  exact a.late.comp ((e.seek h lib).comp (first.late.comp out))

def locate (tags : Tags Q Γ) := successor tags.items.length (width tags)
def node (h) := (store tags δ blank).call h
def input (x : Tape Q Γ) := node tags δ blank (Heap.initial x)
theorem recursive_step (x : Tape Q Γ) (i : Nat) :
    LateLink (node tags δ blank (flow δ blank x i)) (locate tags)
      (node tags δ blank (flow δ blank x (i+1))) :=
  one_step tags δ blank (flow_lib δ blank x i) (flow_step δ blank x i)
end Live
