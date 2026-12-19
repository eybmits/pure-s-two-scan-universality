import DepthTwins

/-! Composition of the silent continuation with the common lookup.
The input tape and the transition tables occur only in the seed. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
namespace Branch
variable {X : Type} {N p q n : Nat} {t u v l r a b : Term}
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
local notation "Key" => Desc.Tag Q Γ
open DirectMemory.Compiled (resultTag)
namespace Twins
variable (e : Twins Q Γ)

theorem body_call (c : Config Q Γ) (d : Bool) :
    ∃ n, Via e.N₀ 3 (e.body c d ⋄ e.board.argument c.heap) 25
        (e.board.call (e.next c d).heap) n := by
  let y := e.instruction c d
  let b := e.turns c d
  let m : Mark Q := ⟨y.nextState,y.moveRight⟩
  let w := Desc.grown b m y.write c.heap.focus c.heap.opposite
  have tr : (w.tag.k == Kind.turn) = b := by
    have aux (flag : Bool) :
        ((Desc.grown flag m y.write c.heap.focus c.heap.opposite).tag.k == Kind.turn)=flag := by
      cases flag <;> rfl
    exact aux b
  have pre : priority e.N₀ (mode b c.heap.focus.tailEmpty)=true := by
    cases b <;> cases c.heap.focus.tailEmpty <;> depth_choice
  have post : strictL e.N₀ (mode b c.heap.focus.tailEmpty+1) := by
    cases b <;> cases c.heap.focus.tailEmpty <;> depth_choice
  have g := install (e.board.pFront w.tag) (e.board.pArgument c.heap) (copies b) pre post
  have eq : e.tag c d=w.tag := e.written c d
  simp only [body,eq,tr]
  exact ⟨_,g.comp (e.board.resume c.heap b m y.write)⟩

theorem simulates : e.protocol.Simulates := by
  intro c d
  obtain ⟨_,first⟩ := e.body_call c d
  obtain ⟨_,last⟩ := e.fork_call (e.next c d)
  exact ⟨_,first.comp last⟩

def seed (x : Tape Q Γ) := e.board.seed x

theorem start (x : Tape Q Γ) : Align e.protocol (.root (initial x)) Cut.bud 0 (e.seed x) := by
  obtain ⟨_,last⟩ := e.fork_call (initial x)
  exact Align.start ((e.board.start x).comp last)

def steps (e : Twins Q Γ) (x : Tape Q Γ) : List Bool → Tape Q Γ
  | [] => x
  | d::w => e.steps (Live.tick (e.book d).delta (e.book d).blank x) w

theorem follow (x : Tape Q Γ) (w : List Bool) :
    (e.protocol.follow (initial x) w).tape=e.steps x w := by
  suffices ∀ c : Config Q Γ, (e.protocol.follow c w).tape=e.steps c.tape w from this (initial x)
  intro c
  induction w generalizing c with
  | nil => rfl
  | cons d w ih =>
    rw [Protocol.follow,ih,steps]
    rfl

theorem exact_source (x : Tape Q Γ) (w : List Bool) (d : Bool) :
    let c := e.protocol.follow (initial x) w
    c.heap.Represents (e.steps x w) ∧
    (e.next c d).heap.Represents (e.steps x (w++[d])) := by
  have h := (e.protocol.follow (initial x) w).rep
  rw [e.follow x w] at h
  refine ⟨h,?_⟩
  have step (c : Config Q Γ) :
      e.protocol.follow c (w++[d])=e.next (e.protocol.follow c w) d := by
    clear h
    induction w generalizing c with
    | nil => rfl
    | cons b w ih => rw [List.cons_append,Protocol.follow,Protocol.follow,ih]
  have z := (e.protocol.follow (initial x) (w++[d])).rep
  rw [e.follow,step] at z
  exact z

end Twins
end Branch
end DepthS
