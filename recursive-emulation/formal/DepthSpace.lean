import DepthSharing

/-! The two descriptions of space count different things. Unfolding the
graph into a tree is exponentially expensive even at the call times. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app

theorem size_pad (n : Nat) (t : Term) : size t ≤ size (pad n t) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => simp only [pad,pair,size]; omega

theorem size_fan (n : Nat) (t : Term) : (n+1)*size t ≤ size (fan n t) := by
  induction n with
  | zero => simp [fan,pair,size]
  | succ n ih =>
    rw [Nat.succ_mul (n+1)]
    simp only [fan,pair,size]
    omega

theorem size_stored (N n : Nat) (h : 0<n) (t : Term) :
    10*size t ≤ size (stored N n t) := by
  have b := size_fan n (pad (N+94) t)
  have a := Nat.mul_le_mul_right (size (pad (N+94) t)) (show 2≤n+1 by omega)
  have c := size_pad 20 (fan n (pad (N+94) t))
  have d := size_fan 4 (pad 20 (fan n (pad (N+94) t)))
  have f := size_pad (N+94) t
  exact le_trans (by omega) (size_pad 2 _)

theorem size_box (a b u v : Term) : 3*size v ≤ size (box a b u v) := by
  simp only [box,pack,env,cell,pair,size]
  omega

namespace Codebook
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
variable (e : Codebook Q Γ)
variable (v : Tape Q Γ)

theorem grow_size (b : Bool) (m : Mark Q) (c : Γ) (u w : Desc Q Γ) :
    30*size (e.enc w) ≤ size (e.enc (.grown b m c u w)) := by
  have h := size_box e.outer (e.inner w.tag) (e.enc u) (e.enc w)
  have k := size_stored e.slots (copies b) (by cases b <;> decide)
    (e.saved w.tag (e.enc u) (e.enc w))
  simp only [saved,Device.saved,inner,outer,enc] at k h
  simp only [enc]
  rw [Device.enc,record,pair,size]
  unfold Device.saved
  rw [show e.device.slots=e.slots from rfl]
  omega

theorem growth (i : Nat) :
    30^i*size (e.enc (e.heap v 0).opposite) ≤ size (e.enc (e.heap v i).opposite) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',Nat.mul_assoc]
    refine le_trans (Nat.mul_le_mul_left 30 ih) ?_
    let h := e.heap v i
    let h' := e.heap v (i+1)
    have step : Heap.machineStep (Live.delta e.delta) e.blank h = some h' :=
      Live.flow_step e.delta e.blank v i
    obtain ⟨m,hm⟩ : ∃ m, h.opposite.mark = some m := by
      cases hm : h.opposite.mark with
      | none => simp [Heap.machineStep,hm] at step
      | some m => exact ⟨m,rfl⟩
    let j := e.delta m.state (h.focus.top.getD e.blank)
    have eq : Heap.advance h (j.moveRight != m.rightward) ⟨j.nextState,j.moveRight⟩ j.write = h' := by
      simpa [Heap.machineStep,hm,Live.delta,j] using step
    change 30*size (e.enc h.opposite) ≤ size (e.enc h'.opposite)
    rw [←eq]
    exact e.grow_size _ _ _ _ _

theorem flat_space (i : Nat) :
    30^i*size (e.enc (e.heap v 0).opposite) ≤ size (e.snapshot v (e.elapsed v i)) := by
  refine (e.growth v i).trans (le_trans ?_ (size_occ (e.call_timed v i).1))
  simp only [call,Device.call,cell,size,enc]
  omega

theorem shared_space (j : Nat) :
    (nodes (e.snapshot v j)).card ≤ (nodes (e.seed v)).card + 2*j := by
  exact shared_cost (v:=e.snapshot v) (fun i => innermost (e.all_steps v i).1)
    (l:=pad 25 (cell (e.enc (Heap.initial v).focus)))
    (r:=cell (e.enc (Heap.initial v).opposite)) rfl
    (by rw [nf_pad]; exact (plainCell (e.plain _).normal).normal)
    (plainCell (e.plain _).normal).normal j

theorem space_at_call (i : Nat) :
    (nodes (e.snapshot v (e.elapsed v i))).card ≤
    (nodes (e.seed v)).card + 2*(floorTime e.slots i+2*period e.slots*i) := by
  exact (e.shared_space v _).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (e.elapsed_bounds v i).2) _)

end Codebook
end DepthS
