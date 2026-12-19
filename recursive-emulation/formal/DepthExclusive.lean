import DepthOrbit

/-! No label-injectivity hypothesis is needed. Even if every output label
is identical, the sole open command is the literal intended command. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
namespace Codebook
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
variable (e : Codebook Q Γ)
variable {x y t a b : Term}
local notation "Key" => Desc.Tag Q Γ
variable (v : Tape Q Γ)

def applied (i : Nat) :=
  let h := e.heap v i
  e.command h.focus.tag h.opposite.tag ⋄ e.argument h

theorem count_next (j : Nat) :
    e.doneCount v (j+1) = (scan (e.snapshot v j)).length :=
  congrArg List.length (e.all_steps v j).2.1

theorem count_mono {j k : Nat} (le : j ≤ k) : e.doneCount v j ≤ e.doneCount v k := by
  cases j with
  | zero =>
    have h := (e.start v).emptyReceipts (clean (e.noEvents _)).1 (e.advancing _)
    change (receipts (e.seed v)).length ≤ _
    rw [h.2]; exact Nat.zero_le _
  | succ j =>
    cases k with
    | zero => omega
    | succ k =>
      rw [e.count_next,e.count_next]
      exact (e.persistent v (show j≤k by omega)).length_le

/-- Index of the snapshot immediately before the ith command fires. -/
def fire (i : Nat) := dispatchCost e.slots (e.heap v i) + e.elapsed v i

theorem at_fire (i : Nat) :
    let j := e.fire v i
    e.doneCount v j = i ∧ pending (e.snapshot v j) = [e.applied v i] ∧
    e.doneCount v (j+1) = i+1 := by
  let h := e.heap v i
  have path := (e.prefixRoute v i).thenVia (e.dispatch h (Live.flow_lib e.delta e.blank v i))
  have red : nf (e.applied v i)=false := nf_redex ..
  have nz := e.normal h.focus.tag h.opposite.tag
  let f := e.written h.focus.tag h.opposite.tag
  let b := f.k == Kind.turn
  have nk := (plainAssemble (e.pFront f).normal e.slots (copies b)
    (mode b h.focus.tag.endAfter)).normal
  obtain ⟨quiet,_,words⟩ := entry_views nz nk (e.pArgument h).normal
  obtain ⟨j,when,_,_,occ,obs⟩ := path.timed red quiet
  change j=e.fire v i at when
  dsimp only
  rw [←when]
  have l : e.doneCount v (j+1)=i+1 := by
    rw [e.count_next]
    change scan (e.snapshot v j) = e.history v i ++ scan (e.applied v i) at obs
    rw [obs,show scan (e.applied v i)=[e.emission h] from words,
      List.length_append,e.length_history]; rfl
  have result := e.next_only v nz nk occ
  exact ⟨Nat.succ.inj (result.2.2.2.symm.trans l),result.1,l⟩

theorem exact_arrival (i : Nat) : ∃ j,
    e.doneCount v j = i ∧ pending (e.snapshot v j) = [e.applied v i] ∧
    e.doneCount v (j+1) = i+1 := ⟨_,e.at_fire v i⟩

theorem same_time {i j : Nat} (eq : e.doneCount v i=e.doneCount v j)
    (fi : e.doneCount v (i+1)=e.doneCount v i+1)
    (fj : e.doneCount v (j+1)=e.doneCount v j+1) : i=j := by
  rcases Nat.lt_trichotomy i j with h|h|h
  · have := e.count_mono v (show i+1 ≤ j from h); omega
  · exact h
  · have := e.count_mono v (show j+1 ≤ i from h); omega

/-- Look anywhere, including in the branches that the traversal has passed
over. Any applied instruction has to be the genuine one for the present
tick. The result identifies the entire redex, including the body and data. -/
theorem exclusive {j : Nat} {z k y : Term} (hz : nf z=true) (hk : nf k=true)
    (occ : Occ (entry z k ⋄ y) (e.snapshot v j)) :
    let i := e.doneCount v j
    entry z k ⋄ y = e.applied v i ∧
    pending (e.snapshot v j) = [e.applied v i] ∧
    Strikes e.slots 0 (e.applied v i) (e.snapshot v j) (e.snapshot v (j+1)) := by
  obtain ⟨p,h,_,l⟩ := e.next_only v hz hk occ
  obtain ⟨j',eq,r,f⟩ := e.exact_arrival v (e.doneCount v j)
  have time := e.same_time v eq (f.trans (congrArg Nat.succ eq.symm)) l
  subst j'
  have id := (List.cons.inj (p.symm.trans r)).1
  exact ⟨id,r,id ▸ h⟩

theorem exactly_once (i : Nat) :
    ∃! j, e.doneCount v j=i ∧ pending (e.snapshot v j)=[e.applied v i] := by
  obtain ⟨j,a,p,l⟩ := e.exact_arrival v i
  refine ⟨j,⟨a,p⟩,?_⟩
  rintro k ⟨b,g⟩
  rcases (e.all_steps v k).2.2.2 with ⟨none,_⟩|⟨z,c,x,_,_,eq⟩
  · rw [g] at none; contradiction
  have next : e.doneCount v (k+1)=e.doneCount v k+1 := by
    rw [e.count_next,eq]; simp [doneCount]
  exact e.same_time v (b.trans a.symm) next (by rw [a,l])

end Codebook
end DepthS
