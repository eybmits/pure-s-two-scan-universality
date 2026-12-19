import DepthTape

/-! All snapshots, including the intermediate ones. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app

private theorem finite_bound (f : Nat → Nat) (i : Nat) :
    ∃ B, ∀ j ≤ i, f j < B := by
  induction i with
  | zero =>
    exact ⟨f 0+1, fun j le => by cases Nat.eq_zero_of_le_zero le; omega⟩
  | succ i ih =>
    obtain ⟨B,h⟩ := ih
    refine ⟨B+f (i+1)+1,fun j le => ?_⟩
    by_cases q : j=i+1
    · rw [q]; omega
    · have r := h j (by omega); omega

namespace Codebook
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
variable (e : Codebook Q Γ) (x : Tape Q Γ)

def heap (i : Nat) := Live.flow e.delta e.blank x i
def elapsed : Nat → Nat
  | 0 => 25
  | i+1 => tickCost e.slots (e.heap x i) (e.heap x (i+1)) + elapsed i

def expected (i : Nat) := e.emission (e.heap x i)
def history (i : Nat) := (List.range i).map (e.expected x)
def snapshot (j : Nat) := run e.slots 0 j (e.seed x)

@[simp] theorem length_history (i) : (e.history x i).length=i := by simp [history]
theorem history_succ (i) : e.history x (i+1) = e.history x i ++ [e.expected x i] := by
  simp [history,List.range_succ]

theorem prefixRoute (i : Nat) :
    Route e.slots 0 (e.seed x) (e.history x i) 25 (e.call (e.heap x i)) (e.elapsed x i) := by
  induction i with
  | zero => exact e.start x
  | succ i ih =>
    rw [e.history_succ]
    exact ih.comp (e.one (Live.flow_lib e.delta e.blank x i) (Live.flow_step e.delta e.blank x i))

theorem checkpoint (i : Nat) :
    ∃ n, (∀ j ≤ n, nf (e.snapshot x j)=false) ∧
      (∀ j < n, Honest e.slots 0 (e.snapshot x j) (e.snapshot x (j+1))) ∧
      Occ (e.call (e.heap x i)) (e.snapshot x n) ∧ scan (e.snapshot x n) = e.history x i := by
  obtain ⟨n,a,b,c,d⟩ := (e.prefixRoute x i).real (e.advancing _) (clean (e.noEvents _)).1
  rw [e.noEvents,List.append_nil] at d
  exact ⟨n,a,b,c,d⟩

theorem all_steps (j : Nat) : contract e.slots 0 (e.snapshot x j) = some (e.snapshot x (j+1)) ∧
    Honest e.slots 0 (e.snapshot x j) (e.snapshot x (j+1)) := by
  obtain ⟨B,h⟩ := finite_bound (fun k => (scan (e.snapshot x k)).length) j
  obtain ⟨n,a,b,_,endw⟩ := e.checkpoint x B
  have sm : j < n := by
    by_contra opposite
    have r := h n (by omega)
    rw [endw,e.length_history] at r
    omega
  exact ⟨always_step (a j (by omega)) e.slots 0 j rfl,b j sm⟩

theorem always (j : Nat) : contract e.slots 0 (e.snapshot x j) = some (e.snapshot x (j+1)) ∧
    scan (e.snapshot x j) <+: scan (e.snapshot x (j+1)) :=
  ⟨(e.all_steps x j).1,(e.all_steps x j).2.2.1⟩

theorem persistent {i j : Nat} (le : i ≤ j) :
    scan (e.snapshot x i) <+: scan (e.snapshot x j) := by
  induction le with
  | refl => exact List.prefix_refl _
  | step h ih => exact ih.trans (e.always x _).2

/-- All syntactic events on the entire current term occur in the right
order with their exact installed environments. -/
theorem exact_history (j : Nat) :
    scan (e.snapshot x j) = e.history x (scan (e.snapshot x j)).length := by
  obtain ⟨n,_,_,_,hn⟩ := e.checkpoint x (scan (e.snapshot x j)).length
  have eq : scan (e.snapshot x j) = scan (e.snapshot x n) := by
    have same : (scan (e.snapshot x n)).length = (scan (e.snapshot x j)).length := by
      rw [hn,e.length_history]
    rcases Nat.le_total j n with jn|nj
    · exact (e.persistent x jn).eq_of_length same.symm
    · exact ((e.persistent x nj).eq_of_length same).symm
  exact eq.trans hn

theorem all_later (k : Nat) : ∃ n, ∀ j ≥ n, e.history x k <+: scan (e.snapshot x j) := by
  obtain ⟨n,_,_,_,hn⟩ := e.checkpoint x k
  exact ⟨n, fun _ le => hn ▸ e.persistent x le⟩

theorem event_origin {j : Nat} {s : Event} (mem : s ∈ scan (e.snapshot x j)) :
    ∃ i < (scan (e.snapshot x j)).length, s = e.expected x i := by
  rw [e.exact_history x j] at mem
  obtain ⟨i,hi,eq⟩ := List.mem_map.mp mem
  exact ⟨i,List.mem_range.mp hi,eq.symm⟩

/-- A raw entry application at ANY subtree of ANY snapshot can only
have the label and the argument of a genuine source instruction. -/
theorem no_false_entry {j : Nat} {z k y : Term} (hz : nf z=true) (hk : nf k=true)
    (occ : Occ (entry z k ⋄ y) (e.snapshot x j)) :
    ∃ i < (scan (e.snapshot x j)).length,
      z = (e.expected x i).1 ∧ y = e.argument (e.heap x i) := by
  obtain ⟨i,hi,eq⟩ := e.event_origin x (entry_occ hz hk occ)
  exact ⟨i,hi,congrArg Prod.fst eq,congrArg Prod.snd eq⟩

theorem no_false_badge {j : Nat} {z y : Term} (hz : nf z=true)
    (occ : Occ (badge z ⋄ y) (e.snapshot x j)) :
    ∃ i < (scan (e.snapshot x j)).length,
      z = (e.expected x i).1 ∧ y = e.argument (e.heap x i) := by
  obtain ⟨i,hi,eq⟩ := e.event_origin x (badge_occ hz occ)
  exact ⟨i,hi,congrArg Prod.fst eq,congrArg Prod.snd eq⟩

theorem instruction (i : Nat) :
    let h := e.heap x i
    ∃ n, Occ (e.command h.focus.tag h.opposite.tag ⋄ e.argument h) (e.snapshot x n) := by
  let h := e.heap x i
  have path := (e.prefixRoute x i).thenVia (e.dispatch h (Live.flow_lib e.delta e.blank x i))
  have red : nf (e.command h.focus.tag h.opposite.tag ⋄ e.argument h) = false := by
    unfold command
    exact nf_redex ..
  have quiet : receipts (e.command h.focus.tag h.opposite.tag ⋄ e.argument h) = [] :=
    (entry_views (e.normal _ _) (plainAssemble (e.pFront _).normal _ _ _).normal
      (e.pArgument h).normal).1
  obtain ⟨n,_,_,occ,_⟩ := path.real red quiet
  exact ⟨n,occ⟩

/-- The count of completed applications is the program counter for this
theorem. The evaluator itself does not receive it. -/
def doneCount (j : Nat) := (receipts (e.snapshot x j)).length

theorem completed (j : Nat) :
    receipts (e.snapshot x j) = e.history x (e.doneCount x j) := by
  cases j with
  | zero =>
    have h := (e.start x).emptyReceipts (clean (e.noEvents _)).1 (e.advancing _)
    change receipts (e.seed x) = e.history x (receipts (e.seed x)).length
    rw [h.2]; rfl
  | succ j =>
    rw [doneCount,(e.all_steps x j).2.1]
    exact e.exact_history x j

theorem at_most_one (j : Nat) : (pending (e.snapshot x j)).length ≤ 1 := by
  rcases (e.all_steps x j).2.2.2 with ⟨g,_⟩|⟨_,_,_,g,_⟩ <;> simp [g]

theorem next_only {j : Nat} {z k y : Term} (hz : nf z=true) (hk : nf k=true)
    (occ : Occ (entry z k ⋄ y) (e.snapshot x j)) :
    let i := e.doneCount x j
    pending (e.snapshot x j)=[entry z k ⋄ y] ∧
    Strikes e.slots 0 (entry z k ⋄ y) (e.snapshot x j) (e.snapshot x (j+1)) ∧
    (z,y)=e.expected x i ∧ e.doneCount x (j+1)=i+1 := by
  have mem := pending_member hz hk occ
  rcases (e.all_steps x j).2.2.2 with h|⟨z',k',y',g,f,u⟩
  · rw [h.1] at mem; contradiction
  rw [g,List.mem_singleton] at mem
  have eq : z=z' ∧ k=k' ∧ y=y' := by
    simp [entry,badge,pair] at mem
    exact ⟨mem.1.1,mem.1.2,mem.2⟩
  obtain ⟨rfl,rfl,rfl⟩ := eq
  have len : (scan (e.snapshot x j)).length=e.doneCount x j+1 := by
    rw [u]; simp [doneCount]
  have hits := e.exact_history x j
  rw [len,e.history_succ,u,← e.completed x j] at hits
  have id := List.append_cancel_left hits
  refine ⟨g,f,List.cons.inj id |>.1,?_⟩
  change (receipts (e.snapshot x (j+1))).length = _
  rw [(e.all_steps x j).2.1,len]

end Codebook
end DepthS
