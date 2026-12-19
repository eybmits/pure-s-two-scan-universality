import TimeMemory
import TimeTable
import TimeDepth
import StreamProbe

/-! A uniform quadratic upper bound for reading the first k ticks and
their tag alarms on every admissible sweep. -/
namespace Live.Timing
open TwoScans TwoScans.Term TwoScans.Frames TwoScans.Automata
open DirectMemory MultiwayFork DirectS Shield
open DirectMemory.Compiled (resultTag)
open DirectTerminal (clock)

variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
variable (tags : Tags Q Γ) (δ : Q → Γ → Instruction Q Γ) (blank : Γ)

theorem one {h h' : Heap Q Γ} {j : Nat} (lib : h.opposite.hasLibrary=true)
    (mv : Heap.machineStep (delta δ) blank h = some h')
    (dep : max (depth h.focus) (depth h.opposite) ≤ j) :
    let e := store tags δ blank
    Bound (e.call h) (successor tags.items.length (width tags)) (e.call h')
      (13*tags.items.length + 2*width tags + 126 + 60*j) := by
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
  have first := Timing.dispatch tags δ blank h
  dsimp only at first
  rw [key] at first
  have out := continuation e h.focus h.opposite turn st i.write
    (x:=cellG (e.enc new)) (by simp) lib
  have start : Bound (e.call h) R (e.next h) 2 := cell (e.ne _) (by simp)
  exact (start.comp ((seek e h lib).comp (first.comp out))).weaken (by omega)

variable (x : Tape Q Γ)
theorem calls (i : Nat) :
    Bound (input tags δ blank x) (iter (locate tags) i)
      (node tags δ blank (flow δ blank x i)) (budget tags.items.length (width tags) i) := by
  induction i with
  | zero =>
    rw [budget,Nat.zero_mul,Nat.mul_zero]
    exact Bound.id _
  | succ i ih =>
    rw [budget_next]
    exact ih.comp (one tags δ blank (flow_lib δ blank x i)
      (flow_step δ blank x i) (depth_at δ blank x i))

theorem queries (s : Sweep) (k t : Nat) (time : budget tags.items.length (width tags) k ≤ t)
    (i : Nat) (hi : i ≤ k) :
    query tags (s.atTime t (input tags δ blank x)) i = some (clock (tick δ blank) i x) := by
  obtain ⟨d,hd,l,ok⟩ := calls tags δ blank x i s
  have le := hd.trans ((budget_mono _ _ hi).trans time)
  rw [← Nat.add_sub_of_le le,query,sampleTape,ok,Option.bind_some]
  exact readCall_reach (store tags δ blank) (flow_rep δ blank x i) (s.later _ _)

open DirectCertified (symbols)
open DirectOutput (Physical SourceTape)
open Live.Stream
variable {P : Type} [FinStates P] [DecidableEq P]
def deadline (P : Type) [FinStates P] [DecidableEq P] (k : Nat) :=
  let n := (symbols P).items.length
  budget n (width (symbols P)) k + (4*n+10)

theorem stream (δ : Physical P → UniversalPost.Cell → Instruction (Physical P) UniversalPost.Cell)
    (x : SourceTape P) (s : Sweep) (k t : Nat) (time : deadline P k ≤ t)
    (i : Nat) (hi : i ≤ k) :
    traceAt P (s.atTime t (input (symbols P) δ default x)) i = ideal δ x i := by
  let h := flow δ default x i
  have link := LateLink.iter_link
    (configs := fun j => node (symbols P) δ default (flow δ default x j))
    (recursive_step (symbols P) δ default x) i
  have fire := (calls (symbols P) δ default x i).comp
    (Timing.alarm_on (store (symbols P) δ default) h)
  obtain ⟨d,hd,l,hit⟩ := fire s
  have le : d ≤ t := hd.trans ((Nat.add_le_add_right (budget_mono _ _ hi) _).trans time)
  rw [← Nat.add_sub_of_le le]
  obtain ⟨v,hv,lit⟩ := Option.bind_eq_some_iff.mp (hit (t-d))
  exact Option.bind_eq_some_iff.mpr ⟨v,hv,
    (lamp_iff δ h (link.sound (s.later _ _) hv) _).mpr
      ⟨Option.isSome_iff_exists.mpr ⟨_,lit⟩,display_flow δ x i⟩⟩

end Live.Timing
