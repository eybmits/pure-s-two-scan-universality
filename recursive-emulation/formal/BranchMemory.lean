import BranchPlug

/-! Exact access through memory. The gate is opened on the left,
while its sibling payload on the right remains unreduced. -/
namespace Live.Branch
open TwoScans TwoScans.Term TwoScans.Frames
open DirectMemory MultiwayFork DirectS Shield
open MultiwayObstruction (Reach)
open MultiwayCuts (pair_reach)
open Flow
local infixl:70 " ⋄ " => Term.app

variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

theorem gate_socket {x t : Term} {tags : Tags Q Γ} {key : Desc.Tag Q Γ} {i : Nat} {z : Bool}
    (hx : nf x=true) (ht : nf t=true) (k : (lamps key z)[i]? = some true) :
    Socket (pair (head tags key z) t ⋄ x) (Flow.take i) (t ⋄ x) := by
  let left := head tags key z ⋄ x
  have link := (to_lamps tags key z hx).comp ((strip_at k [] hx).comp (gate_on hx))
  obtain ⟨n,d⟩ := link.transfer inner
  let u := inner.atTime (n+0) left
  have r : Reach left u := inner.later _ _
  have hot : Dark u := (head_hot tags key z x).future r
  refine ⟨(u ⋄ ·),fun e => pair_reach .refl e,
     (force_pair (head_nf ..) ht hx).reach.trans (pair_reach r .refl),?_⟩
  intro v _
  have l : L (u ⋄ v) = some u := ite_eq_left hot
  have j : R (u ⋄ v) = some v := ite_eq_left hot
  have pr : probe i (u ⋄ v) = some (x ⋄ pair cap x) := by
    rw [probe,seq_assoc,seqS,l,Option.bind_some]
    exact d 0
  simp [Flow.take,pr,j]

theorem free_box : Free unpack :=
  Free.seq (Free.seq (Free.step _) (Free.step _))
    (Free.seq (Free.step _) (Free.step _))
theorem free_v : Free toV := Free.seq free_box (Free.step _)
theorem free_u : Free toU :=
  Free.seq free_box (Free.seq (Free.step _) (Free.seq (Free.step _) (Free.step _)))
theorem free_cell : Free toCell :=
  Free.seq free_box (Free.seq (Free.step _) (Free.seq (Free.step _) (Free.step _)))

variable (e : Store Q Γ)

theorem lib_socket (v : Desc Q Γ) {x} (hx : nf x=true) (has : v.hasLibrary=true) :
    Socket (e.enc v ⋄ x) Live.library (e.lib ⋄ x) := by
  induction v with
  | zero => contradiction
  | baseEmpty m | base m _ _ _ =>
    apply Socket.loop_done
    exact (gate_socket hx (by simp) rfl).comp (Socket.step (lft e.nlib (by simp) hx e.hlib))
  | grown b m c u v _ hv =>
    have on1 : Socket (e.enc (.grown b m c u v) ⋄ x) (Flow.take 1) (e.box u v ⋄ x) :=
      gate_socket hx (e.nb u v) (by cases b <;> rfl)
    apply Socket.loop_next _ (on1.comp (Free.socket (boxV e u v hx) free_v))
      (Shrink.thenS (small _) shrink_v) (hv has)
    exact Block.comp (Flow.off hx (e.nb u v) (by cases b <;> rfl)) _

theorem pop_socket (u : Desc Q Γ) {x} (hx : nf x=true) (has : u.tailEmpty=false) :
    Socket (e.enc u ⋄ x) popS (cellG (e.enc u.tail) ⋄ x) := by
  induction u with
  | zero | baseEmpty => contradiction
  | base m a t _ =>
    have ht : t.empty=false := has
    simp only [Desc.tail,Desc.canonical,ht,Bool.false_eq_true,↓reduceIte]
    apply Socket.loop_done
    exact Socket.altLeft ((gate_socket hx (by simp) rfl).comp
      (Socket.step (rgt e.nlib (by simp) hx e.hlib)))
  | grown b m c u v hu _ =>
    cases b with
    | false =>
      have ht : v.empty=false := has
      simp only [Desc.tail,Desc.canonical,ht,Bool.false_eq_true,↓reduceIte]
      apply Socket.loop_done
      apply Socket.altRight
      · exact Block.comp (Flow.off hx (e.nb u v) rfl) _
      · exact (gate_socket hx (e.nb u v) rfl).comp (Free.socket (boxCell e u v hx) free_cell)
    | true =>
      have on4 : Socket (e.enc (.grown true m c u v) ⋄ x) (Flow.take 4) (e.box u v ⋄ x) :=
        gate_socket hx (e.nb u v) rfl
      apply Socket.loop_next _ (on4.comp (Free.socket (boxU e u v hx) free_u))
        (Shrink.thenS (small _) shrink_u) (hu has)
      exact altOff (Block.comp (Flow.off hx (e.nb u v) rfl) _) (Block.comp (Flow.off hx (e.nb u v) rfl) _)

theorem cont_socket (u v : Desc Q Γ) (b : Bool) (m : Mark Q) (c : Γ) {x}
    (hx : nf x=true) (has : v.hasLibrary=true) :
    Socket (e.enc (.grown b m c u v) ⋄ x) Live.continueS
      (cellG (e.enc (if b then v else u.tail)) ⋄ x) := by
  cases b with
  | true =>
    exact Socket.altLeft ((gate_socket hx (e.nb u v) rfl).comp
      (Free.socket (boxCell e u v hx) free_cell))
  | false =>
    apply Socket.altRight
    · exact Block.comp (Flow.off hx (e.nb u v) rfl) _
    · cases ht : u.tailEmpty with
      | true =>
        rw [Desc.tail_eq_zero ht]
        apply Socket.altLeft
        exact (gate_socket hx (e.nb u v) (by rw [ht]; rfl)).comp
          ((Free.socket (boxV e u v hx) free_v).comp ((lib_socket e v hx has).comp
            (Socket.step (rgt e.normal (by simp) hx e.hot))))
      | false =>
        apply Socket.altRight
        · exact Block.comp (Flow.off hx (e.nb u v) (by rw [ht]; rfl)) _
        · exact (gate_socket hx (e.nb u v) (by rw [ht]; rfl)).comp
            ((Free.socket (boxU e u v hx) free_u).comp (pop_socket e u hx ht))

theorem seek_socket (h : Heap Q Γ) (has : h.opposite.hasLibrary=true) :
    Socket (e.next h) Live.seek (e.tab ⋄ e.arg h) := by
  let m := cellG (e.enc h.opposite)
  let j := pair (e.enc h.opposite) (e.ctx h)
  have hm : nf m=true := by simp [m]
  have hj : nf j=true := by simp [j]
  have r1 := Socket.step (cell (e.ne h.opposite) (e.nc h))
  have r2 := Socket.step (rgt (e.ne h.focus) hm hj (e.he _))
  have r3 := Socket.step (cell (e.ne h.opposite) hj)
  have r4 := Socket.step (lft (e.ne h.opposite) (e.nc h) (e.na h) (e.he _))
  have r5 := lib_socket e h.opposite (e.na h) has
  have r6 := Socket.step (lft e.normal (show nf (cellG e.zero)=true by simp) (e.na h) e.hot)
  exact r1.comp (r2.comp (r3.comp (r4.comp (r5.comp r6))))

variable (tags : Tags Q Γ) (δ : Rules Q Γ) (blank : Γ)

theorem dispatch_socket (h : Heap Q Γ) (lib : h.opposite.hasLibrary = true) :
    Socket (call tags δ blank h) (prepare tags.items.length (width tags))
      (joint tags δ blank h) := by
  let e := memory tags δ blank
  let i := h.focus
  let j := h.opposite
  have v := access (e.presentV i j) (e.na h) e.second e.ns e.hs
  have nk : nf (pack (e.second j.tag) (e.arg h))=true := by simp
  have u := access (e.presentU i j) nk (fun a => e.leaf a j.tag)
    (fun a => e.nl a j.tag) (fun a => e.hl a j.tag)
  have first : Link (e.call h) R (e.next h) :=
    Live.project true (e.launch h) (hot_cap _)
  exact (Socket.step first).comp ((seek_socket e h lib).comp (v.comp u))

open DirectMemory.Compiled (resultTag)
theorem arm_socket (a : Bool) {h h' : Heap Q Γ} (lib : h.opposite.hasLibrary=true)
    (mv : Heap.machineStep (delta (δ a)) blank h = some h') :
    Socket (arm tags δ blank h a) finish (call tags δ blank h') := by
  let e := memory tags δ blank
  obtain ⟨m,hm⟩ : ∃ m, h.opposite.mark = some m := by
    cases hm : h.opposite.mark with
    | none => simp [Heap.machineStep,hm] at mv
    | some m => exact ⟨m,rfl⟩
  let i := δ a m.state (h.focus.top.getD blank)
  let turn := i.moveRight != m.rightward
  let st : Mark Q := ⟨i.nextState,i.moveRight⟩
  let new := Desc.grown turn st i.write h.focus h.opposite
  have eq : Heap.advance h turn st i.write = h' := by
    simpa [Heap.machineStep,hm,delta,i,turn,st] using mv
  subst h'
  have key : resultTag (delta (δ a)) blank (h.focus.tag,h.opposite.tag) = new.tag := by
    rw [show new.tag = Desc.newTag turn st i.write h.focus.tag h.opposite.tag from Desc.tag_grown ..]
    simp [resultTag,Desc.tag,hm,delta,turn,st,i]
  have first := install (head_nf tags (resultTag (delta (δ a)) blank
    (h.focus.tag,h.opposite.tag)) h.focus.tailEmpty) (head_hot _ _ _) (e.nb h.focus h.opposite)
  rw [key] at first
  have out := cont_socket e h.focus h.opposite turn st i.write
    (x:=cellG (e.enc new)) (by simp) lib
  unfold arm leaf writeHead
  simp only [key]
  exact (Free.socket first Free.install).comp out

end Live.Branch
