import TimeBase
import LiveNext

/-! A sweep bound for the directory search and the continuation.
At each recursive step the inspected older descriptor has smaller
growth depth. A successful branch waits for its own lamp and payload.
The inactive branches are blocked at every reachable snapshot. -/
namespace Live.Timing
open TwoScans TwoScans.Term TwoScans.Frames
open DirectMemory MultiwayFork DirectS Shield
open MultiwayObstruction (Reach)
open Live.Flow (headPath probe alt altOff toCell toV toU unpack unwrap
  small shrink_v shrink_u)
local infixl:70 " ⋄ " => Term.app

variable {a b c t u x y : Term} {p q : Sel} {i j : Nat}
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

private theorem leftAlt (h : Bound a p b i) (g : Block a q) :
    Bound a (alt p q) b i := by
  apply Bound.agree h
  intro t rt
  cases e : p t <;> simp [alt,e,g rt]

private theorem rightAlt (h : Block a p) (g : Bound a q b i) :
    Bound a (alt p q) b i := by
  apply Bound.agree g
  intro t rt
  simp [alt,h rt]

private theorem loopDone (h : Bound a p b i) (g : Block a q) :
    Bound a (loop p q) b i :=
  Bound.agree h (fun rt => (loop_stop (g rt)).symm)

private theorem loopMore (no : Block a p) (h : Bound a q b i) (shr : Shrink q)
    (tail : Bound b (loop p q) c j) : Bound a (loop p q) c (i+j) := by
  apply Bound.agree (h.comp tail)
  intro t rt
  cases hm : q t with
  | none => simp [seqS,hm,loop_stop hm,no rt]
  | some z => simp [seqS,hm,loop_go (no rt) hm shr]

variable {tags : Tags Q Γ} {key : Desc.Tag Q Γ} {z : Bool}

private theorem toLamps (tags : Tags Q Γ) (k : Desc.Tag Q Γ) (z : Bool) (hx : nf x=true) :
    Bound (head tags k z ⋄ x) headPath (strip [] (lamps k z) ⋄ x) 3 := by
  exact (rgt (strip_nf _ _) (by simp [Compiled.marker]) hx (strip_hot _ _)).comp
    ((rgt (strip_nf _ _) (by simp [Compiled.marker]) hx (strip_hot _ _)).comp
      (lft (strip_nf _ _) (by simp [Compiled.marker]) hx (strip_hot _ _)))

private theorem light (hx : nf x=true) (ht : nf t=true) (k : (lamps key z)[i]? = some true) :
    Bound (pair (head tags key z) t ⋄ x) (probe i) (x ⋄ pair cap x) (i+8) := by
  have b := ((lft (head_nf tags key z) ht hx (head_hot _ _ _)).comp
    (toLamps _ _ _ hx)).comp ((strip_at k [] hx).comp (gate_on hx))
  refine b.weaken ?_
  simp only [List.length_nil]
  omega

theorem on (hx : nf x=true) (ht : nf t=true) (k : (lamps key z)[i]? = some true) :
    Bound (pair (head tags key z) t ⋄ x) (Flow.take i) (t ⋄ x) (i+9) := by
  intro f
  obtain ⟨j,hj,l,lamp⟩ := light (tags:=tags) hx ht k f
  obtain ⟨n,hn,a,read⟩ := rgt (head_nf tags key z) ht hx (head_hot _ _ _) f
  refine ⟨n+j,by omega,a+j,fun b => ?_⟩
  have signal := lamp (n+b)
  rw [show j+(n+b)=n+j+b by omega] at signal
  rw [Flow.take,signal,Nat.add_assoc,read,Nat.add_assoc]
  rfl

private theorem unbox (ha : nf a=true) (ht : nf t=true) (h : Hot a) (hx : nf x=true) :
    Bound (pack a t ⋄ x) unwrap (t ⋄ x) 2 :=
  (rgt nf_cap (by simp [ha,ht]) hx hot_cap).comp (rgt ha ht hx h)

variable (e : Store Q Γ)
section
variable (u v : Desc Q Γ)

private theorem openBox (hx : nf x=true) :
    Bound (e.box u v ⋄ x) unpack (envG (e.enc u) (e.enc v) ⋄ x) 4 :=
  (unbox (e.nl _ _) (by simp) (e.hl _ _) hx).comp
    (unbox (e.ns _) (by simp) (e.hs _) hx)

private theorem boxV (hx : nf x=true) :
    Bound (e.box u v ⋄ x) toV (e.enc v ⋄ x) 5 :=
  (openBox e u v hx).comp (lft (e.ne v) (by simp) hx (e.he v))

private theorem boxU (hx : nf x=true) :
    Bound (e.box u v ⋄ x) toU (e.enc u ⋄ x) 7 := by
  have a := rgt (e.ne v) (show nf (pair (e.enc v) (pair (e.enc u) (cellG (e.enc v))))=true by simp) hx (e.he _)
  have b := rgt (e.ne v) (show nf (pair (e.enc u) (cellG (e.enc v)))=true by simp) hx (e.he _)
  exact (openBox e u v hx).comp (a.comp (b.comp (lft (e.ne u) (by simp) hx (e.he u))))

private theorem boxCell (hx : nf x=true) :
    Bound (e.box u v ⋄ x) toCell (cellG (e.enc v) ⋄ x) 7 := by
  have a := rgt (e.ne v) (show nf (pair (e.enc v) (pair (e.enc u) (cellG (e.enc v))))=true by simp) hx (e.he _)
  have b := rgt (e.ne v) (show nf (pair (e.enc u) (cellG (e.enc v)))=true by simp) hx (e.he _)
  exact (openBox e u v hx).comp (a.comp (b.comp (rgt (e.ne u) (by simp) hx (e.he u))))

end

theorem library (v : Desc Q Γ) {x} (hx : nf x=true) (has : v.hasLibrary=true) :
    Bound (e.enc v ⋄ x) Live.library (e.lib ⋄ x) (10 + 15 * depth v) := by
  induction v with
  | zero => contradiction
  | baseEmpty m | base m _ _ _ =>
    apply loopDone
    · exact (on hx (by simp) rfl).comp (lft e.nlib (by simp) hx e.hlib)
    · exact Block.comp (Flow.off hx (by simp) rfl) _
  | grown b m c u v _ hv =>
    have on1 : Bound (e.enc (.grown b m c u v) ⋄ x) (Flow.take 1) (e.box u v ⋄ x) 10 :=
      on hx (e.nb u v) (by cases b <;> rfl)
    refine Bound.weaken (loopMore ?_ (on1.comp (boxV e u v hx))
      (Shrink.thenS (small _) shrink_v) (hv has)) ?_
    · exact Block.comp (Flow.off hx (e.nb u v) (by cases b <;> rfl)) _
    · rw [depth]; omega

theorem pop (u : Desc Q Γ) {x} (hx : nf x=true) (has : u.tailEmpty=false) :
    Bound (e.enc u ⋄ x) popS (cellG (e.enc u.tail) ⋄ x) (19 + 20 * depth u) := by
  induction u with
  | zero | baseEmpty => contradiction
  | base m a t _ =>
    have ht : t.empty=false := has
    simp only [Desc.tail,Desc.canonical,ht,Bool.false_eq_true,↓reduceIte]
    apply loopDone
    · apply leftAlt
      · exact ((on hx (by simp) rfl).comp (rgt e.nlib (by simp) hx e.hlib)).weaken (by omega)
      · exact Block.comp (Flow.off hx (by simp) rfl) _
    · exact Block.comp (Flow.off hx (by simp) rfl) _
  | grown b m c u v hu _ =>
    cases b with
    | false =>
      have ht : v.empty=false := has
      simp only [Desc.tail,Desc.canonical,ht,Bool.false_eq_true,↓reduceIte]
      apply loopDone
      · apply rightAlt
        · exact Block.comp (Flow.off hx (e.nb u v) rfl) _
        · exact ((on hx (e.nb u v) rfl).comp (boxCell e u v hx)).weaken (by omega)
      · exact Block.comp (Flow.off hx (e.nb u v) rfl) _
    | true =>
      have on4 : Bound (e.enc (.grown true m c u v) ⋄ x) (Flow.take 4) (e.box u v ⋄ x) 13 :=
        on hx (e.nb u v) rfl
      refine Bound.weaken (loopMore ?_ (on4.comp (boxU e u v hx))
        (Shrink.thenS (small _) shrink_u) (hu has)) ?_
      · exact altOff (Block.comp (Flow.off hx (e.nb u v) rfl) _) (Block.comp (Flow.off hx (e.nb u v) rfl) _)
      · rw [depth]; omega

theorem continuation (u v : Desc Q Γ) (b : Bool) (m : Mark Q) (c : Γ) {x}
    (hx : nf x=true) (has : v.hasLibrary=true) :
    Bound (e.enc (.grown b m c u v) ⋄ x) Live.continueS
      (cellG (e.enc (if b then v else u.tail)) ⋄ x) (60 + 30 * max (depth u) (depth v)) := by
  cases b with
  | true =>
    apply leftAlt
    · exact ((on hx (e.nb u v) rfl).comp (boxCell e u v hx)).weaken (by omega)
    · exact altOff (Block.comp (Flow.off hx (e.nb u v) rfl) _)
        (Block.comp (Flow.off hx (e.nb u v) rfl) _)
  | false =>
    apply rightAlt
    · exact Block.comp (Flow.off hx (e.nb u v) rfl) _
    · cases ht : u.tailEmpty with
      | true =>
        rw [Desc.tail_eq_zero ht]
        apply leftAlt
        · exact ((on hx (e.nb u v) (by rw [ht]; rfl)).comp
            ((boxV e u v hx).comp ((library e v hx has).comp
              (rgt e.normal (by simp) hx e.hot)))).weaken (by omega)
        · exact Block.comp (Flow.off hx (e.nb u v) (by rw [ht]; rfl)) _
      | false =>
        apply rightAlt
        · exact Block.comp (Flow.off hx (e.nb u v) (by rw [ht]; rfl)) _
        · exact ((on hx (e.nb u v) (by rw [ht]; rfl)).comp
            ((boxU e u v hx).comp (pop e u hx ht))).weaken (by omega)

theorem seek (h : Heap Q Γ) (has : h.opposite.hasLibrary=true) :
    Bound (e.next h) Live.seek (e.tab ⋄ e.arg h) (30 + 30 * depth h.opposite) := by
  let m := cellG (e.enc h.opposite)
  let j := pair (e.enc h.opposite) (e.ctx h)
  have hm : nf m=true := by simp [m]
  have hj : nf j=true := by simp [j]
  have r1 := cell (e.ne h.opposite) (e.nc h)
  have r2 := rgt (e.ne h.focus) hm hj (e.he _)
  have r3 := cell (e.ne h.opposite) hj
  have r4 := lft (e.ne h.opposite) (e.nc h) (e.na h) (e.he _)
  have r5 := library e h.opposite (e.na h) has
  have r6 := lft e.normal (show nf (cellG e.zero)=true by simp) (e.na h) e.hot
  exact (r1.comp (r2.comp (r3.comp (r4.comp (r5.comp r6))))).weaken (by omega)

end Live.Timing
