import LiveStore

/-! Memory selectors. Lamps and payloads are read at the same physical
sweep. A lamp can finish later than its sibling payload, so we
track both the starting time and the age of the returned subterm. -/
namespace Live
open TwoScans TwoScans.Term TwoScans.Frames
open DirectMemory MultiwayFork DirectS Shield
open MultiwayObstruction (Reach)
local infixl:70 " ⋄ " => Term.app

variable {a b d t u x y : Term} {p q : Sel} {i j : Nat}
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

namespace Flow

def headPath := R ⊙ₗ R ⊙ₗ L
def probe (i : Nat) := (L ⊙ₗ headPath) ⊙ₗ ((route (hops [] i) ⊙ₗ jack) ⊙ₗ R)

variable {tags : Tags Q Γ} {key : Desc.Tag Q Γ} {z : Bool}

theorem to_lamps (tags : Tags Q Γ) (k : Desc.Tag Q Γ) (z : Bool) (hx : nf x=true) :
    Link (head tags k z ⋄ x) headPath (strip [] (lamps k z) ⋄ x) := by
  exact (rgt (strip_nf _ _) (by simp [Compiled.marker]) hx (strip_hot _ _)).comp
    ((rgt (strip_nf _ _) (by simp [Compiled.marker]) hx (strip_hot _ _)).comp
      (lft (strip_nf _ _) (by simp [Compiled.marker]) hx (strip_hot _ _)))

theorem lit (hx : nf x=true) (ht : nf t=true) (k : (lamps key z)[i]? = some true) :
    Link (pair (head tags key z) t ⋄ x) (probe i) (x ⋄ pair cap x) :=
  ((lft (head_nf _ _ _) ht hx (head_hot _ _ _)).comp (to_lamps _ _ _ hx)).comp
    ((strip_at k [] hx).comp (gate_on hx))

theorem unlit (hx : nf x=true) (ht : nf t=true) (k : (lamps key z)[i]? = some false) :
    Block (pair (head tags key z) t ⋄ x) (probe i) :=
  ((lft (head_nf _ _ _) ht hx (head_hot _ _ _)).comp (to_lamps _ _ _ hx)).block
    ((strip_at k [] hx).block (gate_off hx))

/-- The gate must expose its live continuation. The selector returns
the sibling payload, never the gate or its marker. -/
def take (i : Nat) : Sel := fun t => if (probe i t).isSome then R t else none

theorem on (hx : nf x=true) (ht : nf t=true) (k : (lamps key z)[i]? = some true) :
    LateLink (pair (head tags key z) t ⋄ x) (take i) (t ⋄ x) := by
  have payload := rgt (head_nf tags key z) ht hx (head_hot _ _ _)
  constructor
  · intro t u rt ok
    unfold take at ok
    split at ok
    · exact payload.sound rt ok
    · contradiction
  · intro f
    obtain ⟨j,lamp⟩ := (lit (tags:=tags) hx ht k).transfer f
    obtain ⟨m,read⟩ := payload.transfer f
    refine ⟨m+j,j,fun a => ?_⟩
    have signal := lamp (m+a)
    rw [show j+(m+a)=m+j+a by omega] at signal
    rw [take,signal,Nat.add_assoc,read]
    rfl

  · intro t' u v rt ru ok
    unfold take at ok
    split at ok
    · rename_i h
      obtain ⟨z,ez⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨w,ew,_⟩ := (lit (tags:=tags) hx ht k).stable rt ru ez
      obtain ⟨y,ey,r⟩ := payload.stable rt ru ok
      exact ⟨y,by simp [take,ew,ey],r⟩
    · contradiction

theorem off (hx : nf x=true) (ht : nf t=true) (k : (lamps key z)[i]? = some false) :
    Block (pair (head tags key z) t ⋄ x) (take i) := by
  intro t' rt
  simp [take,unlit hx ht k rt]

theorem small (i : Nat) : Shrink (take i) := by
  intro t u hit
  unfold take at hit
  split at hit
  · exact shrink_step true hit
  · contradiction

def alt (p q : Sel) : Sel := fun t => (p t).orElse (fun _ => q t)

theorem altLeft (h : LateLink a p b) (g : Block a q) : LateLink a (alt p q) b := by
  apply h.agree
  intro t rt
  cases e : p t <;> simp [alt,e,g rt]

theorem altRight (h : Block a p) (g : LateLink a q b) : LateLink a (alt p q) b := by
  apply g.agree
  intro t rt
  simp [alt,h rt]

theorem altOff (h : Block a p) (g : Block a q) : Block a (alt p q) := by
  intro t rt
  simp [alt,h rt,g rt]

def unwrap := R ⊙ₗ R
def unpack := unwrap ⊙ₗ unwrap
def toV := unpack ⊙ₗ L
def toU := unpack ⊙ₗ R ⊙ₗ R ⊙ₗ L
def toCell := unpack ⊙ₗ R ⊙ₗ R ⊙ₗ R

theorem shrink_unwrap : Shrink unwrap := Shrink.thenS (shrink_step _) (shrink_step _)
theorem shrink_unpack : Shrink unpack := Shrink.thenS shrink_unwrap shrink_unwrap
theorem shrink_cell : Shrink toCell :=
  Shrink.thenS shrink_unpack (Shrink.thenS (shrink_step _) (Shrink.thenS (shrink_step _) (shrink_step _)))

theorem shrink_alt (h : Shrink p) (g : Shrink q) : Shrink (alt p q) := by
  intro t u hit
  unfold alt at hit
  cases e : p t with
  | none => rw [e] at hit; exact g hit
  | some z =>
    rw [e] at hit
    cases hit
    exact h e

theorem shrink_v : Shrink toV := Shrink.thenS shrink_unpack (shrink_step _)
theorem shrink_u : Shrink toU :=
  Shrink.thenS shrink_unpack (Shrink.thenS (shrink_step _) (Shrink.thenS (shrink_step _) (shrink_step _)))

theorem unbox (ha : nf a=true) (ht : nf t=true) (h : Hot a) (hx : nf x=true) :
    Link (pack a t ⋄ x) unwrap (t ⋄ x) :=
  (rgt nf_cap (by simp [ha,ht]) hx hot_cap).comp (rgt ha ht hx h)

variable (e : Store Q Γ) (u v : Desc Q Γ)

theorem openBox (hx : nf x=true) :
    Link (e.box u v ⋄ x) unpack (envG (e.enc u) (e.enc v) ⋄ x) :=
  (unbox (e.nl _ _) (by simp) (e.hl _ _) hx).comp
    (unbox (e.ns _) (by simp) (e.hs _) hx)

theorem boxV (hx : nf x=true) :
    Link (e.box u v ⋄ x) toV (e.enc v ⋄ x) :=
  (openBox e u v hx).comp (lft (e.ne v) (by simp) hx (e.he v))

theorem boxU (hx : nf x=true) :
    Link (e.box u v ⋄ x) toU (e.enc u ⋄ x) := by
  apply (openBox e u v hx).comp
  apply (rgt (e.ne v) (by simp) hx (e.he v)).comp
  apply (rgt (e.ne v) (by simp) hx (e.he v)).comp
  exact lft (e.ne u) (by simp) hx (e.he u)

theorem boxCell (hx : nf x=true) :
    Link (e.box u v ⋄ x) toCell (cellG (e.enc v) ⋄ x) := by
  apply (openBox e u v hx).comp
  apply (rgt (e.ne v) (by simp) hx (e.he v)).comp
  apply (rgt (e.ne v) (by simp) hx (e.he v)).comp
  exact rgt (e.ne u) (by simp) hx (e.he u)

end Flow

open Flow

/-- Two local actions. A base record provides the library immediately.
A grown record sends the reader to the older opposite record. -/
def library := loop (Flow.take 0 ⊙ₗ L) (Flow.take 1 ⊙ₗ toV)

/-- A base record or a straight move supplies the next cell. A turn
continues the search in the old focus. -/
def popS := loop (alt (Flow.take 2 ⊙ₗ R) (Flow.take 3 ⊙ₗ toCell)) (Flow.take 4 ⊙ₗ toU)

/-- Follow the active continuation. The three alternatives are the
opposite, the empty sentinel, and a pop of the old focus. -/
def continueS := alt (Flow.take 5 ⊙ₗ toCell)
  (alt (Flow.take 6 ⊙ₗ toV ⊙ₗ library ⊙ₗ R) (Flow.take 7 ⊙ₗ toU ⊙ₗ popS))

theorem shrink_library : Shrink library :=
  loop_shrink (Shrink.thenS (small _) (shrink_step _)) _

theorem shrink_popS : Shrink popS :=
  loop_shrink (shrink_alt (Shrink.thenS (small _) (shrink_step _))
    (Shrink.thenS (small _) shrink_cell)) _

theorem shrink_continueS : Shrink continueS :=
  shrink_alt (Shrink.thenS (small _) shrink_cell)
    (shrink_alt
      (Shrink.thenS (small _) (Shrink.thenS shrink_v (Shrink.thenS shrink_library (shrink_step _))))
      (Shrink.thenS (small _) (Shrink.thenS shrink_u shrink_popS)))

namespace Store
variable (e : Store Q Γ)

theorem library (v : Desc Q Γ) {x} (hx : nf x=true) (has : v.hasLibrary=true) :
    LateLink (e.enc v ⋄ x) Live.library (e.lib ⋄ x) := by
  induction v with
  | zero => contradiction
  | baseEmpty m | base m _ _ _ =>
    apply LateLink.loop_done
    · exact (Flow.on hx (by simp) rfl).comp (lft e.nlib (by simp) hx e.hlib).late
    · exact Block.comp (Flow.off hx (by simp) rfl) _
  | grown b m c u v _ hv =>
    have on1 : LateLink (e.enc (.grown b m c u v) ⋄ x) (Flow.take 1) (e.box u v ⋄ x) :=
      Flow.on hx (e.nb u v) (by cases b <;> rfl)
    apply LateLink.loop_next _ (on1.comp (boxV e u v hx).late)
      (Shrink.thenS (small _) shrink_v) (hv has)
    exact Block.comp (Flow.off hx (e.nb u v) (by cases b <;> rfl)) _

theorem pop (u : Desc Q Γ) {x} (hx : nf x=true) (has : u.tailEmpty=false) :
    LateLink (e.enc u ⋄ x) popS (cellG (e.enc u.tail) ⋄ x) := by
  induction u with
  | zero | baseEmpty => contradiction
  | base m a t _ =>
    have ht : t.empty=false := has
    simp only [Desc.tail,Desc.canonical,ht,Bool.false_eq_true,↓reduceIte]
    apply LateLink.loop_done
    · apply altLeft
      · exact (Flow.on hx (by simp) rfl).comp (rgt e.nlib (by simp) hx e.hlib).late
      · exact Block.comp (Flow.off hx (by simp) rfl) _
    · exact Block.comp (Flow.off hx (by simp) rfl) _
  | grown b m c u v hu _ =>
    cases b with
    | false =>
      have ht : v.empty=false := has
      simp only [Desc.tail,Desc.canonical,ht,Bool.false_eq_true,↓reduceIte]
      apply LateLink.loop_done
      · apply altRight
        · exact Block.comp (Flow.off hx (e.nb u v) rfl) _
        · exact (Flow.on hx (e.nb u v) rfl).comp (boxCell e u v hx).late
      · exact Block.comp (Flow.off hx (e.nb u v) rfl) _
    | true =>
      have on4 : LateLink (e.enc (.grown true m c u v) ⋄ x) (Flow.take 4) (e.box u v ⋄ x) :=
        Flow.on hx (e.nb u v) rfl
      apply LateLink.loop_next _ (on4.comp (boxU e u v hx).late)
        (Shrink.thenS (small _) shrink_u) (hu has)
      exact altOff (Block.comp (Flow.off hx (e.nb u v) rfl) _) (Block.comp (Flow.off hx (e.nb u v) rfl) _)

theorem continuation (u v : Desc Q Γ) (b : Bool) (m : Mark Q) (c : Γ) {x}
    (hx : nf x=true) (has : v.hasLibrary=true) :
    LateLink (e.enc (.grown b m c u v) ⋄ x) Live.continueS
      (cellG (e.enc (if b then v else u.tail)) ⋄ x) := by
  cases b with
  | true =>
    apply altLeft
    · exact (Flow.on hx (e.nb u v) rfl).comp (boxCell e u v hx).late
    · exact altOff (Block.comp (Flow.off hx (e.nb u v) rfl) _)
        (Block.comp (Flow.off hx (e.nb u v) rfl) _)
  | false =>
    apply altRight
    · exact Block.comp (Flow.off hx (e.nb u v) rfl) _
    · cases ht : u.tailEmpty with
      | true =>
        rw [Desc.tail_eq_zero ht]
        apply altLeft
        · exact (Flow.on hx (e.nb u v) (by rw [ht]; rfl)).comp
            ((boxV e u v hx).late.comp ((e.library v hx has).comp
              (rgt e.normal (by simp) hx e.hot).late))
        · exact Block.comp (Flow.off hx (e.nb u v) (by rw [ht]; rfl)) _
      | false =>
        apply altRight
        · exact Block.comp (Flow.off hx (e.nb u v) (by rw [ht]; rfl)) _
        · exact (Flow.on hx (e.nb u v) (by rw [ht]; rfl)).comp
            ((boxU e u v hx).late.comp (e.pop u hx ht))

end Store
end Live

