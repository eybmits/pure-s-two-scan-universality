import DepthRoute

/-! Pairing and routing combinators. "Plain" means that the normal stored
value is either S or a binary closure and it is not an output entry. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app

def Plain (t : Term) := nf t = true ∧ raw t = none ∧ (t = s ∨ ∃ a b, t = pair a b)

variable {a b k l r t u x y z g f : Term} {d N n : Nat}

theorem Plain.normal (h : Plain t) : nf t = true := h.1
theorem Plain.clear (h : Plain t) : raw t = none := h.2.1
theorem Plain.noBadge (h : Plain t) : badgeOf t = none := unmarked h.clear
theorem Plain.on (h : Plain t) (hx : nf x=true) : scan (t ⋄ x) = [] :=
  scan_call h.normal hx h.clear

theorem plain_s : Plain s := ⟨rfl,rfl,.inl rfl⟩
theorem plainPair (a b : Term) (h : nf (pair a b)=true) (g : raw (pair a b)=none) :
    Plain (pair a b) := ⟨h,g,.inr ⟨_,_,rfl⟩⟩
theorem Plain.pairing (ha : Plain a) (hb : nf b = true) : Plain (pair a b) := by
  refine plainPair _ _ (by simp [ha.normal,hb]) ?_
  have h := ha.noBadge
  rcases ha.2.2 with rfl | ⟨i,j,rfl⟩
  · simp
  · rw [raw_pair_pair,h]

theorem plainCell (ha : nf a=true) : Plain (cell a) := by
  refine plainPair A (s ⋄ a) (by simp [ha]) ?_
  exact raw_A _

theorem plainFeed (ng : nf g=true) (k0 : Plain k) : Plain (feed g k) := by
  refine plainPair _ _ (by simp [ng,k0.normal]) ?_
  rcases k0.2.2 with rfl | ⟨a,b,rfl⟩
  · exact raw_A _
  · exact raw_tower ..

theorem plainBuilder : Plain builder := plainPair _ _ rfl rfl

theorem preferL (p : strictL N d) (ha : Plain a) (hb : Plain b) (hx : nf x=true) :
    Via N d (pair a b ⋄ x) (d+1) (a ⋄ x) 1 :=
  .silent (forceRoot N d (ha.pairing hb.normal).normal hx)
    ((ha.pairing hb.normal).on hx) (Via.left (.inl p) (hb.on hx))

theorem preferR (p : priority N d = true) (ha : Plain a) (hb : Plain b) (hx : nf x=true) :
    Via N d (pair a b ⋄ x) (d+1) (b ⋄ x) 1 :=
  .silent (forceRoot N d (ha.pairing hb.normal).normal hx)
    ((ha.pairing hb.normal).on hx) (Via.right (.inl p)
      (by rcases ha.2.2 with rfl|⟨a,b,rfl⟩
          · simp [eye]
          · apply eye_off; simp [pair]) (ha.on hx))

def pad : Nat → Term → Term
  | 0,t => t
  | n+1,t => pair s (pad n t)

@[simp] theorem nf_pad (n : Nat) (t : Term) : nf (pad n t) = nf t := by
  induction n <;> simp [pad, *]

theorem Plain.padAll (h : Plain t) (n) : Plain (pad n t) := by
  cases n
  · exact h
  · exact plain_s.pairing (by simp [h.normal])

theorem plainWrap (h : nf t=true) (n) : Plain (pad (n+1) t) :=
  plain_s.pairing (by simp [h])

theorem delay (N d n : Nat) (ht : nf t=true) (hx : nf x=true) :
    Via N d (pad n t ⋄ x) (d+n) (t ⋄ x) n := by
  induction n generalizing d with
  | zero => exact .done
  | succ n ih =>
    have step := plainWrap ht n
    have ns : nf (s ⋄ x) = true := by simp [hx]
    rw [show d+(n+1)=d+1+n by omega]
    exact .silent (forceRoot N d step.normal hx) (step.on hx)
      ((Via.right (.inr ns) (eye_raw (raw_s1 _)) (scan_nf ns)).comp (ih (d+1)))

theorem send (N d : Nat) (ht : nf t=true) (hx : nf x=true) :
    Via N d (cell t ⋄ x) (d+1) (x ⋄ pair t x) 2 := by
  have n : nf (pair t x)=true := by simp [ht,hx]
  have first := forceRoot N d (a:=A) (b:=s ⋄ t) (plainCell ht).normal hx
  have h := plain_s.pairing hx
  have ns : nf (s ⋄ pair t x)=true := by simp [n]
  refine .silent first ((plainCell ht).on hx) ?_
  exact .silent (forceRoot N d h.normal n) (h.on n)
    (Via.right (.inr ns) (eye_raw (raw_s1 _)) (scan_nf ns))

def fan : Nat → Term → Term
  | 0,x => pair s x
  | i+1,x => pair x (fan i x)

@[simp] theorem nf_fan (i : Nat) (x : Term) : nf (fan i x) = nf x := by
  induction i <;> simp [fan, *]
theorem Plain.fanAll (h : Plain t) (n) : Plain (fan n t) := by
  cases n
  · exact plain_s.pairing h.normal
  · exact h.pairing (by simp [h.normal])

theorem fanFirst (p : strictL N d) (n) (ht : Plain t) (hx : nf x=true) :
    Via N d (fan (n+1) t ⋄ x) (d+1) (t ⋄ x) 1 :=
  preferL p ht (ht.fanAll n) hx

theorem fanLast (n) (p : ∀ i < n, priority N (d+i)=true) (ht : Plain t) (hx : nf x=true) :
    Via N d (fan n t ⋄ x) (d+n+1) (t ⋄ x) (n+1) := by
  induction n generalizing d with
  | zero => exact delay N d 1 ht.normal hx
  | succ n ih =>
    rw [show d+(n+1)+1=d+1+n+1 by omega]
    have v := preferR (p 0 (by omega)) ht (ht.fanAll n) hx
    refine v.comp (ih ?_)
    intro i le
    rw [show d+1+i=d+(i+1) by omega]
    exact p (i+1) (by omega)

/-- On entry, record the exact normal instruction label together with the
actual argument. The same record stays present in the frozen left child. -/
theorem enter (pr : priority N d = true) (hz : nf z=true) (hk : nf k=true) (hx : nf x=true) :
    Route N d (entry z k ⋄ x) [(z,x)] (d+1) (k ⋄ x) 1 :=
  .commit pr hz hk hx .done

end DepthS
