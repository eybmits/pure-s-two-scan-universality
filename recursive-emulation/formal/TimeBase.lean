import LiveDomain
namespace Live.Timing
open TwoScans TwoScans.Term TwoScans.Frames
open DirectMemory MultiwayFork DirectS Shield
local infixl:70 " ⋄ " => Term.app
variable {a b c d t u v w l r x y : Term} {p q : Sel} {n m : Nat}

def depth {Q Γ : Type} : DirectMemory.Desc Q Γ → Nat
  | .grown _ _ _ a b => max (depth a) (depth b) + 1
  | _ => 0

def Bound (a : Term) (p : Sel) (b : Term) (n : Nat) :=
  ∀ f : Shield.Sweep, ∃ d ≤ n, ∃ age : Nat, ∀ k,
    p (f.atTime (d+k) a) = some (f.atTime (age+k) b)

theorem Bound.comp (h : Bound a p b n) (j : Bound b q c m) : Bound a (p ⊙ₗ q) c (n+m) := by
  intro f
  obtain ⟨i,u,s,hi⟩ := h f
  obtain ⟨r,v,l,hr⟩ := j f
  refine ⟨i+r,by omega,l+s,fun k => ?_⟩
  rw [Nat.add_assoc,seqS,hi,Option.bind_some,show s+(r+k)=r+(s+k) by omega,hr,Nat.add_assoc]

theorem Bound.weaken (h : Bound a p b n) (le : n ≤ m) : Bound a p b m := by
  intro f
  obtain ⟨i,u,h⟩ := h f
  exact ⟨i,u.trans le,h⟩

theorem Bound.id (a : Term) : Bound a some a 0 :=
  fun _ => ⟨0,le_rfl,0,fun _ => rfl⟩

theorem Bound.agree (h : Bound a p b n) (eq : ∀ {z}, MultiwayObstruction.Reach a z → p z = q z) :
    Bound a q b n := by
  intro f
  obtain ⟨i,u,l,r⟩ := h f
  exact ⟨i,u,l,fun k => (eq (f.later _ _)).symm.trans (r k)⟩

theorem project (side : Bool) (dark : Dark l) (hits : ∀ f : Sweep, f.atTime n a = l ⋄ r) :
    Bound a (step side) (Shield.pick side l r) n := by
  intro f
  refine ⟨n,le_rfl,0,fun k => ?_⟩
  rw [f.plus,hits,f.on_dark _ dark,step,ite_eq_left (dark.future (f.later _ _)),Nat.zero_add]
  cases side <;> rfl

theorem pairHit (ha : nf a=true) (hb : nf b=true) (hx : nf x=true) (f : Sweep) :
    f.atTime 1 (pair a b ⋄ x) = (a ⋄ x) ⋄ (b ⋄ x) := f.only (unique_root ha hb hx)
theorem lft (ha : nf a=true) (hb : nf b=true) (hx : nf x=true) (h : Hot a) :
    Bound (pair a b ⋄ x) L (a ⋄ x) 1 :=
  project false (h _) (pairHit ha hb hx)
theorem rgt (ha : nf a=true) (hb : nf b=true) (hx : nf x=true) (h : Hot a) :
    Bound (pair a b ⋄ x) R (b ⋄ x) 1 :=
  project true (h _) (pairHit ha hb hx)
theorem cell (ha : nf a=true) (hx : nf x=true) :
    Bound (cellG a ⋄ x) R (x ⋄ pair a x) 2 := by
  apply project true (hot_cap (pair a x)) (r:=x ⋄ pair a x)
  intro f
  rw [cellG,Sweep.atTime,f.only (unique_root (show nf (s ⋄ cap)=true by simp)
    (show nf (s ⋄ a)=true by simp [ha]) hx)]
  exact pairHit nf_cap hx (by simp [ha,hx]) f

theorem gate_on (hx : nf x=true) :
    Bound (gate true ⋄ x) R (x ⋄ pair cap x) 2 := cell nf_cap hx

theorem send (p : List Bool) (ht : nf t=true) (hot : Hot t) (hx : nf x=true) :
    Bound (wire p t ⋄ x) (route p) (t ⋄ x) p.length := by
  induction p with
  | nil => exact .id _
  | cons i is ih =>
    have h : nf (wire is t)=true := by simp [ht]
    rw [List.length_cons,Nat.add_comm]
    cases i
    · exact (lft h nf_cap hx (wire_hot is hot)).comp ih
    · exact (rgt nf_cap h hx hot_cap).comp ih

theorem strip_at {bs : List Bool} {n : Nat} {b : Bool}
    (key : bs[n]? = some b) (seg : List Bool) (hx : nf x=true) :
    Bound (strip seg bs ⋄ x) (seqS (route (hops seg n)) jack) (gate b ⋄ x)
      ((seg.length+1)*n+2) := by
  induction n generalizing bs with
  | zero =>
    cases bs with
    | nil => contradiction
    | cons j js =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at key
      subst j
      exact (Bound.id _).comp ((lft (socket_nf b) (by simp) hx (socket_hot b)).comp
        (rgt nf_cap (gate_nf b) hx hot_cap))
  | succ n ih =>
    cases bs with
    | nil => simp at key
    | cons j js =>
      have a := (rgt (socket_nf j) (show nf (wire seg (strip seg js))=true by simp) hx (socket_hot j)).comp
        (send seg (strip_nf _ _) (strip_hot _ _) hx)
      have k := a.comp (ih (bs:=js) key)
      rw [hops,route_append,seq_assoc]
      exact k.weaken (by rw [Nat.mul_succ]; omega)

theorem sendFeed {g k z} (hg : nf g=true) (hk : nf k=true) (hz : nf z=true)
    (ng : nf (g ⋄ z)=true) (hot : Hot k) :
    Bound (feed g k ⋄ z) L (k ⋄ (g ⋄ z)) 2 := by
  apply project false (hot (g ⋄ z)) (r:=z ⋄ (g ⋄ z))
  intro f
  have a : Only (feed g k ⋄ z) (pair k z ⋄ (g ⋄ z)) :=
    unique_root (by simp [hk]) hg hz
  rw [Sweep.atTime,f.only a]
  exact pairHit hk hz ng f

theorem makerHit (hu : nf u=true) :
    let x := s ⋄ u
    let n := cellG u
    Bound (maker ⋄ x) R ((x ⋄ n) ⋄ n) 4 := by
  let x := s ⋄ u
  let n := cellG u
  have hx : nf x=true := by simp [x,hu]
  have hn : nf n=true := by simp [n,hu]
  have hxn : nf (x ⋄ n)=true := by simp [x,hu,hn]
  have z1 : Only (maker ⋄ x) (w1 x ⋄ n) := unique_root (by simp) (by simp) hx
  have z2 : Only (w1 x) (w2 x) := unique_root nf_A (by simp) hx
  have z3 : Only (w2 x) (w3 x) := unique_root nf_s hx hn
  have z4 : Only (w3 x ⋄ n) ((n ⋄ n) ⋄ ((x ⋄ n) ⋄ n)) := unique_root hn hxn hn
  apply project true (hot_cell u n) (r:=(x ⋄ n) ⋄ n)
  intro f
  rw [Sweep.atTime,f.only z1,Sweep.atTime,f.only (z2.left ⟨_,_,_,rfl⟩ hn),
    Sweep.atTime,f.only (z3.left ⟨_,_,_,rfl⟩ hn),Sweep.atTime,f.only z4]
  rfl

theorem install (hk : nf a=true) (hot : Hot a) (hh : nf b=true) :
    Bound (putHead a ⋄ b) installPath (pair a b ⋄ cellG (pair a b)) 9 := by
  have hd : nf (pair a b)=true := by simp [hh,hk]
  have hn : nf (cellG (pair a b))=true := by simp [hd]
  have f1 := sendFeed (show nf (s ⋄ a)=true by simp [hk])
    (show nf (feed s maker)=true by simp) hh hd (hot_feed hot_maker _)
  have f2 := sendFeed nf_s nf_maker hd (by simp [hd]) hot_maker
  have f3 := makerHit hd
  exact f1.comp (f2.comp (f3.comp (lft hd hn hn (hot_pair hot _))))
end Live.Timing
