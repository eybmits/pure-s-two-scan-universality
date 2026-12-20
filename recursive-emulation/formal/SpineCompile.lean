import SpineInstructions
import SpineCounter

/-!
A finite stack program implemented by one counter and one stack.
Auxiliary cells above the right stack temporarily hold the result of
doubling or halving the counter. Halting clears the right stack and
then transfers the output from the counter to the stack.
-/
namespace SpineCounter.Compiler
open DepthS.Interpreter
open DirectTerminal (clock clock_succ)

inductive Addr (n : Nat) where
  | pc (k : Fin (n+1))
  | clear
  | dump
  | emit (b : Bool)
  | done

inductive Phase (n : Nat) where
  | enter (a : Addr n)
  | push (b : Bool) (a : Addr n)
  | divide (odd : Bool) (a b : Addr n)
  | restore (a : Addr n)

variable {n : Nat}
def saved (v : Option Cell) := v.toList
def val : Bits → Nat
  | [] => 0
  | b::w => 2 * val w + 1 + b.toNat

def slot (p : List Ins) (k : Nat) : Fin (p.length+1) := ⟨min k p.length,by omega⟩
def dest (p : List Ins) : Option Nat → Addr p.length
  | none => .clear
  | some k => .pc (slot p k)

def dispatch (o : Op) (a b : Addr n) (z : Bool) (v : Option Cell) :
    Phase n × Delta × List Cell :=
  match o with
  | .push true d => (.enter a,.stay,.bit d :: saved v)
  | .pop true =>
    let d := match v with | some (.bit d) => d | _ => false
    (.enter (if d then b else a),.stay,[])
  | .push false d => (.push d a,.stay,saved v)
  | .pop false =>
    if z then (.enter a,.stay,saved v) else (.divide false a b,.dec,saved v)

def fetch (p : List Ins) (k : Fin (p.length+1)) (z : Bool) (v : Option Cell) :=
  match p[k.val]? with
  | none => (Phase.enter (.pc k),Delta.stay,saved v)
  | some i => dispatch i.op (dest p (i.zero.dest k.val)) (dest p (i.one.dest k.val)) z v

def rule (p : List Ins) : Phase p.length → Bool → Option Cell → Phase p.length × Delta × List Cell
  | .enter (.pc k),z,v => fetch p k z v
  | .enter .clear,_,none => (.enter .dump,.stay,[])
  | .enter .clear,_,some _ => (.enter .clear,.stay,[])
  | .enter .dump,z,v =>
    if z then (.enter .done,.stay,saved v)
    else (.divide false (.emit false) (.emit true),.dec,saved v)
  | .enter (.emit b),_,v => (.enter .dump,.stay,.bit b :: saved v)
  | .enter .done,_,v => (.enter .done,.stay,saved v)
  | .push b a,z,v =>
    if z then (.restore a,.stay,if b then .aux :: .aux :: saved v else .aux :: saved v)
    else (.push b a,.dec,.aux :: .aux :: saved v)
  | .divide odd a b,z,v =>
    if z then (.restore (if odd then b else a),.stay,saved v)
    else (.divide (!odd) a b,.dec,if odd then .aux :: saved v else saved v)
  | .restore a,_,v =>
    match v with
    | some .aux => (.restore a,.inc,[])
    | _ => (.enter a,.stay,saved v)

def halted : Phase n → Bool
  | .enter .done => true
  | _ => false

def build (p : List Ins) : Machine (Phase p.length) :=
  ⟨.enter (.pc (slot p 0)),halted,rule p⟩

abbrev Node (p : List Ins) := Cfg (Phase p.length)
variable (p : List Ins)
def node (q : Phase p.length) (c : Nat) (w : List Cell) : Node p := ⟨q,c,w⟩
def entry (a : Addr p.length) (x : Stacks) :=
  node p (.enter a) (val x.l) (x.r.map Cell.bit)
def start (k : Nat) := entry p (.pc (slot p k))
def endAt (j : Option Nat) := entry p (dest p j)
def final (y : Bits) := node p (.enter .done) 0 (y.reverse.map Cell.bit)
abbrev Steps := Relation.ReflTransGen (fun u v : Node p => (build p).step u=v)

@[simp] theorem keep (w : List Cell) : saved w.head? ++ w.tail = w := by cases w <;> rfl
@[simp] theorem next (q : Phase p.length) (c w) :
    (build p).step (node p q c w) =
    let r := rule p q (c==0) w.head?
    node p r.1 (shift c r.2.1) (r.2.2 ++ w.tail) := rfl


theorem restore (a : Addr p.length) (c k : Nat) (w : Bits) :
    Steps p (node p (.restore a) c (List.replicate k .aux ++ w.map Cell.bit))
      (node p (.enter a) (c+k) (w.map Cell.bit)) := by
  induction k generalizing c with
  | zero =>
    apply Relation.ReflTransGen.single
    cases w <;> rfl
  | succ k ih =>
    rw [show c+(k+1)=c+1+k by omega]
    exact .head (by rfl) (ih (c+1))

theorem double (a : Addr p.length) (b : Bool) (c k : Nat) (w : Bits) :
    Steps p (node p (.push b a) c (List.replicate k .aux ++ w.map Cell.bit))
      (node p (.enter a) (2*c+1+b.toNat+k) (w.map Cell.bit)) := by
  induction c generalizing k with
  | zero =>
    refine .head ?_ (restore p a 0 (2*0+1+b.toNat+k) w |>.trans ?_)
    · rw [Nat.add_comm _ k]
      cases b <;> simp [-List.head?_append,-List.head?_map,rule,shift,List.replicate_succ]
    · rw [Nat.zero_add]
  | succ c ih =>
    rw [show 2*(c+1)+1+b.toNat+k=2*c+1+b.toNat+(k+2) by omega]
    refine .head ?_ (ih (k+2))
    simp [-List.head?_append,-List.head?_map,rule,shift,List.replicate_succ]

theorem half (a b : Addr p.length) (d : Bool) (c k : Nat) (w : Bits) :
    Steps p (node p (.divide false a b) (2*c+d.toNat) (List.replicate k .aux ++ w.map Cell.bit))
      (node p (.enter (if d then b else a)) (c+k) (w.map Cell.bit)) := by
  induction c generalizing k with
  | zero =>
    rw [Nat.zero_add k]
    have h := restore p (if d then b else a) 0 k w
    rw [Nat.zero_add] at h
    cases d
    · refine .head ?_ h
      simp [-List.head?_append,-List.head?_map,rule,shift]
    · refine .head (b:=node p (.divide true a b) 0 (List.replicate k .aux ++ w.map Cell.bit))
        ?_ (.head ?_ h)
      all_goals simp [-List.head?_append,-List.head?_map,rule,shift]
  | succ c ih =>
    rw [show 2*(c+1)+d.toNat=2*c+d.toNat+1+1 by omega,show c+1+k=c+(k+1) by omega]
    refine .head (b:=node p (.divide true a b) (2*c+d.toNat+1)
      (List.replicate k .aux ++ w.map Cell.bit)) ?_ (.head ?_ (ih (k+1)))
    · simp [-List.head?_append,-List.head?_map,rule,shift]
    · simp [-List.head?_append,-List.head?_map,rule,shift,List.replicate_succ]


theorem val_cons (b : Bool) (x : Bits) : val (b::x)=2*val x+b.toNat+1 := by rw [val];omega

theorem slot_read (k : Nat) : p[(slot p k).val]?=p[k]? := by
  by_cases h : k≤p.length
  · simp [slot,min_eq_left h]
  · simp [slot,min_eq_right (le_of_not_ge h),List.getElem?_eq_none (le_of_not_ge h)]

theorem fetched {i : Ins} {k : Nat} (h : p[k]?=some i) (x : Stacks) :
    (build p).step (start p k x)=
      let r := dispatch i.op (dest p (i.zero.dest k)) (dest p (i.one.dest k))
        (val x.l == 0) (x.r.map Cell.bit).head?
      node p r.1 (shift (val x.l) r.2.1) (r.2.2 ++ (x.r.map Cell.bit).tail) := by
  have l : (slot p k).val=k := min_eq_left (List.getElem?_eq_some_iff.mp h).choose.le
  simp only [start,entry,next,rule,fetch,l,h]

theorem perform {i : Ins} {k : Nat} (h : p[k]?=some i) {x z : Stacks} {d : Bool}
    (e : x.update i.op=(d,z)) :
    Steps p ((build p).step (start p k x)) (endAt p ((i.pick d).dest k) z) := by
  rw [fetched p h]
  rcases x with ⟨l,r⟩
  rcases i with ⟨o,b,c⟩
  cases o with
  | push dir f =>
    cases dir
    · cases e
      simp only [endAt,entry,act,Bool.false_eq_true,ite_false,
        Ins.pick,dispatch,shift,keep,val]
      exact double p _ f _ 0 r
    · cases e; cases r <;> exact .refl
  | pop dir =>
    cases dir
    · cases l with
      | nil =>
        cases e
        simp only [endAt,entry,act,Bool.false_eq_true,ite_false,
          Ins.pick,dispatch,shift,keep,val,beq_self_eq_true,ite_true]
        exact .refl
      | cons f l =>
        cases e
        simp only [endAt,entry,act,Ins.pick,dispatch,shift,keep,val_cons,
          beq_iff_eq,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
        have q := half p (dest p (b.dest k)) (dest p (c.dest k)) f (val l) 0 r
        cases f <;> exact q
    · cases r with
      | nil => cases e; exact .refl
      | cons f r => cases e; cases f <;> exact .refl


theorem clean (l r : Bits) :
    Steps p (entry p .clear ⟨l,r⟩) (entry p .dump ⟨l,[]⟩) := by
  induction r with
  | nil => exact .single rfl
  | cons _ _ ih => exact .head rfl ih

theorem dump (l r : Bits) :
    Steps p (entry p .dump ⟨l,r⟩)
      (node p (.enter .done) 0 ((l.reverse++r).map Cell.bit)) := by
  induction l generalizing r with
  | nil =>
    apply Relation.ReflTransGen.single
    cases r <;> rfl
  | cons b l ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    refine .head ?_ ((half p (.emit false) (.emit true) b (val l) 0 r).trans (.head ?_ (ih (b::r))))
    · simp [entry,val_cons,rule,shift,-List.head?_map]
    · cases b <;> cases r <;> rfl

theorem finish (z : Stacks) : Steps p (endAt p none z) (final p z.l) := by
  rcases z with ⟨l,r⟩
  have h := dump p l []
  rw [List.append_nil] at h
  exact (clean p l r).trans h


theorem reaches {k : Nat} {x : Stacks} {y : Bits} (g : OpResult p k x y) :
    Steps p (start p k x) (final p y) := by
  induction g with
  | last h e d =>
    have r := perform p h e
    rw [d] at r
    exact .head rfl (r.trans (finish p _))
  | more h e d _ ih =>
    have r := perform p h e
    rw [d] at r
    exact .head rfl (r.trans ih)

theorem absorbing {v : Node p} (h : (build p).halt v.state=true) :
    (build p).step v=v := by
  obtain ⟨q,c,w⟩ := v
  cases q with
  | enter a =>
    cases a with
    | done => cases w <;> rfl
    | _ => contradiction
  | _ => contradiction

theorem fixed {v u : Node p} (h : (build p).halt v.state=true) (e : Steps p v u) : u=v := by
  induction e with
  | refl => rfl
  | tail _ g ih => exact g.symm.trans ((congrArg _ ih).trans (absorbing p h))

theorem later {u v w : Node p} (e : Steps p u v) (i : Nat)
    (t : clock (build p).step i u=w) (h : (build p).halt w.state=true) :
    ∃ j≤i, clock (build p).step j v=w := by
  induction e with
  | refl => exact ⟨_,le_rfl,t⟩
  | @tail x y _ g ih =>
    obtain ⟨_|j,l,d⟩ := ih
    · change x=w at d
      exact ⟨0,Nat.zero_le _,g.symm.trans ((congrArg _ d).trans (absorbing p h))⟩
    · rw [clock,g] at d
      exact ⟨j,(Nat.le_succ j).trans l,d⟩

theorem reflect {k : Nat} {x : Stacks} (i : Nat) {w : Node p}
    (t : clock (build p).step i (start p k x)=w) (h : (build p).halt w.state=true) :
    ∃ y, OpResult p k x y ∧ w=final p y := by
  induction i using Nat.strong_induction_on generalizing k x with
  | h i ih =>
    cases i with
    | zero => rw [← t] at h; contradiction
    | succ i =>
      rw [clock] at t
      cases g : p[k]? with
      | none =>
        have same : (build p).step (start p k x)=start p k x := by
          simp only [start,entry,next,rule,fetch,slot_read p,g,shift,keep]
        rw [same] at t
        exact ih i (Nat.lt_succ_self _) t
      | some ins =>
        obtain ⟨d,z,u⟩ := show ∃ d z, x.update ins.op=(d,z) from ⟨_,_,rfl⟩
        have r := perform p g u
        cases dest' : (ins.pick d).dest k with
        | none =>
          rw [dest'] at r
          obtain ⟨j,_,e⟩ := later p (r.trans (finish p z)) i t h
          refine ⟨_,.last g u dest',?_⟩
          rw [← e]
          clear e
          induction j with
          | zero => rfl
          | succ j ih => rw [clock,absorbing p (v:=final p z.l) rfl]; exact ih (by omega)
        | some a =>
          rw [dest'] at r
          obtain ⟨j,l,e⟩ := later p r i t h
          obtain ⟨y,b,q⟩ := ih j (Nat.lt_succ_of_le l) (k:=a) (x:=z) e
          exact ⟨_,.more g u dest' b,q⟩


theorem when_reached {u v : Node p} (e : Steps p u v) :
    ∃ i, clock (build p).step i u=v := by
  induction e with
  | refl => exact ⟨0,rfl⟩
  | tail _ g ih =>
    obtain ⟨i,rfl⟩ := ih
    exact ⟨i+1,by rw [clock_succ,g]⟩

theorem at_step (xs : Bits) (i : Nat) :
    (build p).atTime xs i=clock (build p).step i (start p 0 (load xs.reverse)) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Machine.atTime,clock_succ,ih]

theorem evaluate (xs : Bits) (w : List Cell) :
    (∃ i, (build p).halt ((build p).atTime xs i).state=true ∧
      ((build p).atTime xs i).count=0 ∧ ((build p).atTime xs i).stack = w) ↔
      ∃ y, OpResult p 0 (load xs.reverse) y ∧ y.reverse.map Cell.bit=w := by
  constructor
  · rintro ⟨i,e,_,rfl⟩
    obtain ⟨y,h,f⟩ := reflect p i (at_step p xs i).symm e
    exact ⟨y,h,by rw [f]; rfl⟩
  · rintro ⟨y,h,rfl⟩
    obtain ⟨i,e⟩ := when_reached p (reaches p h)
    refine ⟨i,?_⟩
    rw [at_step,e]
    exact ⟨rfl,rfl,rfl⟩

open TwoScans.Automata
instance : FinStates (Addr n) where
  enum := [.clear,.dump,.emit false,.emit true,.done] ++ (List.finRange (n+1)).map Addr.pc
  covers q := by
    cases q with
    | emit b => cases b <;> simp
    | _ => simp

instance : FinStates (Phase n) where
  enum := (FinStates.enum (Q:=Addr n)).map Phase.enter ++
    (FinStates.enum (Q:=Bool × Addr n)).map (fun p => .push p.1 p.2) ++
    (FinStates.enum (Q:=Bool × Addr n × Addr n)).map (fun p => .divide p.1 p.2.1 p.2.2) ++
    (FinStates.enum (Q:=Addr n)).map Phase.restore
  covers q := by cases q <;> simp [FinStates.covers]

end SpineCounter.Compiler
