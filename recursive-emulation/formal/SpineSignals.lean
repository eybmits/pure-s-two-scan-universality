import SpineOrbit

/-!
Signals at the actual leftmost-outermost contractions. A label is emitted
only when the contracted prefix is S S tag z, with one of five fixed tags.
Each tag is a normal unary tree. The observer never sees the input word,
the block index, the predicted plan, or a previous term.
-/
namespace SpineSignals
open SpineOrbit SpineOrbit.Seed Live.HeadOrder TwoScans TwoScans.Term TwoScans.Frames
local infixl:70 " ◇ " => Term.app
local infixr:52 " ▷ " => Plan.seq

inductive Signal where
  | l | m | r | bit (b : Bool)
  deriving DecidableEq, Repr

def tag : Signal → Term
  | .l => s
  | .m => s ◇ s
  | .r => s ◇ (s ◇ s)
  | .bit false => s ◇ (s ◇ (s ◇ s))
  | .bit true => s ◇ (s ◇ (s ◇ (s ◇ s)))

def untag : Term → Option Signal
  | s => some .l
  | app s s => some .m
  | app s (app s s) => some .r
  | app s (app s (app s s)) => some (.bit false)
  | app s (app s (app s (app s s))) => some (.bit true)
  | _ => none

@[simp] theorem untag_tag (x : Signal) : untag (tag x)=some x := by
  cases x with
  | bit d => cases d <;> rfl
  | _ => rfl

theorem tag_inj : Function.Injective tag := by
  intro x y h
  exact Option.some.inj (by rw [← untag_tag x,← untag_tag y,h])

theorem normal_tag (x : Signal) : nf (tag x)=true := by
  cases x with
  | bit d => cases d <;> rfl
  | _ => rfl

/-- Look for the first redex by following the left spine. The proofs
below show that on this orbit that redex always exists and is exactly
the one contracted by ordinary leftmost-outermost reduction. -/
def read : Term → Option Signal
  | app (app (app s a) b) _ => if a=s then untag b else none
  | app l _ => read l
  | s => none

@[simp] theorem redex (a b c : Term) :
    read (s ◇ a ◇ b ◇ c)=if a=s then untag b else none := rfl

theorem tagged_iff (a b c : Term) (x : Signal) :
    read (s ◇ a ◇ b ◇ c)=some x ↔ a=s ∧ b=tag x := by
  have inv : ∀ b : Term, untag b=some x → b=tag x := by
    intro u h
    unfold untag at h
    split at h <;> first | contradiction | (rw [← Option.some.inj h]; rfl)
  rw [redex]
  split
  · rename_i h
    exact ⟨fun g => ⟨h,inv _ g⟩,by rintro ⟨_,rfl⟩; exact untag_tag _⟩
  · rename_i h; simp [h]

variable {a b c : Term} {p q : Plan Term}

theorem suffix (h : Fire a b) (z : Term) : read (a ◇ z)=read a := by
  obtain ⟨f,x,y,w,rfl⟩ := h.deep
  rfl

def Transparent (C : Term → Term) := ∀ ⦃a b⦄, Fire a b → read (C a)=read a

theorem transparent (p : Plan Term) : Transparent (p.act app) := by
  induction p with
  | skip => exact fun _ _ _ => rfl
  | one a w =>
    cases w with
    | none => exact fun _ _ _ => rfl
    | some z => exact fun _ _ h => suffix h z
  | seq p q ip iq => exact fun _ _ e => (ip (q.keeps e)).trans (iq e)

/-- Signals in the first n contractions, from times 0 through n-1. -/
def events (t : Term) : Nat → List Signal
  | 0 => []
  | n+1 => events t n ++ (read (run t n)).toList

theorem events_add (t : Term) (n i : Nat) :
    events t (n+i)=events t n ++ events (run t n) i := by
  induction i with
  | zero => simp [events]
  | succ i ih => rw [← Nat.add_assoc,events,ih,tail_run,events,List.append_assoc]

theorem events_mono (t : Term) {i j : Nat} (h : i≤j) : events t i <+: events t j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨_,(events_add t i k).symm⟩

def reports : Plan Term → List Signal
  | .skip => []
  | .one t _ => (read t).toList
  | .seq p q => reports p ++ reports q

/-- Ordered equality, including multiplicity. Outer suffixes stay silent. -/
theorem ordered (e : Executes p a b) (C : Term → Term) (h : Preserves C) (k : Transparent C) :
    events (C a) p.cost=reports p := by
  induction e generalizing C with
  | skip => rfl
  | @one a b w e =>
    change (read (C a)).toList=(read a).toList
    rw [k e]
  | @seq p q a b c e f ih jh =>
    have u := jh (C ∘ p.act app) (fun _ _ g => h (p.keeps g))
      (fun _ _ g => (k (p.keeps g)).trans (transparent p g))
    rw [Plan.cost,events_add,ih C h k,(e.actual C h).1,reports]
    exact congrArg (reports p ++ ·) u

def labels (data : List Bool) (i : Nat) :=
  List.replicate i Signal.r ++ data.map Signal.bit

def block (data : List Bool) (i : Nat) :=
  [Signal.m] ++ labels data i ++ [Signal.l] ++ labels data (i+1) ++ [Signal.l]

def blocks (data : List Bool) : Nat → List Signal
  | 0 => []
  | n+1 => blocks data n ++ block data n

def seed : Seed := ⟨tag .l,tag .m,tag .r⟩
def encode : List Signal → Chain
  | [] => .base
  | h::l => .long (tag h) (encode l)

def stage (data : List Bool) (i : Nat) := encode (labels data i)
def input (data : List Bool) := seed.W (seed.chain (stage data 0))

theorem turn_stage (data : List Bool) (i : Nat) :
    seed.turn (stage data i)=stage data (i+1) := by
  simp only [stage,labels,List.replicate_succ,List.cons_append]
  rfl

theorem not_atom (u : Chain) : seed.chain u≠s := by
  cases u <;> intro e <;> contradiction

theorem double_reports (h : Signal) (u w : Term) (ne : u≠s) :
    reports (double (tag h) u w)=[h] := by
  have head : read (D (tag h) ◇ u ◇ w)=some h :=
    (suffix (.root s (tag h) u) w).trans (by rw [redex]; simp)
  simp [double,simple,reports,head,ne]

theorem scan_reports (l : List Signal) (w : Term) :
    reports (seed.scan (encode l) w)=l := by
  induction l with
  | nil => rfl
  | cons h l ih =>
    rw [encode,scan,reports,double_reports h _ _ (not_atom _),ih,List.singleton_append]

theorem block_reports (data : List Bool) (i : Nat) :
    reports (seed.block (stage data i))=block data i := by
  have xquiet (z : Term) : read (seed.x ◇ z)=none := rfl
  have yquiet (z w : Term) : read (seed.y ◇ z ◇ w)=none := rfl
  have m (u w : Term) (ne : u≠s) : reports (double seed.m u w)=[Signal.m] :=
    double_reports .m u w ne
  have l (u w : Term) (ne : u≠s) : reports (double seed.l u w)=[Signal.l] :=
    double_reports .l u w ne
  have scan (n : Nat) (w : Term) : reports (seed.scan (stage data n) w)=labels data n :=
    scan_reports _ _
  rw [Seed.block]
  simp only [turn_stage,reports,m _ _ (not_atom _),l _ _ (not_atom _),
    l (seed.y ◇ _) _ (by intro h; contradiction),scan,xquiet,yquiet,Option.toList_none,
    List.nil_append,List.append_nil,block,List.append_assoc,List.cons_append]

/-- A plan for n consecutive blocks starting at the literal input. -/
def plan (data : List Bool) : Nat → Plan Term
  | 0 => .skip
  | n+1 => plan data n ▷ seed.block (stage data n)

theorem executes (data : List Bool) (n : Nat) :
    Executes (plan data n) (input data) (seed.W (seed.chain (stage data n))) := by
  induction n with
  | zero => exact .skip _
  | succ n ih =>
    rw [plan,← turn_stage]
    exact .seq ih (seed.block_exec _)

theorem plan_reports (data : List Bool) (n : Nat) :
    reports (plan data n)=blocks data n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [plan,reports,ih,block_reports,blocks]

theorem weight_encode (l : List Signal) : weight (encode l) = 2*l.length := by
  induction l with
  | nil => rfl
  | cons h l ih => rw [encode,weight,ih,List.length_cons]; omega

theorem block_time (data : List Bool) (i : Nat) :
    (seed.block (stage data i)).cost=4*(i+data.length)+11 := by
  rw [Seed.block_cost,stage,weight_encode,labels,List.length_append,
    List.length_replicate,List.length_map]
  omega

/-- Exact number of ordinary LO contractions through n complete blocks. -/
def time (data : List Bool) (n : Nat) := 2*n*n+(4*data.length+9)*n

theorem plan_time (data : List Bool) (n : Nat) : (plan data n).cost=time data n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [plan,Plan.cost,ih,block_time]
    simp only [time,Nat.mul_succ,Nat.add_mul]
    omega

theorem time_ge (data : List Bool) (n : Nat) : n≤time data n := by
  simp only [time,Nat.add_mul]; omega

theorem exact (data : List Bool) (n : Nat) :
    events (input data) (time data n)=blocks data n := by
  rw [← plan_time,← plan_reports]
  exact ordered (executes data n) id (fun _ _ h => h) (fun _ _ _ => rfl)

theorem complete (data : List Bool) (n : Nat) :
    ∃ t≥n, events (input data) t=blocks data n :=
  ⟨_,time_ge data n,exact data n⟩

theorem sound (data : List Bool) (t : Nat) :
    ∃ n, events (input data) t <+: blocks data n := by
  refine ⟨t,?_⟩
  rw [← exact]
  exact events_mono _ (time_ge data t)

theorem fires (e : Executes p a b) (C : Term → Term) (h : Preserves C) :
    ∀ i<p.cost, Fire (run (C a) i) (run (C a) (i+1)) := by
  induction e generalizing C with
  | skip => intro i e; exact (Nat.not_lt_zero i e).elim
  | @one a b w e =>
    intro i hi
    have d : i=0 := Nat.lt_one_iff.mp hi
    subst i
    simp only [run,(h e).lo,Option.getD_some]
    exact h e
  | @seq p q a b c e f ih jh =>
    intro i hi
    by_cases k : i<p.cost
    · exact ih C h i k
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt k)
    rw [Plan.cost] at hi
    rw [Nat.add_assoc,tail_run,tail_run _ p.cost (j+1),(e.actual C h).1]
    exact jh (C ∘ p.act app) (fun _ _ g => h (p.keeps g)) j (by omega)

theorem head_step (data : List Bool) (t : Nat) :
    Fire (run (input data) t) (run (input data) (t+1)) := by
  have large := time_ge data (t+1)
  rw [← plan_time] at large
  exact fires (executes data (t+1)) id (fun _ _ h => h) t large

theorem live (data : List Bool) (t : Nat) :
    contract (run (input data) t)=some (run (input data) (t+1)) :=
  (head_step data t).lo

end SpineSignals
