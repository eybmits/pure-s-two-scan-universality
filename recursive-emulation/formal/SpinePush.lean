import SpineCounter
import SpineSignals

/-!
A real-time pushdown automaton over the observed contraction labels.
The first complete block loads the bits. Each subsequent complete block
simulates one counter and stack instruction. No block number is supplied
to the automaton. There are no silent stack operations.
-/
namespace SpinePush
open SpineCounter SpineSignals TwoScans.Automata
variable {Q : Type}

inductive Letter where
  | c | d | data (x : Cell)
  deriving DecidableEq, Repr

inductive Skip where
  | zero | one | two
  deriving DecidableEq, Repr

inductive Mode (Q : Type) where
  | init | load | wait
  | ready (q : Q)
  | down (q : Q) (zero : Bool)
  | pad (q : Q) (delay : Skip)
  | up (q : Q) (delay : Skip)
  deriving DecidableEq, Repr

instance : FinStates Letter where
  enum := [.c,.d,.data (.bit false),.data (.bit true),.data .aux,.data .fence]
  covers i := by
    cases i with
    | data x =>
      cases x with
      | bit b => cases b <;> simp
      | _ => simp
    | _ => simp

instance : FinStates Skip := ⟨[.zero,.one,.two],by intro i; cases i <;> simp⟩

instance [FinStates Q] : FinStates (Mode Q) where
  enum := [.init,.load,.wait] ++ (FinStates.enum (Q:=Q)).map Mode.ready ++
    (FinStates.enum (Q:=Q × Bool)).map (fun p => .down p.1 p.2) ++
    (FinStates.enum (Q:=Q × Skip)).map (fun p => .pad p.1 p.2) ++
    (FinStates.enum (Q:=Q × Skip)).map (fun p => .up p.1 p.2)
  covers u := by
    cases u with
    | down q b => simp [FinStates.covers]
    | pad q b => simp [FinStates.covers]
    | up q b => simp [FinStates.covers]
    | _ => simp [FinStates.covers]

def isC : Option Letter → Bool
  | some .c => true
  | _ => false

def isD : Option Letter → Bool
  | some .d => true
  | _ => false

def data? : Letter → Option Cell
  | .data a => some a
  | _ => none

def delay (zero : Bool) : Delta → Skip
  | .inc => .zero
  | .stay => .one
  | .dec => if zero then .one else .two

def Skip.length : Skip → Nat
  | .zero => 0
  | .one => 1
  | .two => 2

def payload (w : List Cell) := w.map Letter.data
def pack (n : Nat) (w : List Cell) := List.replicate n Letter.c ++ payload w
def padding (n : Nat) (w : List Cell) := List.replicate n Letter.d ++ payload w

abbrev St (Q : Type) := Mode Q × List Letter

/-- Each row replaces just the stack top, with none representing empty. -/
def cross (m : Machine Q) (q : Q) (z : Bool) (x : Option Letter) (tick : Bool) : St Q :=
  let (q',d,w) := m.rule q z (x.bind data?)
  if tick then (.pad q' (delay z d), .d :: payload w)
  else (.up q' (delay z d), payload w)

def table (m : Machine Q) (a : Mode Q) (e : Signal) (x : Option Letter) : St Q :=
  match e with
  | .m =>
    match a with
    | .ready q => (.down q (!isC x),x.toList)
    | _ => (.load,x.toList)
  | .bit b =>
    match a with
    | .load => (.load,.data (.bit b)::x.toList)
    | _ => (a,x.toList)
  | .r =>
    match a with
    | .down q z => if isC x then (a,[]) else cross m q z x true
    | .pad _ _ => (a,.d::x.toList)
    | .up q .two => (.up q .one,x.toList)
    | .up q .one => (.up q .zero,x.toList)
    | .up _ .zero => if isD x then (a,[]) else (a,.c::x.toList)
    | _ => (a,x.toList)
  | .l =>
    match a with
    | .down q z => cross m q z x false
    | .pad q k => (.up q k,x.toList)
    | .up q _ => (.ready q,x.toList)
    | .wait => (.ready m.start,x.toList)
    | _ => (.wait,x.toList)

def tick (m : Machine Q) (v : St Q) (e : Signal) : St Q :=
  let (a,w) := table m v.1 e v.2.head?
  (a,w ++ v.2.tail)

def play (m : Machine Q) (v : St Q) (xs : List Signal) := xs.foldl (tick m) v

def initial : St Q := (.init,[])
def embed (v : Cfg Q) : St Q := (.ready v.state,pack v.count v.stack)

variable (m : Machine Q)

@[simp] theorem play_nil (v : St Q) : play m v []=v := rfl
@[simp] theorem play_cons (v : St Q) (x xs) :
    play m v (x::xs)=play m (tick m v x) xs := rfl
@[simp] theorem play_one (v : St Q) (x) : play m v [x]=tick m v x := rfl
theorem join (v : St Q) (xs ys) :
    play m v (xs++ys)=play m (play m v xs) ys := List.foldl_append

@[simp] theorem restore (w : List Letter) : w.head?.toList ++ w.tail = w := by cases w <;> rfl

theorem bits (a : Mode Q) (w : List Letter) (xs : List Bool) (h : a ≠ .load) :
    play m (a,w) (xs.map Signal.bit)=(a,w) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    have t : tick m (a,w) (.bit b)=(a,w) := by
      cases a <;> first | contradiction | simp [tick,table]
    rw [List.map_cons,play_cons,t,ih]

theorem load (xs : List Bool) (w : List Letter) :
    play m (.load,w) (xs.map Signal.bit) =
      (.load,payload (xs.reverse.map Cell.bit) ++ w) := by
  induction xs generalizing w with
  | nil => rfl
  | cons b xs ih =>
    have t : tick m (.load,w) (.bit b)=(.load,.data (.bit b)::w) := by simp [tick,table]
    rw [List.map_cons,play_cons,t,ih]
    simp [payload]

theorem first (xs : List Bool) :
    play m initial (block xs 0) = embed (m.init xs) := by
  have wait (w) : tick m (.wait,w) .r = (.wait,w) := by simp [tick,table]
  have wait' (w) : tick m (.wait,w) .l = (.ready m.start,w) := by simp [tick,table]
  have done (w) : tick m (.load,w) .l = (.wait,w) := by simp [tick,table]
  simp only [block,labels,join,play_one,List.replicate_zero,play_nil]
  change tick m (play m (play m (tick m (play m (.load,[]) (xs.map Signal.bit)) .l)
    (List.replicate 1 Signal.r)) (xs.map Signal.bit)) .l = _
  rw [load,done,List.replicate_succ,play_cons,List.replicate_zero,play_nil,wait,
    bits m .wait _ _ (by intro h; contradiction),wait',List.append_nil]
  rfl

theorem sample (q : Q) (n w) :
    tick m (.ready q,pack n w) .m = (.down q (n==0),pack n w) := by
  cases n with
  | zero => cases w <;> rfl
  | succ n => rfl

theorem removeC (q : Q) (z : Bool) (n w) :
    play m (.down q z,pack n w) (List.replicate n Signal.r) = (.down q z,payload w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,play_cons]
    exact ih

theorem cross_tick (q : Q) (z : Bool) (w : List Cell) :
    let a := m.rule q z w.head?
    tick m (.down q z,payload w) .r =
       (.pad a.1 (delay z a.2.1),padding 1 (a.2.2 ++ w.tail)) := by
  cases w <;> simp [tick,table,cross,payload,isC,data?,padding]

theorem cross_end (q : Q) (z : Bool) (w : List Cell) :
    let a := m.rule q z w.head?
    tick m (.down q z,payload w) .l =
       (.up a.1 (delay z a.2.1),payload (a.2.2 ++ w.tail)) := by
  cases w <;> simp [tick,table,cross,payload,data?]

theorem addD (q : Q) (k : Skip) (n j : Nat) (w) :
    play m (.pad q k,padding j w) (List.replicate n Signal.r) =
       (.pad q k,padding (j+n) w) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have t : tick m (.pad q k,padding j w) .r = (.pad q k,padding (j+1) w) := by
      simp only [tick,table,List.cons_append,restore]; rfl
    rw [List.replicate_succ,play_cons,t,ih,show j+1+n=j+(n+1) by omega]

theorem row1 (q : Q) (n j : Nat) (w : List Cell) (xs : List Bool) :
    let a := m.rule q (n==0) w.head?
    play m (.ready q,pack n w) ([Signal.m] ++ labels xs (n+j) ++ [Signal.l]) =
      (.up a.1 (delay (n==0) a.2.1),padding j (a.2.2 ++ w.tail)) := by
  dsimp only
  rw [join,join,play_one,play_one,sample,labels,List.replicate_add,join,join,removeC]
  cases j with
  | zero => rw [List.replicate_zero,play_nil,bits m _ _ _ (by intro h; contradiction),cross_end]; rfl
  | succ j =>
    rw [List.replicate_succ,play_cons,cross_tick,addD,bits m _ _ _ (by intro h; contradiction)]
    rw [Nat.add_comm 1]
    simp only [tick,table,restore]

theorem dropTicks (q : Q) (k : Skip) (w : List Letter) :
    play m (.up q k,w) (List.replicate k.length Signal.r) = (.up q .zero,w) := by
  cases k <;> cases w <;> rfl

theorem removeD (q : Q) (j w) :
    play m (.up q .zero,padding j w) (List.replicate j Signal.r) = (.up q .zero,payload w) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ,play_cons]
    exact ih

theorem addC (q : Q) (n i : Nat) (w) :
    play m (.up q .zero,pack i w) (List.replicate n Signal.r) =
       (.up q .zero,pack (i+n) w) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have t : tick m (.up q .zero,pack i w) .r = (.up q .zero,pack (i+1) w) := by
      cases i with
      | zero => cases w <;> rfl
      | succ i => rfl
    rw [List.replicate_succ,play_cons,t,ih,show i+1+n=i+(n+1) by omega]

theorem row2 (q : Q) (n j : Nat) (w : List Cell) (xs : List Bool) (d : Delta) :
    play m (.up q (delay (n==0) d), padding j w) (labels xs (n+j+1) ++ [Signal.l]) =
      (.ready q, pack (shift n d) w) := by
  have count : n+j+1 = (delay (n==0) d).length + j + shift n d := by
    cases n <;> cases d <;> simp [delay,Skip.length,shift] <;> omega
  rw [labels,count, List.replicate_add,List.replicate_add,join,join,join,join,dropTicks,removeD]
  have add := addC m q (shift n d) 0 w
  rw [Nat.zero_add] at add
  change play m (.up q .zero,payload w) _ = _ at add
  rw [add,bits m _ _ _ (by intro h; contradiction),play_one]
  simp [tick,table]

theorem oneBlock (v : Cfg Q) (i : Nat) (h : v.count ≤ i) (xs : List Bool) :
    play m (embed v) (block xs i) = embed (m.step v) := by
  obtain ⟨q,n,w⟩ := v
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ i from h)
  rw [block, List.append_assoc _ _ [Signal.l],join]
  change play m (play m (.ready q,pack n w) _) _ = _
  rw [row1,row2]
  rfl

theorem fits (xs : List Bool) (i : Nat) : (m.atTime xs i).count ≤ i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    simp only [Machine.atTime,Machine.step]
    generalize (m.rule _ _ _).2.1 = d
    cases d <;> simp only [shift] <;> omega

theorem simulation (xs : List Bool) (i : Nat) :
    play m initial (blocks xs (i+1)) = embed (m.atTime xs i) := by
  induction i with
  | zero => exact first m xs
  | succ i ih =>
    rw [blocks,join,ih,oneBlock _ _ _ (by have := fits m xs i; omega)]
    rfl

def display (v : St Q) : Option (List Cell) :=
  match v.1 with
  | .ready q => if m.halt q && !isC v.2.head? then some (v.2.filterMap data?) else none
  | _ => none

def physical (xs : List Bool) (t : Nat) : Option (List Cell) :=
  display m (play m initial (events (input xs) t))

def out (v : Cfg Q) : Option (List Cell) :=
  if m.halt v.state && (v.count == 0) then some v.stack else none

theorem show_embed (v : Cfg Q) : display m (embed v)=out m v := by
  obtain ⟨q,n,w⟩ := v
  have e : (payload w).filterMap data? = w := by
    induction w with
    | nil => rfl
    | cons h w ih => simp [payload,data?] at *; exact ih
  cases n with
  | zero =>
    have top : isC (payload w).head? = false := by cases w <;> rfl
    simp [display,out,embed,pack,top,e]
  | succ n =>
    have top : isC (pack (n+1) w).head? = true := rfl
    simp [display,out,embed,top]

theorem complete (xs : List Bool) (i : Nat) :
    physical m xs (time xs (i+1))=out m (m.atTime xs i) := by
  rw [physical,SpineSignals.exact,simulation,show_embed]

/-- The two row delimiters ensure no proper, nonempty block prefix can report. -/
def phase : Mode Q → Nat
  | .ready _ => 2
  | .wait | .up _ _ => 1
  | _ => 0

theorem phase_m (v : St Q) : phase (tick m v .m).1 = 0 := by
  obtain ⟨a,w⟩ := v; cases a <;> rfl

theorem phase_l (v : St Q) (h : phase v.1=0) : phase (tick m v .l).1=1 := by
  obtain ⟨a,w⟩ := v
  cases a <;> first | rfl | contradiction

theorem phase_row (v : St Q) (e : Signal) (hl : e ≠ .l) (hm : e ≠ .m) :
    phase (tick m v e).1 = phase v.1 := by
  obtain ⟨a,w⟩ := v
  cases e with
  | m | l => contradiction
  | bit b => cases a <;> rfl
  | r =>
    cases a with
    | down q z => simp only [tick,table]; split <;> rfl
    | up q k => cases k <;> simp only [tick,table] <;> first | rfl | split <;> rfl
    | _ => rfl

theorem phase_labels (v : St Q) {i : Nat} {xs : List Bool} {p : List Signal}
    (h : p <+: labels xs i) : phase (play m v p).1 = phase v.1 := by
  have good : ∀ a ∈ p, a ≠ Signal.l ∧ a ≠ Signal.m := by
    intro a ha
    have hg := h.subset ha
    simp only [labels,List.mem_append,List.mem_replicate,List.mem_map] at hg
    rcases hg with ⟨_,rfl⟩|⟨b,_,rfl⟩ <;> simp
  clear h
  induction p generalizing v with
  | nil => rfl
  | cons a p ih =>
    obtain ⟨u,w⟩ := good a (by simp)
    rw [play_cons,ih _ (fun x hx => good _ (List.mem_cons_of_mem _ hx)),phase_row m v a u w]

private theorem splitPrefix {α : Type} {p a b : List α} (h : p <+: a++b) :
    p <+: a ∨ ∃ u, u <+: b ∧ p=a++u := by
  rcases List.prefix_or_prefix_of_prefix h (List.prefix_append _ _) with h'|⟨u,rfl⟩
  · exact .inl h'
  · exact .inr ⟨u,(List.prefix_append_right_inj a).mp h,rfl⟩

theorem full_or_empty (v : St Q) {xs : List Bool} {n : Nat} {p : List Signal}
    (h : p <+: block xs n) (r : phase (play m v p).1=2) : p=[] ∨ p=block xs n := by
  cases p with
  | nil => exact .inl rfl
  | cons a p =>
    right
    have e : block xs n = .m :: (labels xs n ++ .l :: (labels xs (n+1) ++ [.l])) := by
      simp [block,List.append_assoc]
    rw [e,List.cons_prefix_cons] at h
    obtain ⟨rfl,h⟩ := h
    rw [play_cons] at r
    rw [e]
    rcases splitPrefix h with k|⟨q,k,rfl⟩
    · rw [phase_labels _ _ k,phase_m] at r; contradiction
    cases q with
    | nil =>
      rw [List.append_nil,phase_labels _ _ (List.prefix_refl _),phase_m] at r
      contradiction
    | cons b q =>
      rw [List.cons_prefix_cons] at k
      obtain ⟨rfl,k⟩ := k
      rw [join,play_cons] at r
      have g : phase (play m (tick m v .m) (labels xs n)).1=0 := by
        rw [phase_labels _ _ (List.prefix_refl _),phase_m]
      rcases splitPrefix k with t|⟨w,t,rfl⟩
      · rw [phase_labels _ _ t,phase_l _ _ g] at r; contradiction
      cases w with
      | nil =>
        rw [List.append_nil,phase_labels _ _ (List.prefix_refl _),phase_l _ _ g] at r
        contradiction
      | cons c w =>
        have u := t.eq_of_length_le (by simp)
        rw [u]

theorem prefix_safe {xs : List Bool} {n : Nat} {p : List Signal} {w : List Cell}
    (h : p <+: blocks xs n) (r : display m (play m initial p) = some w) :
    ∃ i, p=blocks xs (i+1) := by
  have ready : phase (play m initial p).1=2 := by
    unfold display at r
    split at r
    · rename_i q e; rw [e]; rfl
    · contradiction
  clear r
  induction n with
  | zero =>
    have : p=[] := h.eq_of_length_le (Nat.zero_le _)
    subst p; contradiction
  | succ n ih =>
    rw [blocks] at h
    rcases splitPrefix h with k|⟨u,k,rfl⟩
    · exact ih k
    rw [join] at ready
    rcases full_or_empty m _ k ready with rfl|e
    · exact ih (by simp)
    · exact ⟨n,by rw [e,blocks]⟩

theorem out_iff (v : Cfg Q) (w : List Cell) :
    out m v = some w ↔ m.halt v.state=true ∧ v.count=0 ∧ v.stack=w := by
  simp [out,ite_eq_iff, and_assoc]

theorem sound (xs : List Bool) (t : Nat) (w : List Cell)
    (h : physical m xs t = some w) :
    ∃ i, m.halt (m.atTime xs i).state=true ∧ (m.atTime xs i).count=0 ∧ (m.atTime xs i).stack=w := by
  obtain ⟨n,p⟩ := SpineSignals.sound xs t
  unfold physical at h
  obtain ⟨i,e⟩ := prefix_safe m p h
  rw [e,simulation,show_embed,out_iff] at h
  exact ⟨i,h⟩

theorem answer (xs : List Bool) (w : List Cell) :
    (∃ i, m.halt (m.atTime xs i).state=true ∧ (m.atTime xs i).count=0 ∧ (m.atTime xs i).stack=w) ↔
      ∃ t, physical m xs t = some w := by
  constructor
  · rintro ⟨i,h⟩
    exact ⟨time xs (i+1),by rw [complete,out_iff]; exact h⟩
  · rintro ⟨t,h⟩
    exact sound m xs t w h

def Absorbing : Prop := ∀ v, m.halt v.state=true → v.count=0 → m.step v=v

theorem stable (a : Absorbing m) (xs : List Bool) {i j : Nat} (le : i ≤ j)
    (h : m.halt (m.atTime xs i).state=true) (z : (m.atTime xs i).count=0) :
    m.atTime xs j=m.atTime xs i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc,Machine.atTime,ih (by omega),a _ h z]

theorem unique (a : Absorbing m) (xs : List Bool) {t u : Nat} {w v : List Cell}
    (h : physical m xs t = some w) (g : physical m xs u = some v) : w=v := by
  obtain ⟨i,hi,zi,rfl⟩ := sound m xs t w h
  obtain ⟨j,hj,zj,rfl⟩ := sound m xs u v g
  rcases Nat.le_total i j with l|l
  · rw [stable m a xs l hi zi]
  · rw [stable m a xs l hj zj]

end SpinePush
