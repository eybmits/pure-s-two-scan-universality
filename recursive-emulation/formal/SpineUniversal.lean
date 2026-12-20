import SpineCompile
import SpinePush
import SpineSnapshot
import SpineGuest
import SpineRegular
import InterpFixed

/-!
Conventional leftmost-outermost reduction and one fixed pushdown.
The observer on a snapshot starts from the empty stack. A second,
online presentation reads at most one signal per actual contraction.
-/
namespace SpineUniversal
open TwoScans TwoScans.Term TwoScans.Automata Live.HeadOrder
open DepthS.Interpreter DepthS.SerialIO
open SpineSignals SpineOrbit SpineCounter SpineCounter.Compiler
open Shield.Universal (code)
open SpinePush (St play tick display)
local infixl:70 " ◇ " => Term.app

def seedOf (xs : Bits) := seed.y ◇ seed.chain (stage xs 0)
def initial (w x : Bits) := seedOf (SpineGuest.encode w x)
def chunk (b : Bool) := true :: code (D (tag (.bit b)))
def emit (a : Option Bool) :=
  (a.elim SpineGuest.separator SpineGuest.digit).flatMap chunk

def writer : Transducer (Option Bool) Unit where
  start := true :: code seed.y
  init := ()
  step _ a := ((),emit a)
  finish _ := some (SpineGuest.ending.flatMap chunk ++ code seed.x)

theorem code_chain (xs : Bits) :
    code (seed.chain (stage xs 0))=xs.flatMap chunk ++ code seed.x := by
  change code (seed.chain (encode (xs.map Signal.bit)))=_
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [List.map_cons,encode,Seed.chain,code,ih]
    simp only [List.flatMap_cons,chunk,List.cons_append,List.append_assoc]

theorem write_aux (xs : List (Option Bool)) :
    writer.fromState () xs=some (xs.flatMap emit ++ (SpineGuest.ending.flatMap chunk ++ code seed.x)) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [Transducer.fromState]
    change (writer.fromState () xs).map (emit b ++ ·) = _
    rw [ih,Option.map_some,List.flatMap_cons,List.append_assoc]

theorem writes (w x : Bits) : writer.run (Post.input w x)=some (code (initial w x)) := by
  change (writer.fromState () _).map ((true :: code seed.y) ++ ·) = some (code (seedOf _))
  rw [write_aux,seedOf,code,code_chain]
  simp [SpineGuest.encode,Post.input,emit,List.flatMap_map,List.flatMap_assoc,
    List.append_assoc]

theorem shift_run (xs : Bits) (i : Nat) :
    run (seedOf xs) (i+1)=run (input xs) i := by
  rw [Nat.add_comm,tail_run]
  rfl

theorem live (xs : Bits) (i : Nat) :
    contract (run (seedOf xs) i)=some (run (seedOf xs) (i+1)) := by
  cases i with
  | zero => rfl
  | succ i => rw [shift_run,shift_run]; exact SpineSignals.live _ _

theorem history (xs : Bits) (i : Nat) :
    SpineSnapshot.snapshot (run (seedOf xs) i)=events (seedOf xs) i := by
  cases i with
  | zero => rfl
  | succ i =>
    rw [Nat.add_comm,events_add,tail_run]
    exact SpineSnapshot.history _ _

variable {Q : Type} (m : Machine Q)

/-- The guard uses only finite control and the top stack symbol. -/
def stop (a : SpinePush.Mode Q) (v : Option SpinePush.Letter) :=
  match a with
  | .ready q => m.halt q && !SpinePush.isC v
  | _ => false

def advance (v : St Q) (e : Signal) :=
  if stop m v.1 v.2.head? then v else tick m v e

def watch (xs : List Signal) := xs.foldl (advance m) SpinePush.initial
def get (xs : List Signal) := display m (watch m xs)

theorem guard (v : St Q) : stop m v.1 v.2.head?=(display m v).isSome := by
  rcases v with ⟨a,w⟩
  cases a <;> simp only [stop,display,Option.isSome_none]
  split <;> simp_all

theorem stopped {xs : List Signal} {u : List Cell} (h : get m xs=some u)
    (ys : List Signal) : get m (xs++ys)=some u := by
  unfold get watch at *
  rw [List.foldl_append]
  generalize List.foldl (advance m) SpinePush.initial xs = a at *
  induction ys with
  | nil => exact h
  | cons b ys ih => rw [List.foldl_cons,advance,guard,h,Option.isSome_some,ite_eq_left rfl]; exact ih


theorem alternatives (t : Term) (i : Nat) :
    (get m (events t i)=none ∧ watch m (events t i)=play m SpinePush.initial (events t i)) ∨
    ∃ w j, get m (events t i)=some w ∧
      display m (play m SpinePush.initial (events t j))=some w := by
  induction i with
  | zero => exact .inl ⟨rfl,rfl⟩
  | succ i ih =>
    rcases ih with ⟨h,e⟩|⟨w,j,h,r⟩
    · have eq : watch m (events t (i+1))=play m SpinePush.initial (events t (i+1)) := by
        rw [events,SpinePush.join,watch,List.foldl_append]
        change List.foldl _ (watch m (events t i)) _=_
        rw [← e]
        unfold get at h
        cases read (run t i) with
        | none => rfl
        | some a =>
          change advance m (watch m (events t i)) a=tick m _ _
          rw [advance,guard,h,Option.isSome_none,ite_eq_right (by decide)]
      cases f : get m (events t (i+1)) with
      | none => exact .inl ⟨rfl,eq⟩
      | some w =>
        refine .inr ⟨w,i+1,rfl,?_⟩
        rw [← eq]; exact f
    · exact .inr ⟨w,j,by rw [events]; exact stopped _ h _,r⟩


theorem frozen_iff (a : SpinePush.Absorbing m) (xs : Bits) (w : List Cell) :
    (∃ i, get m (events (input xs) i)=some w) ↔ ∃ i, SpinePush.physical m xs i=some w := by
  constructor
  · rintro ⟨i,h⟩
    rcases alternatives m (input xs) i with ⟨e,_⟩|⟨v,j,e,r⟩
    · rw [e] at h; contradiction
    · rw [Option.some.inj (h.symm.trans e)]
      exact ⟨j,r⟩
  · rintro ⟨i,h⟩
    rcases alternatives m (input xs) i with ⟨e,k⟩|⟨v,j,e,r⟩
    · exact ⟨i,by rw [get,k]; exact h⟩
    · rw [SpinePush.unique m a xs h (t:=i) (u:=j) r]
      exact ⟨i,e⟩


variable (p : List Ins)

def decode (w : List Cell) := w.filterMap fun c => match c with
  | .bit d => some d
  | _ => none

def online (xs : List Signal) := (get (build p) xs).map decode
def reader (t : Term) := online p (SpineSnapshot.snapshot t)

theorem read_online (xs : Bits) (i : Nat) :
    reader p (run (seedOf xs) i)=online p (events (seedOf xs) i) := by
  rw [reader,history]

theorem persistent (xs : Bits) {i j : Nat} {y : Bits} (le : i≤j)
    (h : reader p (run (seedOf xs) i)=some y) :
    reader p (run (seedOf xs) j)=some y := by
  rw [read_online,online] at h ⊢
  obtain ⟨w,e,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨u,k⟩ := events_mono (seedOf xs) le
  rw [← k,stopped _ e]; rfl

theorem encoded_word (xs : Bits) (w : List Cell) :
    (∃ i, get (build p) (SpineSnapshot.snapshot (run (seedOf xs) i))=some w) ↔
      ∃ y, OpResult p 0 (load xs.reverse) y ∧ y.reverse.map Cell.bit=w := by
  have a : SpinePush.Absorbing (build p) := fun _ h _ => absorbing p h
  rw [← evaluate,SpinePush.answer,← frozen_iff _ a]
  constructor
  · rintro ⟨_|i,e⟩
    · contradiction
    · rw [shift_run,SpineSnapshot.history] at e
      exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    exact ⟨i+1,by rw [shift_run,SpineSnapshot.history]; exact e⟩

theorem decoded (xs : Bits) : decode (xs.map Cell.bit)=xs := by
  induction xs with
  | nil => rfl
  | cons d xs ih => exact congrArg (d :: ·) ih

theorem simulation (xs y : Bits) :
    (∃ i, reader p (run (seedOf xs) i)=some y) ↔ OpResult p 0 (load xs.reverse) y.reverse := by
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨w,e,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨u,g,rfl⟩ := (encoded_word p xs w).mp ⟨i,e⟩
    rw [decoded,List.reverse_reverse]; exact g
  · intro r
    obtain ⟨i,e⟩ := (encoded_word p xs _).mpr ⟨_,r,rfl⟩
    exact ⟨i,by rw [reader,online,e,Option.map_some,decoded,List.reverse_reverse]⟩

def Realizes (t : Term) (a : Part Bits) :=
  (∀ i y, reader p (run t i)=some y → y ∈ a ∧ ∀ j≥i, reader p (run t j)=some y) ∧
  (∀ y, y ∈ a → ∃ i, reader p (run t i)=some y)

theorem functions : ∃ p : List Ins, ∀ f : Bits →. Bits, Partrec f → ∃ w,
    ∀ x, Realizes p (initial w x) (f x) := by
  obtain ⟨p,hp⟩ := SpineGuest.universal
  refine ⟨p,fun f hf => ?_⟩
  have hg : Partrec (fun x => (f x).map List.reverse) :=
    hf.map (Primrec.list_reverse.to_comp.comp Computable.snd).to₂
  obtain ⟨w,r⟩ := hp _ hg
  refine ⟨w,fun x => ?_⟩
  have eq (y : Bits) : (∃ i, reader p (run (initial w x) i)=some y) ↔ y ∈ f x := by
    rw [initial,simulation,r,Part.mem_map_iff]
    exact ⟨fun ⟨u,h,k⟩ => List.reverse_injective k ▸ h,fun h => ⟨y,h,rfl⟩⟩
  exact ⟨fun i y a => ⟨(eq y).mp ⟨i,a⟩,fun _ l => persistent p _ l a⟩,fun y => (eq y).mpr⟩


open SpinePush (Mode Letter)
theorem finite_control : Nonempty (FinStates (Mode (Phase p.length))) ∧
    Nonempty (FinStates Letter) := ⟨⟨inferInstance⟩,⟨inferInstance⟩⟩

theorem dispatch_bound (o : Op) (a b : Addr n) (z : Bool) (x : Option Cell) :
    (dispatch o a b z x).2.2.length ≤ 3 := by
  cases o with
  | push d y => cases d <;> cases x <;> simp [Compiler.dispatch,saved]
  | pop d => cases d <;> cases x <;> cases z <;> simp [Compiler.dispatch,saved]

theorem rule_bound (q : Phase p.length) (z : Bool) (x : Option Cell) :
    (rule p q z x).2.2.length ≤ 3 := by
  cases q with
  | enter a =>
    cases a with
    | pc k =>
      rw [Compiler.rule,Compiler.fetch]
      split
      · cases x <;> simp [saved]
      · apply dispatch_bound
    | clear => cases x <;> simp [Compiler.rule]
    | dump => cases x <;> cases z <;> simp [Compiler.rule,saved]
    | emit b => cases x <;> simp [Compiler.rule,saved]
    | done => cases x <;> simp [Compiler.rule,saved]
  | push b a => cases x <;> cases z <;> cases b <;> simp [Compiler.rule,saved]
  | divide b a d => cases x <;> cases z <;> cases b <;> simp [Compiler.rule,saved]
  | restore a =>
    cases x with
    | none => simp [Compiler.rule,saved]
    | some j => cases j <;> simp [Compiler.rule,saved]

def table (a : Mode (Phase p.length)) (e : Signal) (v : Option Letter) :=
  if stop (build p) a v then (a,v.toList) else SpinePush.table (build p) a e v

theorem top_only (v : St (Phase p.length)) (e : Signal) :
    advance (build p) v e=
      let r := table p v.1 e v.2.head?
      (r.1,r.2 ++ v.2.tail) := by
  unfold advance table
  split
  · simp
  · rfl

theorem cross_bound (q : Phase p.length) (z : Bool) (v : Option Letter) (d : Bool) :
    (SpinePush.cross (build p) q z v d).2.length ≤ 4 := by
  have b := rule_bound p q z (v.bind SpinePush.data?)
  cases d <;> simp [SpinePush.cross,SpinePush.payload,build]
  · exact b.trans (by decide : 3≤4)
  · exact b

theorem width (q : Mode (Phase p.length)) (e : Signal) (v : Option Letter) :
    (table p q e v).2.length ≤ 4 := by
  rw [table]
  split
  · cases v <;> simp
  · unfold SpinePush.table
    split <;> split
    all_goals repeat' first | apply cross_bound | split
    all_goals cases v <;> simp

theorem length_get (xs : List Signal) : (watch (build p) xs).2.length ≤ 4 * xs.length := by
  induction xs using List.reverseRecOn with
  | nil => exact Nat.zero_le _
  | append_singleton xs d ih =>
    rw [watch,List.foldl_append,List.foldl_cons,List.foldl_nil,top_only]
    have b := width p (watch (build p) xs).1 d (watch (build p) xs).2.head?
    simp only [watch] at b ih
    simp only [List.length_append,List.length_tail,List.length_cons,List.length_nil]
    omega

theorem length_raw (t : Term) : (SpineSnapshot.snapshot t).length ≤ size t := by
  induction t with
  | s => exact Nat.zero_le _
  | app a b ih _ =>
    rw [← SpineSnapshot.Transducer.pass_ok] at ih ⊢
    rw [SpineSnapshot.Transducer.pass]
    have p := sizePos b
    split
    · simp only [size]; cases ((SpineSnapshot.Transducer.mark.run a).2.2.2.2) <;> simp; omega
    · rw [List.length_append,size]
      cases ((SpineSnapshot.Transducer.mark.run b).2.2.2.1) <;> simp <;> omega


theorem stack_bound (t : Term) :
    (watch (build p) (SpineSnapshot.snapshot t)).2.length ≤ 4 * size t :=
  (length_get p _).trans (Nat.mul_le_mul_left _ (length_raw t))

theorem detects (t : Term) :
    let v := watch (build p) (SpineSnapshot.snapshot t)
    stop (build p) v.1 v.2.head?=(reader p t).isSome := by
  simp only [guard,reader,online,get,Option.isSome_map]

/-- Every input bit and the separator expand via a one-state writer.
The table p is fixed before the choice of partial computable function.
The observer has no reduction-order input and is reset on each tree. -/
theorem universal :
    (∀ w x, writer.run (Post.input w x)=some (code (initial w x))) ∧
    (∀ w x i, contract (run (initial w x) i)=some (run (initial w x) (i+1))) ∧
    ∃ p : List Ins, Nonempty (FinStates (Mode (Phase p.length))) ∧
      Nonempty (FinStates Letter) ∧ (∀ q e v, (table p q e v).2.length ≤ 4) ∧
      (∀ w x i, reader p (run (initial w x) i)=online p (events (initial w x) i)) ∧
      (∀ f : Bits →. Bits, Partrec f → ∃ w, ∀ x, Realizes p (initial w x) (f x)) := by
  obtain ⟨p,h⟩ := functions
  exact ⟨writes,fun _ _ => live _,p,(finite_control p).1,(finite_control p).2,
    width p,fun _ _ => read_online p _,h⟩

theorem domain {t : Term} {a : Part Bits} (h : Realizes p t a) :
    (∃ i, (reader p (run t i)).isSome=true) ↔ a.Dom := by
  constructor
  · rintro ⟨i,e⟩
    obtain ⟨y,k⟩ := Option.isSome_iff_exists.mp e
    exact (h.1 i y k).1.1
  · intro l
    obtain ⟨y,r⟩ := Part.dom_iff_mem.mp l
    obtain ⟨i,g⟩ := h.2 _ r
    exact ⟨i,by rw [g]; rfl⟩

/-- On one and the same family of orbits, a one-stack signal observer
detects the halting language, whereas every regular tree detector fails. -/
theorem separation :
    ∃ (p : List Ins) (w : Bits),
      (∀ c : SpineRegular.Program,
        (∃ i, (reader p (run (initial w (SpineRegular.data c)) i)).isSome=true) ↔
          (c.eval 0).Dom) ∧
      (∀ P : Term → Prop, Regular P → ¬ (∀ c : SpineRegular.Program,
        (∃ i, P (run (initial w (SpineRegular.data c)) i)) ↔ (c.eval 0).Dom)) := by
  obtain ⟨p,h⟩ := functions
  obtain ⟨w,r⟩ := h _ SpineRegular.challenge_pr
  exact ⟨p,w,fun c => (domain p (r _)).trans (SpineRegular.challenge_dom c),
    fun P reg => SpineRegular.separation true P reg w⟩

end SpineUniversal
