import DepthControl

/-! A finite summary for every address automaton and every regular eligibility
test when a site is replaced by a template retaining a copy of the site.
The template may depend on the full finite classification of the site and
on the state reached by reading its address. No bound on its size is used. -/
namespace DepthS.Passive
open TwoScans TwoScans.Term TwoScans.Automata
open Shield.Universal.Copier (first_visit coded coded_pr)
open Split (Order)

inductive Shell where
  | hole
  | fixed (t : Term)
  | fork (l r : Shell)

def Shell.keeps : Shell → Bool
  | .hole => true
  | .fixed _ => false
  | .fork l r => l.keeps || r.keeps

def Shell.fill (t : Term) : Shell → Term
  | .hole => t
  | .fixed c => c
  | .fork l r => app (l.fill t) (r.fill t)

variable {I B Q : Type}

structure Rule (I B : Type) where
  order : Order I
  test : Fold B
  accepts : B → Bool
  edit : I → B → Shell
  keeps : ∀ i b, (edit i b).keeps = true

variable (R : Rule I B)
def live : Term → Bool
  | s => R.accepts R.test.leaf
  | app l r => live l || live r || R.accepts (R.test.run (app l r))

def side (i : I) (a b : Bool) := b && (!a || R.order.first i)

def change (i : I) (t : Term) :=
  if R.accepts (R.test.run t) then (R.edit i (R.test.run t)).fill t else t

def step (i : I) : Term → Term
  | s => change R i s
  | app l r =>
    if live R l || live R r then
      if side R i (live R l) (live R r)
      then app l (step (R.order.descend i true) r)
      else app (step (R.order.descend i false) l) r
    else change R i (app l r)

theorem alive {t : Term} (h : live R t = true) {c : Shell} (k : c.keeps=true) :
    live R (c.fill t)=true := by
  induction c with
  | hole => exact h
  | fixed => contradiction
  | fork l r a b =>
    rw [Shell.keeps,Bool.or_eq_true] at k
    rcases k with k|k
    · simp [Shell.fill,live,a k]
    · simp [Shell.fill,live,b k]

abbrev Color (B Q : Type) := B × Q
abbrev Info (I B Q : Type) := I × Color B Q × (Color B Q → Color B Q)
abbrev Data (I B Q : Type) := Color B Q × Bool × (I → Info I B Q)
def lift (f : Color B Q → Color B Q) (p : Info I B Q) : Info I B Q :=
  (p.1,p.2.1,f ∘ p.2.2)

variable (A : Fold Q)
def join (l r : Data I B Q) : Data I B Q :=
  let v := (R.test.zip A).fork l.1 r.1
  (v, l.2.1 || r.2.1 || R.accepts v.1, fun i =>
    if l.2.1 || r.2.1 then
      if side R i l.2.1 r.2.1 then
        lift ((R.test.zip A).fork l.1) (r.2.2 (R.order.descend i true))
      else lift (fun x => (R.test.zip A).fork x r.1) (l.2.2 (R.order.descend i false))
    else (i,v,id))

def mark : Fold (Data I B Q) :=
  let v := (R.test.zip A).leaf
  ⟨(v,R.accepts v.1,fun i => (i,v,id)),join R A⟩

def col (t : Term) := (R.test.zip A).run t
def atSite (i : I) (t : Term) := ((mark R A).run t).2.2 i

theorem fields (t : Term) :
    ((mark R A).run t).1 = col R A t ∧ ((mark R A).run t).2.1 = live R t := by
  induction t with
  | s => exact ⟨rfl,rfl⟩
  | app l r a b =>
    change (join R A _ _).1 = _ ∧ (join R A _ _).2.1 = _
    simp only [join,a.1,b.1,a.2,b.2,live,col,Fold.zip_run,Fold.run]
    exact ⟨trivial,rfl⟩

theorem below (i : I) (l r : Term) :
    atSite R A i (app l r) =
    if live R l || live R r then
      if side R i (live R l) (live R r)
      then lift ((R.test.zip A).fork (col R A l)) (atSite R A (R.order.descend i true) r)
      else lift (fun x => (R.test.zip A).fork x (col R A r)) (atSite R A (R.order.descend i false) l)
    else (i,col R A (app l r),id) := by
  unfold atSite
  rw [Fold.run]
  change (join R A ((mark R A).run l) ((mark R A).run r)).2.2 i = _
  simp only [join,(fields R A l).1,(fields R A l).2,(fields R A r).1,(fields R A r).2]
  rfl

def build (v : Color B Q) : Shell → Data I B Q
  | .hole => (v,true,fun i => (i,v,id))
  | .fixed t => (mark R A).run t
  | .fork l r => join R A (build v l) (build v r)

def advance (p : Info I B Q) : Info I B Q :=
  lift p.2.2 ((build R A p.2.1 (R.edit p.1 p.2.1.1)).2.2 p.1)

theorem commute (f : Color B Q → Color B Q) (p : Info I B Q) :
    advance R A (lift f p) = lift f (advance R A p) := rfl

theorem plug {t : Term} (e : live R t = true)
    (h : ∀ i, atSite R A i t = (i,col R A t,id)) (c : Shell) :
    (mark R A).run (c.fill t) = build R A (col R A t) c := by
  induction c with
  | hole =>
    exact Prod.ext (fields R A t).1 (Prod.ext ((fields R A t).2.trans e) (funext h))
  | fixed => rfl
  | fork l r a b => rw [Shell.fill,Fold.run,a,b]; rfl


theorem selected (i : I) (t : Term) (h : live R t = true)
    (e : R.accepts (R.test.run t) = true)
    (p : ∀ j, atSite R A j t = (j,col R A t,id)) :
    live R (change R i t) = true ∧
    atSite R A i (change R i t) = advance R A (atSite R A i t) := by
  rw [change,ite_eq_left e,p]
  refine ⟨alive R h (R.keeps _ _),?_⟩
  unfold atSite
  rw [plug R A h p]
  simp only [advance,lift,col,Fold.zip_run,Function.id_comp]

theorem evolve (i : I) (t : Term) (h : live R t = true) :
    live R (step R i t) = true ∧ atSite R A i (step R i t) = advance R A (atSite R A i t) := by
  induction t generalizing i with
  | s => exact selected R A i s h h (fun _ => rfl)
  | app l r ih jh =>
    rw [step]
    split
    · rename_i w
      split
      · rename_i dir
        have b : live R r = true := (Bool.and_eq_true_iff.mp dir).1
        obtain ⟨u,v⟩ := jh (R.order.descend i true) b
        rw [below,below,u.trans b.symm]
        simp only [w,dir,↓reduceIte,v,commute]
        simp [live,u]
      · rename_i dir
        have a : live R l = true := by
          cases x : live R l <;> cases y : live R r <;> simp [side,x,y] at w dir ⊢
        obtain ⟨u,v⟩ := ih (R.order.descend i false) a
        rw [below,below,u.trans a.symm]
        simp only [w,dir,↓reduceIte,v]
        exact ⟨by simp [live,u],rfl⟩
    · rename_i w
      apply selected R A i _ h
      · rw [live,Bool.or_eq_true] at h
        exact h.resolve_left w
      · intro j
        rw [below,ite_eq_right w]

def evaluate (p : Info I B Q) := p.2.2 p.2.1

theorem read (i : I) (t : Term) : evaluate (atSite R A i t) = col R A t := by
  induction t generalizing i with
  | s => rfl
  | app l r ih jh =>
    rw [below]
    split
    · split
      · change (R.test.zip A).fork (col R A l) (evaluate (atSite R A _ r)) = _
        rw [jh]; rfl
      · change (R.test.zip A).fork (evaluate (atSite R A _ l)) (col R A r) = _
        rw [ih]; rfl
    · rfl

theorem idle (i : I) (t : Term) (h : live R t = false) : step R i t = t := by
  cases t with
  | s => exact ite_eq_right (by change ¬live R s = true; simp [h])
  | app l r =>
    rw [live,Bool.or_eq_false_iff] at h
    simp [step,change,h.1,h.2]

abbrev Record (I B Q : Type) := Bool × Info I B Q
def record (i : I) (t : Term) : Record I B Q := (live R t,atSite R A i t)
def update (z : Record I B Q) : Record I B Q := (z.1,if z.1 then advance R A z.2 else z.2)

theorem transition (i : I) (t : Term) :
    record R A i (step R i t) = update R A (record R A i t) := by
  cases h : live R t with
  | true =>
    obtain ⟨a,b⟩ := evolve R A i t h
    simp [record,update,a,b,h]
  | false => simp [idle R i t h,record,update,h]

theorem orbit (i : I) (t : Term) (n : Nat) :
    (evaluate (((update R A)^[n] (record R A i t)).2)).2 = A.run ((step R i)^[n] t) := by
  have p : (update R A)^[n] (record R A i t) = record R A i ((step R i)^[n] t) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,transition]
  rw [p]
  simp only [record,read,col,Fold.zip_run]

def eventual (i : I) (L : Term → Prop) (t : Term) :=
  ∃ n : Nat, L ((step R i)^[n] t)

theorem bounded [Fintype I] [Fintype B] (i : I) {L : Term → Prop} (h : Regular L) :
    ∃ C, ∀ t, eventual R i L t ↔ ∃ n < C, L ((step R i)^[n] t) := by
  classical
  obtain ⟨Q,sq,A,f,ok⟩ := h
  let : Fintype Q := Fintype.ofList sq.enum sq.covers
  refine ⟨Fintype.card (Record I B Q), fun t => ⟨?_,?_⟩⟩
  · rintro ⟨n,hn⟩
    obtain ⟨k,lt,eq⟩ := first_visit (update R A) (record R A i t) n
    exact ⟨k,lt,(ok _).mp (by rw [←orbit R A i,eq,orbit]; exact (ok _).mpr hn)⟩
  · rintro ⟨n,_,hn⟩
    exact ⟨n,hn⟩

def initial (i : I) (D : Data I B Q) : Record I B Q := (D.2.1,D.2.2 i)

theorem regular [FinStates I] [FinStates B] (i : I) {L : Term → Prop} (h : Regular L) :
    Regular (eventual R i L) := by
  classical
  obtain ⟨Q,sq,A,f,ok⟩ := h
  let : Inhabited I := ⟨i⟩
  let : Inhabited B := ⟨R.test.leaf⟩
  let : Inhabited Q := ⟨A.leaf⟩
  let : FinStates Q := sq
  refine ⟨_,inferInstance,mark R A,
    (fun z => decide (∃ n : Nat, f (evaluate (((update R A)^[n] (initial i z)).2)).2=true)),?_⟩
  intro t
  have h0 : initial i ((mark R A).run t) = record R A i t := by
    simp [initial,record,atSite,(fields R A t).2]
  rw [decide_eq_true_iff,h0]
  exact exists_congr fun n => by rw [orbit,ok]

end DepthS.Passive

namespace DepthS.Passive
open TwoScans TwoScans.Automata
open Shield.Universal.Copier (coded coded_pr)
theorem separation :
    ∃ N, REPred (Hit N) ∧ ¬ComputablePred (Hit N) ∧
      ∀ (I B : Type) [FinStates I] [FinStates B] (R : Rule I B) (i : I)
        (L : Term → Prop), Regular L → PrimrecPred (coded (eventual R i L)) ∧
          ¬ (Hit N ≤₀ coded (eventual R i L)) := by
  obtain ⟨N,d,h⟩ := one_dictionary
  refine ⟨N,hit_re N,h.undecidable,?_⟩
  intro I B s u R i L reg
  have c := coded_pr (regular R i reg)
  exact ⟨c,fun red => h.undecidable (ComputablePred.computable_of_manyOneReducible
    red c.computablePred)⟩

end DepthS.Passive
