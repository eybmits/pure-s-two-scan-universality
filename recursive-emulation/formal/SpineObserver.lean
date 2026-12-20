import SpineOrbit
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-! A finite summary decides regular reachability at every individual LO step. -/
namespace SpineOrbit
open Live.HeadOrder TwoScans TwoScans.Term Seed
local infixl:70 " ◇ " => Term.app

structure Reader (Q : Type) where
  atom : Q
  op : Q → Q → Q

abbrev Summary (Q : Type) := (Q → Q) × (Q → Bool)
abbrev State (Q : Type) := Q × (Q → Summary Q) × (Q → Q)
variable {Q : Type} [Fintype Q] [DecidableEq Q]

def combine (p q : Summary Q) : Summary Q :=
  (p.1 ∘ q.1, fun x => p.2 x || decide (∃ i : Q, q.2 i = true ∧ p.1 i = x))
local infixr:52 " ▷ " => combine

namespace Reader
variable (A : Reader Q) (d : Seed)
def read : Term → Q
  | s => A.atom
  | app a b => A.op (read a) (read b)

def event (t : Q) (w : Option Q) : Summary Q :=
  (match w with | none => id | some z => (A.op · z), (· == t))

def compress (A : Reader Q) : Plan Term → Summary Q
  | .skip => (id, fun _ => false)
  | .one t w => A.event (A.read t) (w.map A.read)
  | .seq p q => A.compress p ▷ A.compress q

theorem action (p : Plan Term) (t : Term) :
    A.read (p.act app t) = (A.compress p).1 (A.read t) := by
  induction p generalizing t with
  | skip => rfl
  | one a w => cases w <;> rfl
  | seq p q hp hq =>
    simp only [Plan.act,Function.comp_apply,hp,hq,compress,combine]

theorem member (p : Plan Term) (x : Q) :
    (A.compress p).2 x = true ↔ ∃ t ∈ p.hits app, A.read t=x := by
  induction p generalizing x with
  | skip => simp [compress,Plan.hits]
  | one t w => simp [compress,event,Plan.hits]; exact eq_comm
  | seq p q hp hq =>
    simp only [compress,combine,Bool.or_eq_true,decide_eq_true_eq,hp,hq,Plan.hits,
      List.mem_append,List.mem_map]
    constructor
    · rintro (⟨t,h,rfl⟩|⟨_,⟨t,h,rfl⟩,rfl⟩)
      · exact ⟨_,.inl h,rfl⟩
      · exact ⟨_,.inr ⟨_,h,rfl⟩, A.action _ _⟩
    · rintro ⟨t,(h|⟨v,h,rfl⟩),rfl⟩
      · exact .inl ⟨_,h,rfl⟩
      · exact .inr ⟨_,⟨_,h,rfl⟩,(A.action _ _).symm⟩

def short (b u w : Q) : Summary Q :=
  A.event (A.op (A.op (A.op A.atom u) b) w) (some (A.op b w))

def long (b u w : Q) : Summary Q :=
  A.event (A.op (A.op (A.op (A.op A.atom A.atom) b) u) w) none ▷
    A.short (A.op b u) u w

def table (A : Reader Q) (d : Seed) : Chain → Q → Summary Q
  | .base,_ => (id,fun _ => false)
  | .short b u,w => A.short (A.read b) (A.read (d.chain u)) w ▷ A.table d u w
  | .long b u,w => A.long (A.read b) (A.read (d.chain u)) w ▷ A.table d u w

theorem scan (u w) : A.compress (d.scan u w) = A.table d u (A.read w) := by
  induction u with
  | base => rfl
  | short b u ih => rw [Seed.scan,compress,ih,table]; rfl
  | long b u ih => rw [Seed.scan,compress,ih,table]; rfl

def extended (p : State Q) : Q → Summary Q :=
  fun w => A.long (A.read d.r) p.1 w ▷ p.2.1 w

def vColor (p : State Q) := A.op (A.read (D d.r)) p.1
def summarize (p : State Q) : Summary Q :=
  let v := A.vColor d p
  let yv := A.op (A.read d.y) v
  let yyv := A.op (A.read d.y) yv
  A.long (A.read d.m) p.1 v ▷ p.2.1 v ▷ A.event (A.op (A.read d.x) v) none ▷
    A.long (A.read d.l) v yv ▷ A.extended d p yv ▷ A.event (A.op (A.read d.x) yv) none ▷
    A.long (A.read d.l) yv yyv ▷ A.event (A.op yv yyv) (some yyv)

def encode (u : Chain) (g : Q → Q) : State Q := (A.read (d.chain u), A.table d u, g)

theorem block (u g) :
    A.compress (d.block u) = A.summarize d (A.encode d u g) := by
  simp only [Seed.block,compress,A.scan]
  rfl

def advance (p : State Q) : State Q :=
  (A.vColor d p, A.extended d p, p.2.2 ∘ (A.summarize d p).1)

def hit (accept : Q → Bool) (p : State Q) : Bool :=
  decide (∃ i : Q, (A.summarize d p).2 i = true ∧ accept (p.2.2 i) = true)

def Models (t : Term) (p : State Q) : Prop :=
  ∃ (u : Chain) (C : Term → Term) (g : Q → Q), Preserves C ∧
    (∀ a, A.read (C a) = g (A.read a)) ∧ t=C (d.W (d.chain u)) ∧ p=A.encode d u g

variable {t : Term} {p : State Q} (accept : Q → Bool)

theorem simulate (r : A.Models d t p) :
    ∃ n > 0, A.Models d (run t n) (A.advance d p) ∧
      (A.hit d accept p = true ↔ ∃ i < n, accept (A.read (run t i)) = true) := by
  obtain ⟨u,C,g,h,a,rfl,rfl⟩ := r
  obtain ⟨e,_,m⟩ := d.physical u C h
  refine ⟨2*weight u+11,by omega,?_,?_⟩
  · rw [e]
    let B := d.block u
    refine ⟨d.turn u,C ∘ B.act app,g ∘ (A.summarize d (A.encode d u g)).1,
      fun _ _ f => h (B.keeps f),?_,rfl,rfl⟩
    intro w
    simp only [Function.comp_apply,a,A.action,B,A.block d u g]
  · rw [hit,decide_eq_true_eq,← A.block d u g]
    constructor
    · rintro ⟨q,hq,hc⟩
      obtain ⟨w,hw,rfl⟩ := (A.member _ _).mp hq
      obtain ⟨i,hi,zi⟩ := (m (C w)).mp (List.mem_map.mpr ⟨_,hw,rfl⟩)
      exact ⟨i,hi,by rw [zi,a]; exact hc⟩
    · rintro ⟨i,hi,ha⟩
      obtain ⟨w,hw,ew⟩ := List.mem_map.mp ((m _).mpr ⟨i,hi,rfl⟩)
      rw [← ew,a] at ha
      exact ⟨A.read w,(A.member _ _).mpr ⟨_,hw,rfl⟩,ha⟩

theorem exactOrbit (r : A.Models d t p) :
    (∃ i, accept (A.read (run t i)) = true) ↔
    ∃ k, A.hit d accept ((A.advance d)^[k] p) = true := by
  constructor
  · rintro ⟨i,hi⟩
    induction i using Nat.strong_induction_on generalizing t p with
    | h i ih =>
      obtain ⟨n,hn,r',e⟩ := A.simulate d accept r
      by_cases small : i<n
      · exact ⟨0,e.mpr ⟨_,small,hi⟩⟩
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt small)
      rw [tail_run] at hi
      obtain ⟨k,hk⟩ := ih j (by omega) r' hi
      exact ⟨k+1,by rw [Function.iterate_succ_apply]; exact hk⟩
  · rintro ⟨k,hk⟩
    induction k generalizing t p with
    | zero =>
      obtain ⟨_,_,_,e⟩ := A.simulate d accept r
      obtain ⟨i,_,hi⟩ := e.mp hk
      exact ⟨i,hi⟩
    | succ k ih =>
      obtain ⟨n,_,r',_⟩ := A.simulate d accept r
      rw [Function.iterate_succ_apply] at hk
      obtain ⟨i,hi⟩ := ih r' hk
      exact ⟨n+i,by rw [tail_run]; exact hi⟩

private theorem finiteVisit {X : Type} [Fintype X] (f : X → X) (p : X) (h : X → Bool) :
    (∃ k, h (f^[k] p) = true) ↔ ∃ k : Fin (Fintype.card X), h (f^[k.val] p) = true := by
  refine ⟨fun hit => ?_,fun ⟨k,hk⟩ => ⟨k.val,hk⟩⟩
  let k := Nat.find hit
  have reached : h (f^[k] p) = true := Nat.find_spec hit
  have distinct (i j : Nat) (lt : i < j) (le : j ≤ k) (eq : f^[i] p = f^[j] p) : False := by
    have r : h (f^[k-j+i] p) = true := by
      rw [Function.iterate_add_apply,eq,← Function.iterate_add_apply,Nat.sub_add_cancel le]
      exact reached
    have m : k ≤ k-j+i := Nat.find_min' hit r
    omega
  have inj : Function.Injective (fun i : Fin (k+1) => f^[i.val] p) := by
    intro i j eq
    rcases lt_trichotomy i.val j.val with l|l|l
    · exact (distinct _ _ l (by omega) eq).elim
    · exact Fin.ext l
    · exact (distinct _ _ l (by omega) eq.symm).elim
  have bound := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin] at bound
  exact ⟨⟨k,bound⟩,reached⟩

def detects (p : State Q) : Bool :=
  decide (∃ k : Fin (Fintype.card (State Q)), A.hit d accept ((A.advance d)^[k.val] p) = true)

theorem correct (r : A.Models d t p) :
    (∃ i, accept (A.read (run t i)) = true) ↔ A.detects d accept p = true := by
  rw [A.exactOrbit d accept r,detects,decide_eq_true_eq]
  exact finiteVisit _ _ _

theorem boundary (u : Chain) :
    (∃ i, accept (A.read (run (d.W (d.chain u)) i)) = true) ↔
      A.detects d accept (A.encode d u id) = true :=
  A.correct d accept ⟨u,id,id,fun _ _ h => h,fun _ => rfl,rfl,rfl⟩

/-- The extra observation is the unreduced seed itself. -/
theorem seed (u : Chain) :
    (∃ i, accept (A.read (run (d.y ◇ d.chain u) i)) = true) ↔
      (accept (A.read (d.y ◇ d.chain u)) || A.detects d accept (A.encode d u id)) = true := by
  have one : run (d.y ◇ d.chain u) 1 = d.W (d.chain u) := rfl
  rw [Bool.or_eq_true,← A.boundary d accept u]
  constructor
  · rintro ⟨_|i,h⟩
    · exact .inl h
    · rw [Nat.add_comm,tail_run,one] at h
      exact .inr ⟨i,h⟩
  · rintro (h|⟨i,h⟩)
    · exact ⟨0,h⟩
    · exact ⟨1+i,by rw [tail_run,one]; exact h⟩

theorem classical :
    let a := D s
    let d : Seed := ⟨s,s,s⟩
    let tail := s ◇ d.y ◇ d.x
    (∃ i, accept (A.read (run (a ◇ a ◇ a) i)) = true) ↔
    ((∃ i : Fin 7, accept (A.read (run (a ◇ a ◇ a) i.val)) = true) ∨
      A.detects d accept (A.encode d .base (A.op · (A.read tail))) = true) := by
  let d : Seed := ⟨s,s,s⟩
  let tail := s ◇ d.y ◇ d.x
  have r : A.Models d (d.W d.x ◇ tail) (A.encode d .base (A.op · (A.read tail))) :=
    ⟨.base, (· ◇ tail), (A.op · (A.read tail)), fun _ _ e => e.left _,fun _ => rfl,rfl,rfl⟩
  dsimp only
  rw [← A.correct d accept r,← Seed.classical_example]
  constructor
  · rintro ⟨i,h⟩
    by_cases small : i<7
    · exact .inl ⟨⟨i,small⟩,h⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt small)
    rw [tail_run] at h
    exact .inr ⟨j,h⟩
  · rintro (⟨i,h⟩|⟨i,h⟩)
    · exact ⟨i.val,h⟩
    · exact ⟨7+i,by rw [tail_run]; exact h⟩

end Reader
end SpineOrbit
