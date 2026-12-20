import HeadOrder

/-! Exact single-contraction orbits for nested S wrappers. -/
namespace SpineOrbit
open Live.HeadOrder TwoScans TwoScans.Term TwoScans.Frames
local infixl:70 " ◇ " => Term.app

inductive Fire : Term → Term → Prop where
  | root (a b c) : Fire (s ◇ a ◇ b ◇ c) (a ◇ c ◇ (b ◇ c))
  | left {a b} (c) : Fire a b → Fire (a ◇ c) (b ◇ c)

variable {a b c : Term}

theorem Fire.deep (h : Fire a b) : ∃ f x y z, a=f ◇ x ◇ y ◇ z := by
  induction h with
  | root => exact ⟨_,_,_,_,rfl⟩
  | left _ _ ih => obtain ⟨f,x,y,z,rfl⟩ := ih; exact ⟨_,_,_,_,rfl⟩

theorem Fire.lo (h : Fire a b) : contract a = some b := by
  induction h with
  | root => rw [contract]; rfl
  | left c h ih =>
    obtain ⟨f,x,y,z,rfl⟩ := h.deep
    rw [contract,show TwoScans.Frames.root (f ◇ x ◇ y ◇ z) c = none by rfl,ih]

inductive Plan (Q : Type) where
  | skip
  | one (t : Q) (frozen : Option Q)
  | seq (first second : Plan Q)
local infixr:52 " ▷ " => Plan.seq

namespace Plan
variable {Q : Type}
def cost : Plan Q → Nat
  | .skip => 0
  | .one _ _ => 1
  | .seq p q => p.cost + q.cost

def act (op : Q → Q → Q) : Plan Q → Q → Q
  | .skip => id
  | .one _ none => id
  | .one _ (some w) => (op · w)
  | .seq p q => p.act op ∘ q.act op

def hits (op : Q → Q → Q) : Plan Q → List Q
  | .skip => []
  | .one a _ => [a]
  | .seq p q => p.hits op ++ (q.hits op).map (p.act op)
end Plan

inductive Executes : Plan Term → Term → Term → Prop where
  | skip (t) : Executes .skip t t
  | one {a b : Term} (w : Option Term) :
      Fire a ((Plan.one a w).act app b) → Executes (.one a w) a b
  | seq {p q : Plan Term} {a b c : Term} : Executes p a b → Executes q b c → Executes (p ▷ q) a c

def Preserves (C : Term → Term) := ∀ ⦃a b⦄, Fire a b → Fire (C a) (C b)
variable {p q : Plan Term}

theorem Plan.keeps (p : Plan Term) : Preserves (p.act app) := by
  induction p with
  | skip => exact fun _ _ h => h
  | one a w =>
    cases w with
    | none => exact fun _ _ h => h
    | some w => exact fun _ _ h => .left w h
  | seq p q hp hq => exact fun _ _ h => hp (hq h)

theorem Executes.actual (e : Executes p a b) (C : Term → Term) (h : Preserves C) :
    run (C a) p.cost = C (p.act app b) ∧
    (∀ i < p.cost, contract (run (C a) i) = some (run (C a) (i+1))) ∧
    (∀ t, t ∈ (p.hits app).map C ↔ ∃ i < p.cost, run (C a) i=t) := by
  induction e generalizing C with
  | skip t => simp [Plan.cost,Plan.act,Plan.hits,run]
  | @one a b w e =>
    have g := (h e).lo
    have d : run (C a) 1 = C ((Plan.one a w).act app b) := by
      rw [run,run,g]; rfl
    refine ⟨d, ?_, ?_⟩
    · intro i hi
      have : i = 0 := Nat.lt_one_iff.mp hi
      subst i; exact (show contract (C a)=some (run (C a) 1) by rw [d]; exact g)
    · simp [Plan.hits, Plan.cost, Nat.lt_one_iff, run, eq_comm]
  | @seq p q a b c e f ih jh =>
    obtain ⟨r,s,t⟩ := ih C h
    obtain ⟨u,v,w⟩ := jh (C ∘ p.act app) (fun _ _ h' => h (p.keeps h'))
    have back (j) : run (C a) (p.cost+j) = run ((C ∘ p.act app) b) j := by
      rw [tail_run,r]; rfl
    rw [Plan.cost,Plan.act,back]
    refine ⟨u,?_,?_⟩
    · intro i hi
      by_cases k : i<p.cost
      · exact s _ k
      · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt k)
        rw [Nat.add_assoc,back,back]; exact v _ (by omega)
    · intro z
      rw [Plan.hits,List.map_append,List.map_map,List.mem_append,t,w]
      constructor
      · rintro (⟨i,hi,ez⟩|⟨i,hi,ez⟩)
        · exact ⟨i,by omega,ez⟩
        · exact ⟨p.cost+i,by omega,(back i).trans ez⟩
      · rintro ⟨i,hi,ez⟩
        by_cases k : i<p.cost
        · exact .inl ⟨i,k,ez⟩
        · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt k)
          exact .inr ⟨j,by omega,(back j).symm.trans ez⟩

def D (b : Term) := s ◇ s ◇ b
def simple (b u w : Term) := Plan.one (s ◇ u ◇ b ◇ w) (some (b ◇ w))
def double (b u w : Term) := Plan.one (D b ◇ u ◇ w) none ▷ simple (b ◇ u) u w

theorem simple_exec (b u w) : Executes (simple b u w) (s ◇ u ◇ b ◇ w) (u ◇ w) :=
  .one _ (.root _ _ _)

theorem double_exec (b u w) : Executes (double b u w) (D b ◇ u ◇ w) (u ◇ w) :=
  .seq (.one _ (.left w (.root _ _ _))) (simple_exec _ _ _)

structure Seed where
  l : Term
  m : Term
  r : Term

namespace Seed
variable (d : Seed)
def y := s ◇ D d.m ◇ D d.r
def x := s ◇ D d.l ◇ d.y
def W (z) := D d.m ◇ z ◇ (D d.r ◇ z)

inductive Chain where
  | base
  | short (b : Term) (rest : Chain)
  | long (b : Term) (rest : Chain)

def chain (d : Seed) : Chain → Term
  | .base => d.x
  | .short b u => s ◇ d.chain u ◇ b
  | .long b u => D b ◇ d.chain u

def scan (d : Seed) : Chain → Term → Plan Term
  | .base, _ => .skip
  | .short b u,w => simple b (d.chain u) w ▷ d.scan u w
  | .long b u,w => double b (d.chain u) w ▷ d.scan u w

def weight : Chain → Nat
  | .base => 0
  | .short _ u => 1 + weight u
  | .long _ u => 2 + weight u

theorem scan_exec (u w) : Executes (d.scan u w) (d.chain u ◇ w) (d.x ◇ w) := by
  induction u with
  | base => exact .skip _
  | short b u ih => exact .seq (simple_exec _ _ _) ih
  | long b u ih => exact .seq (double_exec _ _ _) ih

theorem scan_cost (u w) : (d.scan u w).cost = weight u := by
  induction u <;> simp [scan,weight,Plan.cost,double,simple, *]

def turn (u : Chain) := Chain.long d.r u
def block (u : Chain) : Plan Term :=
  let z := d.chain u
  let v := d.chain (d.turn u)
  let yv := d.y ◇ v
  let yyv := d.y ◇ yv
  double d.m z v ▷ d.scan u v ▷ .one (d.x ◇ v) none ▷
    double d.l v yv ▷ d.scan (d.turn u) yv ▷ .one (d.x ◇ yv) none ▷
    double d.l yv yyv ▷ .one (yv ◇ yyv) (some yyv)

theorem block_exec (u) : Executes (d.block u) (d.W (d.chain u)) (d.W (d.chain (d.turn u))) := by
  let z := d.chain u
  let v := d.chain (d.turn u)
  let yv := d.y ◇ v
  let yyv := d.y ◇ yv
  refine .seq (double_exec d.m z v) (.seq (d.scan_exec u v) ?_)
  refine .seq (.one none (.root (D d.l) d.y v)) (.seq (double_exec d.l v yv) ?_)
  refine .seq (d.scan_exec (d.turn u) yv) (.seq (.one none (.root (D d.l) d.y yv)) ?_)
  exact .seq (double_exec d.l yv yyv) (.one (some yyv) (.left yyv (.root _ _ _)))

theorem block_cost (u) : (d.block u).cost = 2*weight u+11 := by
  simp only [block,Plan.cost,double,simple,scan_cost,turn,weight]; omega

theorem physical (u) (C : Term → Term) (h : Preserves C) :
    let t := C (d.W (d.chain u))
    let n := 2*weight u+11
    run t n = C ((d.block u).act app (d.W (d.chain (d.turn u)))) ∧
    (∀ i < n, contract (run t i) = some (run t (i+1))) ∧
    (∀ v, v ∈ ((d.block u).hits app).map C ↔ ∃ i < n, run t i = v) := by
  have g := (d.block_exec u).actual C h
  rw [d.block_cost] at g
  exact g

theorem classical_example :
    let A := D s
    let d : Seed := ⟨s,s,s⟩
    run (A ◇ A ◇ A) 7 = d.W d.x ◇ (s ◇ d.y ◇ d.x) := by rfl

end Seed
end SpineOrbit
