import DirectCertified

/-! Finite-depth history queries. A run includes its full list of predecessor
configurations. An independently initialized S computation answers each depth
query. This states no correspondence of incompatible raw S reduction branches. -/

namespace MultiwayFrontier
open TwoScans TwoScans.Automata TwoScans.Frames Turing
variable {C : Type} [Primcodable C] [Inhabited C]

/-- Newest configuration first. Distinct histories with a common current configuration
remain distinct as soon as they have differing predecessors. -/
inductive History (succs : C → List C) (start : C) : Nat → List C → Prop where
  | initial : History succs start 0 [start]
  | step {n h u v} : History succs start n (u::h) → v ∈ succs u →
      History succs start (n+1) (v::u::h)

def grow (succs : C → List C) (f : List (List C)) : List (List C) :=
  f.flatMap fun h => (succs h.headI).map (· :: h)

def level (succs : C → List C) (start : C) (n : Nat) : List (List C) :=
  Nat.rec [[start]] (fun _ prev => grow succs prev) n

omit [Primcodable C] [Inhabited C] in
theorem nonempty {succs : C → List C} {start n h} (ok : History succs start n h) : h ≠ [] := by
  cases ok <;> simp

omit [Primcodable C] in
theorem level_exact (succs : C → List C) (start : C) (n : Nat) (h : List C) :
    h ∈ level succs start n ↔ History succs start n h := by
  induction n generalizing h with
  | zero =>
    constructor
    · intro m; simp [level] at m; subst h; exact .initial
    · intro m; cases m; simp [level]
  | succ n ih =>
    change h ∈ (level succs start n).flatMap _ ↔ _
    constructor
    · intro m
      obtain ⟨w,hw,hm⟩ := List.mem_flatMap.mp m
      have hvalid := (ih w).mp hw
      cases w with
      | nil => exact (nonempty hvalid rfl).elim
      | cons u tail =>
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
        exact .step hvalid hv
    · intro hvalid
      cases hvalid with
      | @step _ tail u v prev edge =>
        apply List.mem_flatMap.mpr
        exact ⟨u::tail, (ih _).mpr prev, List.mem_map.mpr ⟨v,edge,rfl⟩⟩

theorem grow_prim {succs : C → List C} (finiteStep : Primrec succs) : Primrec (grow succs) := by
  apply Primrec.list_flatMap Primrec.id
  change Primrec (fun z : List (List C) × List C => (succs z.2.headI).map (· :: z.2))
  apply Primrec.list_map (finiteStep.comp (Primrec.list_headI.comp Primrec.snd))
  exact (Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂

theorem level_prim {succs : C → List C} (finiteStep : Primrec succs) : Primrec₂ (level succs) := by
  change Primrec (fun z : C × Nat => level succs z.1 z.2)
  apply Primrec.nat_rec' (g := fun z : C × Nat => [[z.1]]) (h := fun (_ : C × Nat) (p : Nat × List (List C)) => grow succs p.2) Primrec.snd
  · exact Primrec.list_cons.comp (Primrec.list_cons.comp Primrec.fst (Primrec.const [])) (Primrec.const [])
  · exact ((grow_prim finiteStep).comp (Primrec.snd.comp Primrec.snd)).to₂

/-- A simple injective wire format sufficient for this query theorem. It can be
very large. Taking the length inverts the unary representation. -/
def unary (n : Nat) := (List.range n).map fun _ => true

@[simp] theorem unary_length (n : Nat) : (unary n).length = n := by simp [unary]

theorem unary_prim : Primrec unary :=
  Primrec.list_map Primrec.list_range (Primrec.const true).to₂

def query (a : C) (n : Nat) : List Bool :=
  unary (Nat.pair (Encodable.encode a) n)

def frontBits (f : List (List C)) : List Bool := unary (Encodable.encode f)

def parse (bits : List Bool) : Option (List (List C)) := Encodable.decode (α := List (List C)) bits.length

omit [Inhabited C] in
theorem roundtrip (f : List (List C)) : parse (frontBits f) = some f := by simp [frontBits,parse]

def answer (succs : C → List C) (bits : List Bool) : List Bool :=
  let (a,n) := bits.length.unpair
  frontBits (level succs ((Encodable.decode (α := C) a).getD default) n)

theorem answer_prim {succs : C → List C} (finiteStep : Primrec succs) : Primrec (answer succs) := by
  have pair := Primrec.unpair.comp (Primrec.list_length (α := Bool))
  have first := Primrec.fst.comp pair
  have second := Primrec.snd.comp pair
  have start := Primrec.option_getD.comp (Primrec.decode.comp first) (Primrec.const (default : C))
  exact unary_prim.comp (Primrec.encode.comp ((level_prim finiteStep).comp start second))

@[simp] theorem answer_query (succs : C → List C) (a : C) (n : Nat) :
    answer succs (query a n) = frontBits (level succs a n) := by simp [answer,query]

set_option linter.style.haveILetI false
/-- The concrete interface is the previously checked direct S compiler and reader.
For every effectively presented finite branching rule with primitive recursive
successor list, one program answers *all* initial configuration and depth queries,
and the returned frontier is exact in both directions. -/
theorem frontier_query :
    ∃ (P : Type) (fp : FinStates P) (dp : DecidableEq P) (st : Inhabited P)
      (M : @TM0.Machine UniversalPost.Cell P st), letI := fp; letI := dp; letI := st
      Regular (fun t => ∃ y, DirectCertified.read P t = some y) ∧
      ∀ (succs : C → List C), Primrec succs → ∃ p : List Bool, ∀ (a : C) (n : Nat),
        (∀ b, (∃ j, DirectCertified.read P (rounds j (DirectCertified.encode M p (query a n))) = some b) ↔
          b = frontBits (level succs a n)) ∧
        (∀ h, h ∈ level succs a n ↔ History succs a n h) := by
  obtain ⟨P,fp,dp,st,M,_,_,regular,_,graph⟩ := DirectCertified.universality
  letI := fp
  letI := dp
  letI := st
  refine ⟨P,fp,dp,st,M,regular,?_⟩
  intro succs finiteStep
  obtain ⟨p,ok⟩ := graph _ (answer_prim finiteStep).to_comp.partrec
  refine ⟨p,fun a n => ⟨fun b => ?_,level_exact succs a n⟩⟩
  exact (ok (query a n) b).trans (by simp)

/-- The cumulative report retains short terminal runs as well as all ancestors.
Histories are represented extensionally by membership even when a table lists
the same transition more than once. -/
def through (succs : C → List C) (a : C) (n : Nat) :=
  (List.range (n+1)).flatMap (level succs a)

omit [Primcodable C] in
theorem through_exact (succs : C → List C) (a : C) (n : Nat) (h : List C) :
    h ∈ through succs a n ↔ ∃ k ≤ n, History succs a k h := by
  simp only [through,List.mem_flatMap,List.mem_range,Nat.lt_succ_iff,level_exact]

omit [Primcodable C] in
theorem through_persists (succs : C → List C) (a : C) {m n : Nat} (later : m ≤ n) :
    ∀ h ∈ through succs a m, h ∈ through succs a n := by
  intro h hh
  obtain ⟨k,km,path⟩ := (through_exact succs a m h).mp hh
  exact (through_exact succs a n h).mpr ⟨k,km.trans later,path⟩

theorem through_prim {succs : C → List C} (finiteStep : Primrec succs) : Primrec₂ (through succs) := by
  change Primrec (fun z : C × Nat => (List.range (z.2+1)).flatMap (level succs z.1))
  exact Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd))
    ((level_prim finiteStep).comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂

def cumulativeAnswer (succs : C → List C) (bits : List Bool) : List Bool :=
  let (a,n) := bits.length.unpair
  frontBits (through succs ((Encodable.decode (α := C) a).getD default) n)

theorem cumulative_prim {succs : C → List C} (finiteStep : Primrec succs) : Primrec (cumulativeAnswer succs) := by
  have pair := Primrec.unpair.comp (Primrec.list_length (α := Bool))
  have initial := Primrec.option_getD.comp (Primrec.decode.comp (Primrec.fst.comp pair))
    (Primrec.const (default : C))
  exact unary_prim.comp (Primrec.encode.comp ((through_prim finiteStep).comp initial (Primrec.snd.comp pair)))

@[simp] theorem cumulative_query (succs : C → List C) (a : C) (n : Nat) :
    cumulativeAnswer succs (query a n) = frontBits (through succs a n) := by simp [cumulativeAnswer,query]

/-! Standard two-sided tape presentation: (state, reversed left half, inclusive
right half); each omitted square is blank zero. A finite table gives any finite
number of alternatives at a key. State and symbol names are natural numbers. -/
namespace TapeMachine
abbrev Config := Nat × List Nat × List Nat
abbrev Instr := Nat × Nat × Bool
abbrev Table := List ((Nat × Nat) × List Instr)

def execute (t : Config) (i : Instr) : Config :=
  let tail := t.2.2.tail
  if i.2.2 then (i.1,i.2.1 :: t.2.1,tail)
  else (i.1,t.2.1.tail,t.2.1.headI :: i.2.1 :: tail)

def successors (table : Table) (t : Config) : List Config :=
  ((table.lookup (t.1,t.2.2.headI)).getD []).map (execute t)

theorem execute_prim : Primrec₂ execute := by
  change Primrec (fun z : Config × Instr => execute z.1 z.2)
  have state : Primrec (fun z : Config × Instr => z.2.1) := Primrec.fst.comp Primrec.snd
  have write : Primrec (fun z : Config × Instr => z.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have dir : Primrec (fun z : Config × Instr => z.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have lhsTape : Primrec (fun z : Config × Instr => z.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have rhsTape : Primrec (fun z : Config × Instr => z.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have tail := Primrec.list_tail.comp rhsTape
  have straight := state.pair ((Primrec.list_cons.comp write lhsTape).pair tail)
  have back := state.pair ((Primrec.list_tail.comp lhsTape).pair
    (Primrec.list_cons.comp (Primrec.list_headI.comp lhsTape) (Primrec.list_cons.comp write tail)))
  exact (Primrec.cond dir straight back).of_eq (by intro z; cases e : z.2.2.2 <;> simp [execute,e])

theorem successors_prim (table : Table) : Primrec (successors table) := by
  have state : Primrec (fun t : Config => t.1) := Primrec.fst
  have rhsTape : Primrec (fun t : Config => t.2.2) := Primrec.snd.comp Primrec.snd
  have key := state.pair (Primrec.list_headI.comp rhsTape)
  have entries := Primrec.option_getD.comp (Primrec.listLookup.comp key (Primrec.const table)) (Primrec.const [])
  exact Primrec.list_map entries execute_prim

end TapeMachine

set_option linter.style.haveILetI false
/-- One pure-S evaluator handles every finite nondeterministic tape table, start
configuration and depth. The depth is supplied in the input of each query. -/
theorem tape_frontiers :
    ∃ (P : Type) (fp : FinStates P) (dp : DecidableEq P) (st : Inhabited P)
      (M : @TM0.Machine UniversalPost.Cell P st), letI := fp; letI := dp; letI := st
      Regular (fun t => ∃ y, DirectCertified.read P t = some y) ∧
      ∀ table : TapeMachine.Table, ∃ p : List Bool, ∀ (a : TapeMachine.Config) (n : Nat),
        (∀ b, (∃ j, DirectCertified.read P (rounds j (DirectCertified.encode M p (query a n))) = some b) ↔
          b = frontBits (level (TapeMachine.successors table) a n)) ∧
        (∀ h, h ∈ level (TapeMachine.successors table) a n ↔ History (TapeMachine.successors table) a n h) := by
  obtain ⟨P,fp,dp,st,M,reg,works⟩ := frontier_query (C := TapeMachine.Config)
  exact ⟨P,fp,dp,st,M,reg,fun table => works _ (TapeMachine.successors_prim table)⟩

set_option linter.style.haveILetI false
/-- The accumulated history set, including branches halted below n, is returned
by a weak fixed reader. Only the depth-query presentations are compared across n. -/
theorem tape_history_sets :
    ∃ (P : Type) (fp : FinStates P) (dp : DecidableEq P) (st : Inhabited P)
      (M : @TM0.Machine UniversalPost.Cell P st), letI := fp; letI := dp; letI := st
      Regular (fun t => ∃ y, DirectCertified.read P t = some y) ∧
      ∀ table : TapeMachine.Table, ∃ p : List Bool, ∀ (a : TapeMachine.Config) (n : Nat),
        (∀ b, (∃ j, DirectCertified.read P (rounds j (DirectCertified.encode M p (query a n))) = some b) ↔
          b = frontBits (through (TapeMachine.successors table) a n)) ∧
        (∀ h, h ∈ through (TapeMachine.successors table) a n ↔ ∃ k ≤ n, History (TapeMachine.successors table) a k h) := by
  obtain ⟨P,fp,dp,st,M,_,_,regular,_,graph⟩ := DirectCertified.universality
  letI := fp
  letI := dp
  letI := st
  refine ⟨P,fp,dp,st,M,regular,?_⟩
  intro table
  obtain ⟨p,ok⟩ := graph _ (cumulative_prim (TapeMachine.successors_prim table)).to_comp.partrec
  refine ⟨p,fun a n => ⟨fun b => ?_,through_exact _ a n⟩⟩
  exact (ok (query a n) b).trans (by simp)

end MultiwayFrontier

#print axioms MultiwayFrontier.frontier_query
#print axioms MultiwayFrontier.tape_frontiers

#print axioms MultiwayFrontier.tape_history_sets
