import FiniteBranching

/-!
One compiled S-term, one finite-interface reader. Code parsing uses no
transition list or input. Conventional configurations use Mathlib's blank-
padded Turing.Tape. The parameter absolute retains head displacement from
the initial head if true. If false it identifies translations.
-/

namespace Shield.FiniteBranching
open DirectMemory MultiwayFork
open MultiwayProduct (History)
open TwoScans
open MultiwayObstruction (Reach)

variable {Q Γ : Type} [Inhabited Γ] {N : Nat}


def parseAux (i : Nat) : History → Option (List Act)
  | [] => if i = 0 then some [] else none
  | true::false::w => parseAux (i+1) w
  | false::false::w => (parseAux 0 w).map ((i,none)::·)
  | false::true::b::w => (parseAux 0 w).map ((i,some b)::·)
  | _ => none

theorem parse_block (i n : Nat) (d : Dir) (w : History) :
    parseAux i (choose n d ++ w) = (parseAux 0 w).map ((i+n,d)::·) := by
  induction n generalizing i with
  | zero => cases d <;> rfl
  | succ n ih =>
    rw [choose,List.cons_append,List.cons_append,parseAux,ih,Nat.add_right_comm]
    rfl

theorem parse_encode (w : List Act) : parseAux 0 (encode w) = some w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rcases a with ⟨n,d⟩
    rw [show encode ((n,d)::w) = choose n d ++ encode w from List.flatMap_cons,
      parse_block,ih,Nat.zero_add]
    rfl

/-- Displacement per machine instruction, inferred solely from its code. -/
def shift (absolute : Bool) (a : Act) : Int :=
  if absolute then match a.2 with
    | none => 0
    | some true => 1
    | some false => -1
  else 0

def offset (absolute : Bool) (w : List Act) : Int := (w.map (shift absolute)).sum

theorem offset_snoc (absolute : Bool) (w : List Act) (a : Act) :
    offset absolute (w ++ [a]) = offset absolute w + shift absolute a := by
  simp [offset]

abbrev Site (Q Γ : Type) [Inhabited Γ] := Int × Config Q Γ

def stepAt (M : Table Q Γ N) (absolute : Bool) (y : Site Q Γ) (a : Act) :
    Option (Site Q Γ) :=
  (next M y.2 a).map (fun c => (y.1 + shift absolute a,c))

def arrives (M : Table Q Γ N) (absolute : Bool) (x : Tape Q Γ)
    (w : List Act) (y : Site Q Γ) : Prop :=
  path M (lift x) w = some y.2 ∧ offset absolute w = y.1

theorem arrives_snoc {M : Table Q Γ N} {absolute : Bool} {x : Tape Q Γ}
    {w : List Act} {a : Act} {y z : Site Q Γ} (h : arrives M absolute x w y) :
    arrives M absolute x (w ++ [a]) z ↔ stepAt M absolute y a = some z := by
  obtain ⟨p,o⟩ := h
  rcases z with ⟨pos,c⟩
  unfold arrives stepAt
  rw [last_step p,offset_snoc,o]
  cases next M y.2 a <;> simp [and_comm]

/- Endpoints at complete instruction boundaries. Any successful read
supplies a concrete list of bits and a concrete decoded oriented tape. -/
variable [DecidableEq Q] [DecidableEq Γ]

abbrev Interface (Q Γ : Type) (N : Nat) := Tags (Ctrl Q N) Γ

def origin (tags : Interface Q Γ N) (M : Table Q Γ N) (x : Tape Q Γ) :=
  input tags (binary M) default (prepare N x)

/-- A finite collection of candidate action words, made by parsing the current
report. Failed parses contribute at most the empty list, which is independently
checked against the current query. -/
def candidates (tags : Interface Q Γ N) (t : Term) : Finset (List Act) :=
  (report tags t).image fun h => (parseAux 0 h).getD []

def visible (tags : Interface Q Γ N) (absolute : Bool) (t : Term)
    (w : List Act) (y : Site Q Γ) : Prop :=
  (query tags t (encode w)).map lift = some (ready y.2) ∧ offset absolute w = y.1

def Vertex (tags : Interface Q Γ N) (absolute : Bool) (t : Term)
    (k : Nat) (y : Site Q Γ) : Prop :=
  ∃ w ∈ candidates tags t, w.length ≤ k ∧ visible tags absolute t w y

def Edge (tags : Interface Q Γ N) (absolute : Bool) (t : Term) (k : Nat)
    (y : Site Q Γ) (a : Act) (z : Site Q Γ) : Prop :=
  ∃ w ∈ candidates tags t, w.length < k ∧ visible tags absolute t w y ∧
    visible tags absolute t (w ++ [a]) z

variable {tags : Interface Q Γ N} {M : Table Q Γ N} {absolute : Bool} {x : Tape Q Γ}
variable {t : Term} {w : List Act} {a : Act} {y z : Site Q Γ}

theorem visible_exact (rt : Reach (origin tags M x) t) :
    visible tags absolute t w y ↔
      encode w ∈ report tags t ∧ arrives M absolute x w y := by
  change Reach (input tags (binary M) default (prepare N x)) t at rt
  constructor
  · rintro ⟨q,o⟩
    obtain ⟨z,read,eq⟩ := Option.map_eq_some_iff.mp q
    obtain ⟨m,r⟩ := (query_iff rt _ _).mp read
    exact ⟨m,(source_iff M x w y.2).mpr ⟨z,r,eq⟩,o⟩
  · rintro ⟨m,p,o⟩
    obtain ⟨z,r,eq⟩ := (source_iff M x w y.2).mp p
    exact ⟨Option.map_eq_some_iff.mpr ⟨z,(query_iff rt _ _).mpr ⟨m,r⟩,eq⟩,o⟩

omit [Inhabited Γ] in
theorem candidate (m : encode w ∈ report tags t) : w ∈ candidates tags t :=
  Finset.mem_image.mpr ⟨_,m,by rw [parse_encode]; rfl⟩

theorem vertex_sound (rt : Reach (origin tags M x) t) (k : Nat)
    (v : Vertex tags absolute t k y) :
    ∃ w : List Act, w.length ≤ k ∧ arrives M absolute x w y := by
  obtain ⟨w,_,l,r⟩ := v
  exact ⟨w,l,((visible_exact rt).mp r).2⟩

theorem edge_sound (rt : Reach (origin tags M x) t) (k : Nat)
    (v : Edge tags absolute t k y a z) :
    (∃ w : List Act, w.length < k ∧ arrives M absolute x w y) ∧
      stepAt M absolute y a = some z := by
  obtain ⟨w,_,l,py,pz⟩ := v
  have r := ((visible_exact rt).mp py).2
  exact ⟨⟨w,l,r⟩,(arrives_snoc r).mp ((visible_exact rt).mp pz).2⟩

/-- Every legal trace can be read from some physical reduct. -/
theorem occurs_iff (tags : Interface Q Γ N) (M : Table Q Γ N) (absolute : Bool)
    (x : Tape Q Γ) (w : List Act) (y : Site Q Γ) :
    (∃ t, Reach (origin tags M x) t ∧ visible tags absolute t w y) ↔
      arrives M absolute x w y := by
  constructor
  · rintro ⟨t,rt,py⟩; exact ((visible_exact rt).mp py).2
  · intro h
    obtain ⟨z,r,_⟩ := (source_iff M x w y.2).mp h.1
    obtain ⟨u,ru,m⟩ := Shield.occurs tags
      (show Legal (binary M) default (prepare N x) (encode w) from ⟨_,r⟩)
    exact ⟨u,ru,(visible_exact (M:=M) (x:=x) ru).mpr ⟨m,h⟩⟩


theorem vertex_iff (tags : Interface Q Γ N) (M : Table Q Γ N) (absolute : Bool)
    (x : Tape Q Γ) (k : Nat) (y : Site Q Γ) :
    (∃ t, Reach (origin tags M x) t ∧ Vertex tags absolute t k y) ↔
      ∃ w : List Act, w.length ≤ k ∧ arrives M absolute x w y := by
  constructor
  · rintro ⟨_,r,h⟩; exact vertex_sound r k h
  · rintro ⟨w,l,arr⟩
    obtain ⟨t,r,h⟩ := (occurs_iff tags M absolute x w y).mpr arr
    exact ⟨t,r,w,candidate ((visible_exact r).mp h).1,l,h⟩

theorem edge_iff (tags : Interface Q Γ N) (M : Table Q Γ N) (absolute : Bool)
    (x : Tape Q Γ) (k : Nat) (y : Site Q Γ) (a : Act) (z : Site Q Γ) :
    (∃ t, Reach (origin tags M x) t ∧ Edge tags absolute t k y a z) ↔
      (∃ w : List Act, w.length < k ∧ arrives M absolute x w y) ∧
        stepAt M absolute y a = some z := by
  constructor
  · rintro ⟨_,r,h⟩; exact edge_sound r k h
  · rintro ⟨⟨w,l,arr⟩,s⟩
    obtain ⟨t,r,h⟩ := (occurs_iff tags M absolute x (w ++ [a]) z).mpr ((arrives_snoc arr).mpr s)
    have mem := ((visible_exact r).mp h).1
    have old := closed (tags:=tags) (δ:=binary M) (blank:=default) (x:=prepare N x) r
      (encode w) (code a) (by simpa [encode] using mem)
    exact ⟨t,r,w,candidate old,l,(visible_exact r).mpr ⟨old,arr⟩,h⟩

/-- Uniform recovery of the entire labelled configuration graph through k.
One cutoff works for every vertex, every edge and both position conventions.
The visible predicates have no transition table parameter. -/
theorem graph_through {p : Nat → Term} (start : p 0 = origin tags M x)
    (steps : ∀ i, Reach (p i) (p (i+1))) (fair : DevelopmentFair p) (k : Nat) :
    ∃ n, ∀ j ≥ n, ∀ abs : Bool,
      (∀ y, Vertex tags abs (p j) k y ↔
        ∃ w : List Act, w.length ≤ k ∧ arrives M abs x w y) ∧
      (∀ y a z, Edge tags abs (p j) k y a z ↔
        (∃ w : List Act, w.length < k ∧ arrives M abs x w y) ∧
          stepAt M abs y a = some z) := by
  let bound := (2*N+3) * k
  obtain ⟨n,h⟩ := DecodedGraph.uniform (tags:=tags) (δ:=binary M)
    (blank:=default) (x:=prepare N x) start steps fair (DecodedGraph.words bound)
  have cone (i) : Reach (origin tags M x) (p i) := by
    induction i with
    | zero => rw [start]
    | succ i ih => exact ih.trans (steps i)
  refine ⟨n,?_⟩
  intro j hj abs
  have see (w : List Act) (y : Site Q Γ) (l : w.length ≤ k) (r : arrives M abs x w y) :
      visible tags abs (p j) w y := by
    have le : (encode w).length ≤ bound := le_trans (length_bound r.1).2 (Nat.mul_le_mul_left _ l)
    obtain ⟨z,run,eq⟩ := (source_iff M x w y.2).mp r.1
    have q := h j hj (encode w) ((DecodedGraph.mem_words _ _).mpr le) z run
    exact ⟨Option.map_eq_some_iff.mpr ⟨_,q,eq⟩,r.2⟩
  constructor
  · intro y
    refine ⟨vertex_sound (cone j) k,?_⟩
    rintro ⟨w,l,r⟩
    have v := see w y l r
    exact ⟨w,candidate ((visible_exact (cone j)).mp v).1,l,v⟩
  · intro y a z
    refine ⟨edge_sound (cone j) k,?_⟩
    rintro ⟨⟨w,l,r⟩,s⟩
    have v := see w y (Nat.le_of_lt l) r
    have l' : (w ++ [a]).length ≤ k := by simp; omega
    exact ⟨w,candidate ((visible_exact (cone j)).mp v).1,l,v,
      see _ z l' ((arrives_snoc r).mpr s)⟩

/-- The canonical pure S schedule has no dependency on the source rules.
Its seed contains the binary-compiled table and the initial tape. -/
theorem canonical_graph (tags : Interface Q Γ N) (M : Table Q Γ N)
    (x : Tape Q Γ) (k : Nat) :
    let p := MultiwayChain.full (origin tags M x)
    ∃ n, ∀ j ≥ n, ∀ abs : Bool,
      (∀ y, Vertex tags abs (p j) k y ↔
        ∃ w : List Act, w.length ≤ k ∧ arrives M abs x w y) ∧
      (∀ y a z, Edge tags abs (p j) k y a z ↔
        (∃ w : List Act, w.length < k ∧ arrives M abs x w y) ∧
          stepAt M abs y a = some z) :=
  graph_through (p:=MultiwayChain.full (origin tags M x)) rfl
    (fun i => MultiwayChain.develops (Nat.le_succ i))
    (fun i => ⟨i+1,Nat.le_succ i,.refl⟩) k

/-- The source rule list may have any finite length, including zero.
The two enumerations and the computed row cap completely determine
the interface in this specialization. Use canonical_graph to fix a shared cap. -/
theorem all_tables (states : Alphabet Q) (symbols : Alphabet Γ)
    (r : Q → Γ → List (Rule Q Γ)) (x : Tape Q Γ) (k : Nat) :
    let M := tabulate states symbols r
    let tags := alphabet states symbols (cap states symbols r)
    let p := MultiwayChain.full (origin tags M x)
    ∃ n, ∀ j ≥ n, ∀ abs : Bool,
      (∀ y, Vertex tags abs (p j) k y ↔
        ∃ w : List Act, w.length ≤ k ∧ arrives M abs x w y) ∧
      (∀ y a z, Edge tags abs (p j) k y a z ↔
        (∃ w : List Act, w.length < k ∧ arrives M abs x w y) ∧
          stepAt M abs y a = some z) :=
  canonical_graph _ _ _ _

end Shield.FiniteBranching
