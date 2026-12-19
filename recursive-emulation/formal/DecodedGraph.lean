import ExactMultiway

/-!
A graph obtained by identifying histories with the same decoded oriented tape.
This supplement uses only the definitions and theorems of ExactMultiway.
Run 'lake build ExactMultiway' in the extracted project, then
'lake env lean /absolute/path/to/DecodedGraph.lean'.

The graph uses equality of DirectMemory.Tape, including direction and the two
stored finite lists. It is an observation of terms. No equality of the raw
S terms for different traces is postulated. Both visible predicates range
only over the finite current report and call the structural query function.
-/
namespace Shield.DecodedGraph
open TwoScans DirectMemory MultiwayFork
open MultiwayObstruction (Reach)
open MultiwayProduct (History SetOfWords)
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
variable {tags : Tags Q Γ} {δ : Choices Q Γ} {blank : Γ}
variable {x y z : Tape Q Γ} {b : Bool} {t : Term} {w : History}

/-- Compute a vertex by reading one of the visible histories. -/
def Vertex (tags : Tags Q Γ) (t : Term) (y : Tape Q Γ) : Prop :=
  ∃ w ∈ report tags t, query tags t w = some y

/-- Edges use one-bit extensions. Vertices are indexed by configuration alone. -/
def Edge (tags : Tags Q Γ) (t : Term) (y : Tape Q Γ) (b : Bool) (z : Tape Q Γ) : Prop :=
  ∃ w ∈ report tags t, query tags t w = some y ∧ query tags t (w ++ [b]) = some z

omit [DecidableEq Q] [DecidableEq Γ] in
theorem last_step (r : Run δ blank x w y) :
    Run δ blank x (w ++ [b]) z ↔ Heap.tapeStep (δ b) blank y = some z := by
  induction r with
  | nil =>
    constructor
    · intro p
      cases p with
      | cons _ e rest => cases rest; exact e
    · intro e
      exact .cons b e (.nil _)
  | cons a first _ ih =>
    constructor
    · intro p
      cases p with
      | cons _ e rest =>
        rw [first] at e
        cases e
        exact ih.mp rest
    · exact fun e => .cons a first (ih.mpr e)

theorem vertex_exact (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) (x y : Tape Q Γ) :
    (∃ t, Reach (input tags δ blank x) t ∧ Vertex tags t y) ↔
      ∃ w, Run δ blank x w y := by
  constructor
  · rintro ⟨_,r,w,_,q⟩
    exact ⟨w,((query_iff r w y).mp q).2⟩
  · rintro ⟨w,r⟩
    obtain ⟨t,h,q⟩ := (query_legal tags w y).mpr r
    exact ⟨t,h,w,((query_iff h w y).mp q).1,q⟩

/-- No spurious or missing labelled edges, including edges ending at a
previously seen configuration. This equality is over the whole reduction cone. -/
theorem edge_exact (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) (x y : Tape Q Γ)
    (b : Bool) (z : Tape Q Γ) :
    (∃ t, Reach (input tags δ blank x) t ∧ Edge tags t y b z) ↔
      (∃ w, Run δ blank x w y) ∧ Heap.tapeStep (δ b) blank y = some z := by
  constructor
  · rintro ⟨_,rt,w,_,p,q⟩
    have r := ((query_iff rt _ _).mp p).2
    exact ⟨⟨w,r⟩,(last_step r).mp ((query_iff rt _ _).mp q).2⟩
  · rintro ⟨⟨w,r⟩,e⟩
    obtain ⟨t,rt,q⟩ := (query_legal tags _ _).mpr ((last_step r).mpr e)
    have mem := closed rt w [b] ((query_iff rt _ _).mp q).1
    exact ⟨t,rt,w,mem,(query_iff rt _ _).mpr ⟨mem,r⟩,q⟩

/-- Simultaneous visibility for a finite set of histories, using any path
satisfying the same sufficient condition as in the main proof. -/
theorem uniform {p : Nat → Term} (start : p 0 = input tags δ blank x)
    (step : ∀ i, Reach (p i) (p (i+1))) (fair : DevelopmentFair p) (I : SetOfWords) :
    ∃ n, ∀ j ≥ n, ∀ w ∈ I, ∀ y, Run δ blank x w y → query tags (p j) w = some y := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨0,fun _ _ _ a => (Finset.notMem_empty _ a).elim⟩
  | @insert w I _ ih =>
    obtain ⟨n,h⟩ := ih
    by_cases valid : Legal δ blank x w
    · obtain ⟨y,r⟩ := valid
      obtain ⟨m,k⟩ := query_fair start step fair r
      refine ⟨max n m,?_⟩
      intro j hj a ha z rz
      rcases Finset.mem_insert.mp ha with rfl | mem
      · rw [← run_unique r rz]
        exact k j (le_trans (le_max_right _ _) hj)
      · exact h j (le_trans (le_max_left _ _) hj) a mem z rz
    · refine ⟨n,?_⟩
      intro j hj a ha z rz
      rcases Finset.mem_insert.mp ha with rfl | mem
      · exact (valid ⟨z,rz⟩).elim
      · exact h j hj a mem z rz

def words : Nat → SetOfWords
  | 0 => {[]}
  | n+1 => insert [] (((words n).image (false :: ·)) ∪ ((words n).image (true :: ·)))

theorem mem_words (n) (w : History) : w ∈ words n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words,ih]

/-- The finite observations obtained by truncating the histories at k
and then identifying equal oriented configurations (including at different depths). -/
def VertexThrough (tags : Tags Q Γ) (t : Term) (k : Nat) (y : Tape Q Γ) : Prop :=
  ∃ w ∈ report tags t, w.length ≤ k ∧ query tags t w = some y

def EdgeThrough (tags : Tags Q Γ) (t : Term) (k : Nat) (y : Tape Q Γ) (b : Bool)
    (z : Tape Q Γ) : Prop :=
  ∃ w ∈ report tags t, w.length < k ∧ query tags t w = some y ∧
    query tags t (w ++ [b]) = some z

/-- At each finite depth the entire projected graph is correct simultaneously
from some point onwards. A source at depth k contributes a vertex, but its
outgoing edges require a path of length k+1 unless already seen earlier. -/
theorem graph_through {p : Nat → Term} (start : p 0 = input tags δ blank x)
    (step : ∀ i, Reach (p i) (p (i+1))) (fair : DevelopmentFair p) (k : Nat) :
    ∃ n, ∀ j ≥ n,
      (∀ y, VertexThrough tags (p j) k y ↔
        ∃ w : History, w.length ≤ k ∧ Run δ blank x w y) ∧
      (∀ y b z, EdgeThrough tags (p j) k y b z ↔
        (∃ w : History, w.length < k ∧ Run δ blank x w y) ∧
          Heap.tapeStep (δ b) blank y = some z) := by
  obtain ⟨n,h⟩ := uniform start step fair (words k)
  have path (i) : Reach (input tags δ blank x) (p i) := by
    induction i with
    | zero => rw [start]
    | succ i ih => exact ih.trans (step i)
  refine ⟨n,?_⟩
  intro j hj
  have see (a : History) (len : a.length ≤ k) (v) (r : Run δ blank x a v) :=
    h j hj a ((mem_words k a).mpr len) v r
  have read_at := query_iff (path j)
  constructor
  · intro y
    constructor
    · rintro ⟨w,_,l,q⟩
      exact ⟨w,l,((read_at _ _).mp q).2⟩
    · rintro ⟨w,l,r⟩
      have q := see w l y r
      exact ⟨w,((read_at _ _).mp q).1,l,q⟩
  · intro y b z
    constructor
    · rintro ⟨w,_,l,py,pz⟩
      have r := ((read_at _ _).mp py).2
      exact ⟨⟨w,l,r⟩,(last_step r).mp ((read_at _ _).mp pz).2⟩
    · rintro ⟨⟨w,l,r⟩,e⟩
      have py := see w (Nat.le_of_lt l) y r
      have len : (w ++ [b]).length ≤ k := by simp; omega
      exact ⟨w,((read_at _ _).mp py).1,l,py,see _ len _ ((last_step r).mpr e)⟩

/-- A concrete choice of path with no scheduling hypothesis. -/
theorem canonical_graph (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ)
    (x : Tape Q Γ) (k : Nat) :
    let p := MultiwayChain.full (input tags δ blank x)
    ∃ n, ∀ j ≥ n,
      (∀ y, VertexThrough tags (p j) k y ↔
        ∃ w : History, w.length ≤ k ∧ Run δ blank x w y) ∧
      (∀ y b z, EdgeThrough tags (p j) k y b z ↔
        (∃ w : History, w.length < k ∧ Run δ blank x w y) ∧
          Heap.tapeStep (δ b) blank y = some z) := by
  exact graph_through (p:=MultiwayChain.full (input tags δ blank x)) rfl
    (fun i => MultiwayChain.develops (Nat.le_succ i))
    (fun i => ⟨i+1,Nat.le_succ i,.refl⟩) k

end Shield.DecodedGraph
