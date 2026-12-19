import MultiwayCuts
import Mathlib.Data.Nat.Find

/-! Executable, source-assisted certificates. A licensed source transition
selects an actual directory branch. We reduce inside a distinguished context,
keeping its surrounding raw S term. This does not identify its history with
a finite-state observer of an arbitrary raw reduct. -/
namespace MultiwayExhibit
open TwoScans TwoScans.Term TwoScans.Frames DirectS DirectMemory DirectMemory.Encoding
open MultiwayCuts MultiwayFork
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

/-- Enumerate actual subtrees and their one-hole contexts. -/
def entries (t : Term) : List (Term × Context) :=
  match t with
  | .s => [(t,.hole)]
  | .app l r =>
    (t,.hole) :: ((entries l).map (fun (u,c) => (u, .left c r)) ++
      (entries r).map (fun (u,c) => (u, .right l c)))

theorem entries_fill {t u : Term} {c : Context} (mem : (u,c) ∈ entries t) : c.fill u = t := by
  induction t generalizing u c with
  | s =>
    obtain ⟨rfl,rfl⟩ : u = s ∧ c = .hole := by simpa [entries] using mem
    rfl
  | app l r il ir =>
    simp only [entries,List.mem_cons,List.mem_append,List.mem_map] at mem
    rcases mem with h | ⟨⟨u',c'⟩,hm,h⟩ | ⟨⟨u',c'⟩,hm,h⟩
    · cases h; rfl
    · cases h; exact congrArg (fun a => a.app r) (il hm)
    · cases h; exact congrArg (Term.app l) (ir hm)

theorem entries_complete {u t : Term} {p : List Bool} (atP : atPath t p = some u) :
    ∃ c, (u,c) ∈ entries t := by
  induction p generalizing t with
  | nil =>
    have eq : t=u := by simpa [DirectMemory.Decode.at_nil] using atP
    subst t; exact ⟨.hole,by cases u <;> simp [entries]⟩
  | cons b p ih =>
    cases t with
    | s => simp [atPath] at atP
    | app l r =>
      cases b with
      | false =>
        obtain ⟨c,h⟩ := ih (t:=l) atP
        exact ⟨.left c r, .tail _ (List.mem_append_left _ (List.mem_map.mpr ⟨(u,c),h,rfl⟩))⟩
      | true =>
        obtain ⟨c,h⟩ := ih (t:=r) atP
        exact ⟨.right l c, .tail _ (List.mem_append_right _ (List.mem_map.mpr ⟨(u,c),h,rfl⟩))⟩

def locate (u t : Term) := (entries t).find? (fun row => decide (row.1 = u))

theorem present {u t : Term} (h : Native t u) : ∃ n, (locate u (rounds n t)).isSome = true := by
  obtain ⟨n,p,h⟩ := h
  obtain ⟨c,mem⟩ := entries_complete h.located
  refine ⟨n,?_⟩
  cases z : locate u (rounds n t) with
  | none => exact False.elim (by simpa using List.find?_eq_none.mp z (u,c) mem)
  | some => rfl

def place {u t : Term} (h : Native t u) : Context :=
  let found := present h
  ((locate u (rounds (Nat.find found) t)).get (Nat.find_spec found)).2

theorem place_correct {u t : Term} (h : Native t u) :
    Reach t ((place h).fill u) := by
  let n := Nat.find (present h)
  let loc := locate u (rounds n t)
  have ok : loc.isSome = true := Nat.find_spec (present h)
  let w := loc.get ok
  have hw : locate u (rounds n t) = some w := (Option.some_get ok).symm
  unfold locate at hw
  have eq : w.1 = u := of_decide_eq_true (List.find?_some (p:=fun row : Term × Context => decide (row.1=u)) hw)
  have mem := List.mem_of_find?_eq_some hw
  have raw : (place h).fill u = rounds n t := by
    change w.2.fill u = _
    rw [←eq]
    exact entries_fill mem
  rw [raw]
  have base {a b : Term} {xs} (v : SerialTableau.Path a xs b) : Reach a b := by
    induction v with
    | nil => exact .refl
    | cons s _ ih => exact (Relation.ReflTransGen.single (SerialReadout.one_is_step s)).trans ih
  exact base (SerialReadout.prefix_path t n)

def join : Context → Context → Context
  | .hole, b => b
  | .left a r, b => .left (join a b) r
  | .right l a, b => .right l (join a b)

def depth : Context → Nat
  | .hole => 0
  | .left a _ | .right _ a => depth a + 1

theorem join_fill (a b : Context) (u : Term) : (join a b).fill u = a.fill (b.fill u) := by
  induction a with
  | hole => rfl
  | left c r ih => exact congrArg (fun z => z.app r) ih
  | right l c ih => exact congrArg (Term.app l) ih

theorem join_depth (a b : Context) : depth (join a b) = depth a + depth b := by
  induction a with
  | hole => simp [join,depth]
  | left _ _ ih | right _ _ ih => simp [join,depth,ih]; omega

theorem depth_cap (a : Context) (u : Term) : depth a < size (a.fill u) := by
  induction a with
  | hole => exact sizePos _
  | left a r ih => have pos := sizePos r; simp only [depth,Context.fill,size]; omega
  | right l a ih => have pos := sizePos l; simp only [depth,Context.fill,size]; omega

structure Result (Q Γ : Type) where
  heap : Heap Q Γ
  tape : Tape Q Γ
  represents : heap.Represents tape
  outer : Context

def raw (e : Encoding Q Γ) (r : Result Q Γ) := r.outer.fill (e.checkpoint r.heap)

def root (x : Tape Q Γ) : Result Q Γ := ⟨Heap.initial x,x,Heap.represents_initial x,.hole⟩

private theorem firstStage (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) (r : Result Q Γ) :
    let e := compiled tags δ blank; Native (e.checkpoint r.heap) (e.table.app (contextArg e r.heap)) := by
  obtain ⟨n,p,_,tr⟩ := fork_call (compiled tags δ blank) r.heap r.represents.2.1
  exact ⟨n,p,tr⟩

def nextContext (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) (r : Result Q Γ) (b : Bool)
    {h : Heap Q Γ} (live : Heap.machineStep (δ b) blank r.heap = some h) : Context :=
  let e := compiled tags δ blank
  let H := contextArg e r.heap
  let G := fun bit => (Compiled.encoding tags (δ bit) blank).table
  let pre := place (firstStage tags δ blank r)
  let endCtx := place (child tags δ blank b r.heap h r.represents.2.1 live)
  let side := if b then Context.right (Term.app (G false) H) endCtx else Context.left endCtx (Term.app (G true) H)
  join r.outer (join pre side)

theorem nextContext_correct (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) (r : Result Q Γ) (b : Bool)
    {h : Heap Q Γ} (live : Heap.machineStep (δ b) blank r.heap = some h) :
    let e := compiled tags δ blank
    Reach (raw e r) ((nextContext tags δ blank r b live).fill (e.checkpoint h)) ∧
    depth r.outer < depth (nextContext tags δ blank r b live) := by
  let e := compiled tags δ blank
  let H := contextArg e r.heap
  let G := fun bit => (Compiled.encoding tags (δ bit) blank).table
  let pre := firstStage tags δ blank r
  let ch := child tags δ blank b r.heap h r.represents.2.1 live
  have gate : Reach (e.table.app H) (Term.app ((G false).app H) ((G true).app H)) :=
    Relation.ReflTransGen.single (Step.root ..)
  have start := (place_correct pre).trans ((place pre).lift gate)
  have finish := place_correct ch
  constructor
  · unfold raw nextContext
    rw [join_fill,join_fill]
    apply r.outer.lift
    apply start.trans
    apply (place pre).lift
    cases b with
    | false => exact pair_reach finish .refl
    | true => exact pair_reach .refl finish
  · simp only [nextContext,join_depth]; split <;> simp [depth]

/-- The only source-dependent calculation during a step is finite table
lookup and computing its true heap successor. Executing the two searches
in nextContext terminates by the proven native reachability certificates. -/
def advance (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) (r : Result Q Γ) (b : Bool) :
    Option (Result Q Γ) :=
  match mv : Heap.machineStep (δ b) blank r.heap, tv : Heap.tapeStep (δ b) blank r.tape with
  | some h, some t =>
    let ok : h.Represents t := by
      have go := Heap.machine_step_correct (δ b) blank r.represents
      simpa [mv,tv,Heap.Related] using go
    some ⟨h,t,ok,nextContext tags δ blank r b mv⟩
  | _, _ => none

def follow (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) (r : Result Q Γ) : List Bool → Option (Result Q Γ)
  | [] => some r
  | b::bs => (advance tags δ blank r b).bind (fun s => follow tags δ blank s bs)

def witness (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) (x : Tape Q Γ) (w : List Bool) :=
    (follow tags δ blank (root x) w).map (raw (compiled tags δ blank))

theorem witness_nil (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) (x : Tape Q Γ) :
    witness tags δ blank x [] = some (seed tags δ blank x) := rfl


theorem advance_sound (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) (r : Result Q Γ)
    (b : Bool) {s : Result Q Γ} (ok : advance tags δ blank r b = some s) :
    Heap.tapeStep (δ b) blank r.tape = some s.tape ∧
      Reach (raw (compiled tags δ blank) r) (raw (compiled tags δ blank) s) ∧
      depth r.outer < depth s.outer := by
  unfold advance at ok
  split at ok
  next h t mv tv =>
    cases ok
    exact ⟨tv,nextContext_correct tags δ blank r b mv⟩
  next => contradiction

theorem advance_complete (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) (r : Result Q Γ)
    (b : Bool) {t : Tape Q Γ} (step : Heap.tapeStep (δ b) blank r.tape = some t) :
    ∃ s, advance tags δ blank r b = some s ∧ s.tape = t := by
  have valid := Heap.machine_step_correct (δ b) blank r.represents
  cases mv : Heap.machineStep (δ b) blank r.heap with
  | none => simp [mv,step,Heap.Related] at valid
  | some h =>
    unfold advance
    split
    next h' t' hm ht =>
      exact ⟨_,rfl,Option.some.inj (ht.symm.trans step)⟩
    next => grind

theorem follow_valid (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ)
    (w : List Bool) (r : Result Q Γ) (t : Tape Q Γ) :
    (∃ s, follow tags δ blank r w = some s ∧ s.tape = t) ↔ Run δ blank r.tape w t := by
  induction w generalizing r with
  | nil =>
    constructor
    · rintro ⟨s,hs,rfl⟩; cases hs; exact .nil _
    · intro ok; cases ok; exact ⟨r,rfl,rfl⟩
  | cons b w ih =>
    constructor
    · rintro ⟨s,hs,eq⟩
      obtain ⟨mid,mv,tail⟩ := Option.bind_eq_some_iff.mp hs
      exact .cons b (advance_sound tags δ blank r b mv).1 ((ih mid).mp ⟨s,tail,eq⟩)
    · intro ok; cases ok with
      | cons _ mv rest =>
        obtain ⟨mid,hm,eq⟩ := advance_complete tags δ blank r b mv
        rw [←eq] at rest
        obtain ⟨s,hs,endEq⟩ := (ih mid).mpr rest
        exact ⟨s,Option.bind_eq_some_iff.mpr ⟨mid,hm,hs⟩,endEq⟩

theorem follow_movement (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ)
    (w : List Bool) {r s : Result Q Γ} (ok : follow tags δ blank r w = some s) :
    Reach (raw (compiled tags δ blank) r) (raw (compiled tags δ blank) s) ∧
    w.length + depth r.outer ≤ depth s.outer := by
  induction w generalizing r with
  | nil => cases ok; exact ⟨.refl,by simp⟩
  | cons b w ih =>
    obtain ⟨mid,mv,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,step,more⟩ := advance_sound tags δ blank r b mv
    obtain ⟨tail,grow⟩ := ih rest
    exact ⟨step.trans tail,by simp; omega⟩

theorem follow_append (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) (r : Result Q Γ)
    (v w : List Bool) :
    follow tags δ blank r (v++w) = (follow tags δ blank r v).bind (fun s => follow tags δ blank s w) := by
  induction v generalizing r with
  | nil => rfl
  | cons b bs ih => simp [follow,ih,Option.bind_assoc]

theorem witness_valid (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) (x : Tape Q Γ) (w : List Bool) :
    (∃ t, witness tags δ blank x w = some t) ↔ ∃ y, Run δ blank x w y := by
  constructor
  · rintro ⟨t,out⟩
    obtain ⟨r,found,_⟩ := Option.map_eq_some_iff.mp out
    exact ⟨r.tape,(follow_valid tags δ blank w (root x) _).mp ⟨r,found,rfl⟩⟩
  · rintro ⟨y,ok⟩
    obtain ⟨r,rh,_⟩ := (follow_valid tags δ blank w (root x) y).mpr ok
    exact ⟨_,Option.map_eq_some_iff.mpr ⟨r,rh,rfl⟩⟩

theorem witness_reach (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) (x : Tape Q Γ)
    {w b t u} (old : witness tags δ blank x w = some t) (later : witness tags δ blank x (w++[b]) = some u) :
    Reach t u := by
  obtain ⟨r,hr,rfl⟩ := Option.map_eq_some_iff.mp old
  obtain ⟨s,hs,rfl⟩ := Option.map_eq_some_iff.mp later
  rw [follow_append,hr] at hs
  exact (follow_movement tags δ blank [b] hs).1

theorem witness_size (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) (x : Tape Q Γ)
    {w t} (seen : witness tags δ blank x w = some t) : w.length ≤ size t := by
  obtain ⟨s,hs,rfl⟩ := Option.map_eq_some_iff.mp seen
  have cap := (follow_movement tags δ blank w hs).2
  have actual := depth_cap s.outer ((compiled tags δ blank).checkpoint s.heap)
  change w.length ≤ size (s.outer.fill _)
  omega

theorem seed_reaches_witness (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) (x : Tape Q Γ)
    {w t} (seen : witness tags δ blank x w = some t) : Reach (seed tags δ blank x) t := by
  obtain ⟨s,hs,rfl⟩ := Option.map_eq_some_iff.mp seen
  exact (follow_movement tags δ blank w hs).1

theorem witness_reads (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) (x : Tape Q Γ)
    {w y} (run : Run δ blank x w y) :
    ∃ (t : Term) (h : Heap Q Γ) (c : Context), witness tags δ blank x w = some t ∧
      t = c.fill ((compiled tags δ blank).checkpoint h) ∧
      Decode.read tags ((compiled tags δ blank).checkpoint h) = some y := by
  obtain ⟨r,hr,eq⟩ := (follow_valid tags δ blank w (root x) y).mpr run
  refine ⟨_,r.heap,r.outer,Option.map_eq_some_iff.mpr ⟨r,hr,rfl⟩,rfl,?_⟩
  exact eq ▸ read_checkpoint tags δ blank r.represents

end MultiwayExhibit
#print axioms MultiwayExhibit.witness_valid
#print axioms MultiwayExhibit.witness_reads
#print axioms MultiwayExhibit.witness_reach
#print axioms MultiwayExhibit.witness_size
