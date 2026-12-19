import DirectDecode
import DirectNesting

/-! A native binary transition fanout for the two-stack direct S compiler.
A single seed contains two instruction directories. This is a forward
simulation by designated subtree occurrences, not a decoding of every
arbitrary S reduct. -/
namespace MultiwayFork
open DirectMemory DirectMemory.Encoding DirectMemory.Compiled
open TwoScans TwoScans.Term TwoScans.Frames DirectS
local infixl:65 " ⋄ " => Term.app
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
abbrev Choices (Q Γ : Type) := Bool → Q → Γ → Option (Instruction Q Γ)
abbrev Tags (Q Γ : Type) := Alphabet (Desc.Tag Q Γ)

def compiled (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) : Encoding Q Γ :=
  let d := fun b => (encoding tags (δ b) blank).table
  ⟨marker tags,fun _ => marker_normal _,pair (d false) (d true),by
    simp [d,(encoding tags (δ false) blank).table_normal,(encoding tags (δ true) blank).table_normal]⟩

def contextArg (e : Encoding Q Γ) (h : Heap Q Γ) :=
  environment (e.encode h.focus) (e.encode h.opposite)

omit [DecidableEq Q] [DecidableEq Γ] in
private theorem arg_normal (e : Encoding Q Γ) (h : Heap Q Γ) : nf (contextArg e h) = true := by
  exact nf_environment (nf_encode _ _) (nf_encode _ _)

omit [DecidableEq Q] [DecidableEq Γ] in
/-- The two alternatives first share a real raw S redex. Its ordinary S
contraction puts the two directories beside one another with the same actual
old environment as argument, without selecting a transition externally. -/
theorem fork_call (e : Encoding Q Γ) (h : Heap Q Γ) (has : h.opposite.hasLibrary = true) :
    ∃ n p, 0<n ∧ Track n p (e.checkpoint h) (e.table ⋄ contextArg e h) := by
  have pre :=  checkpoint_to_descriptor (nf_encode e h.focus) (nf_encode e h.opposite)
  have lib := library_access e h.opposite (arg_normal e h) has
  have table := pair_left e.table_normal (show nf (cell e.zeroRaw)=true by simp) (arg_normal e h)
  obtain ⟨m,q,path⟩ := lib
  exact ⟨8+m+1,_,by omega,(pre.comp path).comp table⟩

theorem child (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) (bit : Bool)
    (h h' : Heap Q Γ) (has : h.opposite.hasLibrary = true)
    (moved : Heap.machineStep (δ bit) blank h = some h') :
    let e := compiled tags δ blank
    Native ((encoding tags (δ bit) blank).table ⋄ contextArg e h) (e.checkpoint h') := by
  let e := compiled tags δ blank
  let arg := contextArg e h
  have harg := arg_normal e h
  obtain ⟨m,hm⟩ : ∃ m, h.opposite.mark = some m := by
    cases hm : h.opposite.mark with
    | none => simp [Heap.machineStep,hm] at moved
    | some m => exact ⟨m,rfl⟩
  cases hi : δ bit m.state (h.focus.top.getD blank) with
  | none => simp [Heap.machineStep,hm,hi] at moved
  | some i =>
    let turn := i.moveRight != m.rightward
    let st : Mark Q := ⟨i.nextState,i.moveRight⟩
    let fresh := Desc.grown turn st i.write h.focus h.opposite
    have eq : Heap.advance h turn st i.write = h' := by simpa [Heap.machineStep,hm,hi,turn,st] using moved
    subst h'
    let k := (h.focus.tag,h.opposite.tag)
    have tag_eq : resultTag (δ bit) blank k = fresh.tag := by
      rw [show fresh.tag = Desc.newTag turn st i.write h.focus.tag h.opposite.tag from Desc.tag_grown ..]
      simp [resultTag,k,Desc.tag,hm,hi,turn,st]
    have found := directory_hit (fun j => install (marker tags (resultTag (δ bit) blank j)))
      (by intro j; simp [install,Compiled.marker]) k (tags.prod tags).items ((tags.prod tags).cover k) harg
    rw [tag_eq] at found
    have built := install_reaches (show nf (marker tags fresh.tag)=true from marker_normal _) harg
    have cont := next_focus e h.focus h.opposite turn
      (x:=cell (descriptor (marker tags fresh.tag) arg)) (by simp [Compiled.marker,arg,harg]) has
    exact ((Native.of_track found).trans (.of_track built)).trans cont

/-- All enabled outgoing source transitions share the very same prefix p.
The distinct continuation addresses have first distinguishing bit b after p.
The target after each alternative need not be reached in the same round. -/
theorem split_step (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) (h : Heap Q Γ)
    (has : h.opposite.hasLibrary = true) :
    let e := compiled tags δ blank
    let H := contextArg e h
    let G := fun b => (encoding tags (δ b) blank).table
    ∃ n p, 0<n ∧ Track n p (e.checkpoint h) (e.table ⋄ H) ∧
      Step (e.table ⋄ H) ((G false ⋄ H) ⋄ (G true ⋄ H)) ∧
      ∀ b h', Heap.machineStep (δ b) blank h = some h' →
        ∃ m q, Track (n+1+m) (p ++ b::q) (e.checkpoint h) (e.checkpoint h') := by
  let e := compiled tags δ blank
  let G := fun b => (encoding tags (δ b) blank).table
  let H := contextArg e h
  obtain ⟨n,p,pos,pref⟩ := fork_call e h has
  refine ⟨n,p,pos,pref,Step.root ..,?_⟩
  intro b h' live
  have branch : Track 1 [b] (e.table ⋄ H) (G b ⋄ H) := by
    cases b with
    | false => exact pair_left (encoding tags (δ false) blank).table_normal (encoding tags (δ true) blank).table_normal (arg_normal _ _)
    | true => exact pair_right (encoding tags (δ false) blank).table_normal (encoding tags (δ true) blank).table_normal (arg_normal _ _)
  obtain ⟨m,q,cont⟩ := child tags δ blank b h h' has live
  exact ⟨m,q,by simpa using (pref.comp branch).comp cont⟩

/-- A nondeterministic tape run with a specified finite list of source
choices. Invalid or undefined choices are excluded. -/
inductive Run (δ : Choices Q Γ) (blank : Γ) : Tape Q Γ → List Bool → Tape Q Γ → Prop
  | nil (t) : Run δ blank t [] t
  | cons (b : Bool) {t u z bs} : Heap.tapeStep (δ b) blank t = some u →
      Run δ blank u bs z → Run δ blank t (b::bs) z

theorem lift_run (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ)
    {a z : Tape Q Γ} {bs} (run : Run δ blank a bs z) {h : Heap Q Γ} (rep : h.Represents a) :
    let e := compiled tags δ blank
    ∃ h' n p, h'.Represents z ∧ bs.length ≤ n ∧ bs.length ≤ p.length ∧
      Track n p (e.checkpoint h) (e.checkpoint h') := by
  let e := compiled tags δ blank
  induction run generalizing h with
  | nil t => exact ⟨h,0,[],rep,by simp,by simp,Track.refl _⟩
  | @cons b t u z bs move rest ih =>
    have rel := Heap.machine_step_correct (δ b) blank rep
    rw [move] at rel
    cases live : Heap.machineStep (δ b) blank h with
    | none => simp [live,Heap.Related] at rel
    | some mid =>
      have valid : mid.Represents u := by simpa [live,Heap.Related] using rel
      obtain ⟨n,p,pos,_,_,alternatives⟩ := split_step tags δ blank h rep.2.1
      obtain ⟨m,q,one⟩ := alternatives b mid live
      obtain ⟨final,t,r,good,ht,hr,tail⟩ := ih valid
      exact ⟨final,n+1+m+t,(p++b::q)++r,good,by simp; omega,
        by simp only [List.length_cons,List.length_append]; omega,one.comp tail⟩

open DirectMemory.Decode

theorem stack_tables (symbols : Tags Q Γ) (e : Encoding Q Γ)
    (uses : e.marker = Compiled.marker symbols) (u : Desc Q Γ) :
    stack symbols (e.encode u) = some u.contents := by
  have header (v : Desc Q Γ) : inspect symbols (e.encode v) = some v.tag := by
    cases v <;> simp only [Encoding.encode, Encoding.zeroRaw] <;> simp [uses,inspect_descriptor]
  induction u with
  | zero => rw [stack,header]; rfl
  | baseEmpty m => rw [stack,header]; rfl
  | base m c t ih =>
    have path : atPath (e.encode (Desc.base m c t)) basePath = some (e.encode t) := at_nil _
    rw [stack,header]
    simp only [Desc.tag, Desc.kind, Desc.top, Desc.contents]
    split <;> rename_i hp <;> rw [path] at hp
    · contradiction
    · cases hp; simp [ih]
  | grown b m c u v hu hv =>
    cases b with
    | false =>
      have path : atPath (e.encode (Desc.grown false m c u v)) straightPath = some (e.encode v) := at_nil _
      rw [stack,header]
      simp only [Desc.tag, Desc.kind, Desc.top, Desc.contents]
      split <;> rename_i hp <;> rw [path] at hp
      · contradiction
      · cases hp; simp [hv]
    | true =>
      have path : atPath (e.encode (Desc.grown true m c u v)) turnPath = some (e.encode u) := at_nil _
      rw [stack,header]
      simp only [Desc.tag, Desc.kind, Desc.top, Desc.contents]
      split <;> rename_i hp <;> rw [path] at hp
      · contradiction
      · cases hp; simp [hu]

/-- The structural tape decoder is independent of both machine tables.
It applies to a supplied checkpoint occurrence, without canonically
identifying such an occurrence in an arbitrary unrehearsed reduct. -/
theorem read_checkpoint (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ)
    {h : Heap Q Γ} {t : Tape Q Γ} (rep : h.Represents t) :
    Decode.read tags ((compiled tags δ blank).checkpoint h) = some t := by
  let e := compiled tags δ blank
  obtain ⟨control,_,hf,ho⟩ := rep
  have field (u : Desc Q Γ) : inspect tags (e.encode u) = some u.tag := by
    cases u <;> simp only [Encoding.encode, Encoding.zeroRaw] <;> apply inspect_descriptor
  have f : atPath (e.checkpoint h) [false,true,true] = some (e.encode h.focus) := at_nil _
  have o : atPath (e.checkpoint h) [true,true,true] = some (e.encode h.opposite) := at_nil _
  change Decode.read tags (e.checkpoint h) = some t
  unfold Decode.read
  rw [f,o]
  simp [field,Desc.tag,control,stack_tables tags e rfl,hf,ho]

def seed (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) (t : Tape Q Γ) :=
  (compiled tags δ blank).checkpoint (Heap.initial t)

theorem seed_linear (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) :
    ∃ a b, ∀ t, size (seed tags δ blank t) ≤ a + b*(t.focus.length+t.opposite.length) := by
  let e := compiled tags δ blank
  let b := 7 + tags.items.length + size e.library
  refine ⟨8+2*b+2*size e.zeroRaw,b,?_⟩
  intro t
  have cap (k) : size (e.marker k) ≤ tags.items.length := marker_bound tags k
  have f := initial_list_size e tags.items.length cap t.control t.focus
  have o := initial_list_size e tags.items.length cap t.control t.opposite
  change size (cell (e.encode (Desc.initial t.control t.focus)) ⋄
      cell (e.encode (Desc.initial t.control t.opposite))) ≤ _
  simp only [size,cell,B,A,Nat.mul_add]
  change size _ ≤ b*(t.focus.length+1)+size e.zeroRaw at f
  change size _ ≤ b*(t.opposite.length+1)+size e.zeroRaw at o
  rw [Nat.mul_succ] at f o
  omega

/-- Every legal finite nondeterministic history reaches its true endpoint
inside the same parallel orbit of the same finite seed. The chosen physical
address is existential. No converse for arbitrary addresses is asserted. -/
theorem run_readable (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ)
    {x y : Tape Q Γ} {choices : List Bool} (run : Run δ blank x choices y) :
    ∃ n p, choices.length ≤ n ∧ choices.length ≤ p.length ∧
      ((atPath (rounds n (seed tags δ blank x)) p).bind (Decode.read tags)) = some y := by
  obtain ⟨h,n,p,good,roundsBound,pathBound,tr⟩ :=
    lift_run tags δ blank run (Heap.represents_initial x)
  refine ⟨n,p,roundsBound,pathBound,?_⟩
  unfold seed
  rw [tr.located]
  exact read_checkpoint tags δ blank good

end MultiwayFork
#print axioms MultiwayFork.split_step
#print axioms MultiwayFork.lift_run
#print axioms MultiwayFork.run_readable
#print axioms MultiwayFork.seed_linear
