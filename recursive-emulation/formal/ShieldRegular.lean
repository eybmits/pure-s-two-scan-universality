import ExactMultiway
import DirectControl

/-! A passive bottom-up detector on arbitrary pure S trees for the guarded
compiler. Only the finite tag alphabet and a predicate on the source control
are parameters. The detector stores neither histories nor tape records. -/
namespace Shield
open TwoScans TwoScans.Term TwoScans.Automata
open DirectMemory MultiwayFork DirectReader
open DirectMemory.Compiled (Key marker)
open MultiwayObstruction (Reach)
open MultiwayProduct (History)

variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

namespace Signal

/-- Only the control marker of a stored record is inspected. -/
def flag (tags : Tags Q Γ) (pred : Q → Bool) (e : Term) : Bool :=
  ((peek tags (right (right (right e)))).bind (·.control)).any (fun m => pred m.state)

theorem flag_decode (tags : Tags Q Γ) (pred : Q → Bool) {e : Term} {y : Tape Q Γ}
    (d : decode tags e = some y) : flag tags pred e = pred y.control.state := by
  unfold decode at d
  dsimp only at d
  unfold flag
  cases h : peek tags (right (right (right e))) with
  | none => rw [h] at d; contradiction
  | some k =>
    rw [h] at d
    cases m : k.control <;>
      cases s1 : stack tags (right (left e)) <;>
      cases s2 : stack tags (right (right (right e))) <;>
      simp [m,s1,s2] at d ⊢
    cases d
    rfl

theorem flag_bind (tags : Tags Q Γ) (pred : Q → Bool) {o : Option Term} {y : Tape Q Γ}
    (d : o.bind (decode tags) = some y) : o.any (flag tags pred) = pred y.control.state := by
  cases o with
  | none => contradiction
  | some e => exact flag_decode tags pred d

/-- The semantics of the first bit. -/
def anyWord (f : Term → Bool) (s : Snapshot) : Prop :=
  ∃ w ∈ s.words, (s.record w).any f = true

/-- The second bit ignores the empty word, which a surrounding checkpoint can replace. -/
def longer (f : Term → Bool) (s : Snapshot) : Prop :=
  ∃ w ∈ s.words, w ≠ [] ∧ (s.record w).any f = true
end Signal

def accepts (tags : Tags Q Γ) (pred : Q → Bool) (t : Term) : Prop :=
  Signal.anyWord (Signal.flag tags pred) (read tags cp t)

theorem accepts_iff {tags : Tags Q Γ} {δ : Choices Q Γ} {blank : Γ} {x : Tape Q Γ} {t : Term}
    (pred : Q → Bool) (rt : Reach (input tags δ blank x) t) :
    accepts tags pred t ↔ ∃ w y, query tags t w = some y ∧ pred y.control.state = true := by
  have eq {w y} (q : query tags t w = some y) :
      ((read tags cp t).record w).any (Signal.flag tags pred) = pred y.control.state := by
    have mem := ((query_iff rt w y).mp q).1
    rw [query,ite_eq_left mem] at q
    exact Signal.flag_bind tags pred q
  constructor
  · rintro ⟨w,mem,hit⟩
    obtain ⟨y,_,q⟩ := tape_readout rt w mem
    exact ⟨w,y,q,(eq q).symm.trans hit⟩
  · rintro ⟨w,y,q,hit⟩
    exact ⟨w,((query_iff rt w y).mp q).1,(eq q).trans hit⟩

namespace Signal
abbrev Bits := Bool × Bool
def noneSeen : Bits := (false,false)
def putBit (bit : Bool) (rest : Bits) : Bits := (bit || rest.2,rest.2)
def splitBits (l r : Bits) : Bits := (l.1 || r.1,l.1 || r.1)

def Correct (f : Term → Bool) (v : Bits) (s : Snapshot) : Prop :=
  (v.1 = true ↔ anyWord f s) ∧ (v.2 = true ↔ longer f s)

theorem silent (f) : Correct f noneSeen ∅ := by
  change Correct f noneSeen ⟨∅,fun _ => none⟩
  simp [Correct,noneSeen,anyWord,longer]

theorem record {f b s} (e) (p : Correct f b s) : Correct f (putBit (f e) b) (stamp e s) := by
  constructor
  · simp only [putBit,Bool.or_eq_true,p.2,anyWord,stamp,Finset.mem_insert]
    constructor
    · rintro (hit | ⟨w,mem,ne,hit⟩)
      · exact ⟨[],.inl rfl,hit⟩
      · refine ⟨w,.inr mem,?_⟩
        cases w with | nil => contradiction | cons => exact hit
    · rintro ⟨w,h,hit⟩
      cases w with
      | nil => exact .inl hit
      | cons a w => exact .inr ⟨a::w,h.resolve_left (by simp),by simp,hit⟩
  · simp only [putBit,p.2,longer,stamp,Finset.mem_insert]
    constructor <;> rintro ⟨w,mem,ne,hit⟩
    · refine ⟨w,.inr mem,ne,?_⟩
      cases w with | nil => contradiction | cons => exact hit
    · refine ⟨w,mem.resolve_left ne,ne,?_⟩
      cases w with | nil => contradiction | cons => exact hit

theorem split {f a b l r} (p : Correct f a l) (q : Correct f b r) :
    Correct f (splitBits a b) (merge l r) := by
  have sub : (a.1 || b.1) = true → longer f (merge l r) := by
    rw [Bool.or_eq_true,p.1,q.1]
    rintro (⟨w,m,h⟩ | ⟨w,m,h⟩)
    · exact ⟨false::w,Finset.mem_union.mpr (.inl (Finset.mem_image_of_mem _ m)),by simp,h⟩
    · exact ⟨true::w,Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem _ m)),by simp,h⟩
  have rev : anyWord f (merge l r) → (a.1 || b.1) = true := by
    rw [Bool.or_eq_true,p.1,q.1]
    rintro ⟨w,mem,h⟩
    rcases Finset.mem_union.mp mem with left | right
    · obtain ⟨v,m,rfl⟩ := Finset.mem_image.mp left
      exact .inl ⟨v,m,h⟩
    · obtain ⟨v,m,rfl⟩ := Finset.mem_image.mp right
      exact .inr ⟨v,m,h⟩
  have imp : longer f (merge l r) → anyWord f (merge l r) :=
    fun ⟨w,m,_,h⟩ => ⟨w,m,h⟩
  exact ⟨⟨imp ∘ sub,rev⟩,⟨sub,rev ∘ imp⟩⟩

/- In the projections below, missing children are the leaf S, exactly as
in Shield.left and Shield.right. -/
def down {V} (side : Bool) (a : Attribute V) : Attribute V :=
  letI := a.states
  ⟨a.State × a.State,inferInstance,a.alg.extend a.alg.leaf
    (fun l r => if side then r.1 else l.1),fun x => a.out x.2⟩

@[simp] theorem down_left {V} (a : Attribute V) (t : Term) :
    (down false a).get t = a.get (left t) := by
  cases t with
  | s => rfl
  | app l r =>
    change a.out ((a.alg.extend _ _).run l).1 = _
    rw [Fold.extend_base]; rfl

@[simp] theorem down_right {V} (a : Attribute V) (t : Term) :
    (down true a).get t = a.get (right t) := by
  cases t with
  | s => rfl
  | app l r =>
    change a.out ((a.alg.extend _ _).run r).1 = _
    rw [Fold.extend_base]; rfl

def darkTest : Attribute Bool :=
  ⟨StarlingAlgebra.State,⟨StarlingAlgebra.states,StarlingAlgebra.member⟩,
   ⟨0,StarlingAlgebra.mul⟩,fun x => decide (x = 34)⟩

theorem dark_get (t : Term) : darkTest.get t = decide (Dark t) := by
  have eq : darkTest.alg.run t = color t := by
    induction t with
    | s => rfl
    | app a b ia ib => rw [Fold.run,ia,ib]; rfl
  rw [Attribute.get,eq]
  rfl

def markerTest (tags : Tags Q Γ) : List (Desc.Tag Q Γ) → Attribute (Option (Desc.Tag Q Γ))
  | [] => ⟨Unit,inferInstance,⟨(), fun _ _ => ()⟩, fun _ => none⟩
  | k::ks => (Test.exact (marker tags k)).compile.both
       (fun yes rest => if yes then some k else rest) (markerTest tags ks)

theorem marker_get (tags : Tags Q Γ) (ls : List (Desc.Tag Q Γ)) (t : Term) :
    (markerTest tags ls).get t = ls.find? (fun k => decide (marker tags k = t)) := by
  induction ls with
  | nil => rfl
  | cons k ks ih =>
    rw [markerTest,get_both,compile_spec,exact_spec,ih,List.find?_cons]
    by_cases h : t = marker tags k
    · simp [h]
    · simp [h, Ne.symm h]

def conditional {V} (a b : Attribute V) : Attribute V :=
  (down false darkTest).both (fun hit pair => if hit then pair.1 else pair.2)
    (a.both Prod.mk b)

theorem conditional_get {V} (a b : Attribute V) (t : Term) :
    (conditional a b).get t = if Dark (left t) then a.get t else b.get t := by
  simp [conditional,dark_get]

def legacy {V} (a : Attribute V) : Attribute V := conditional (down true (down true a)) (down true a)
theorem legacy_get {V} (a : Attribute V) (t : Term) : (legacy a).get t = a.get (old t) := by
  rw [legacy,conditional_get]
  unfold old
  split <;> simp

def labelTest (tags : Tags Q Γ) : Attribute (Option (Desc.Tag Q Γ)) :=
  let arm := down true (markerTest tags tags.items)
  conditional (down true (down false arm)) (down false (down true arm))

theorem label_get (tags : Tags Q Γ) (t : Term) :
    (labelTest tags).get t = tagOf tags t := by
  simp only [labelTest,conditional_get,down_left,down_right,marker_get,tagOf,Decode.lookup]
  split <;> rfl

def peekTest (tags : Tags Q Γ) : Attribute (Option (Desc.Tag Q Γ)) :=
  down false (down true (down true (down true (markerTest tags tags.items))))
theorem peek_get (tags : Tags Q Γ) (t : Term) :
    (peekTest tags).get t = peek tags t := by
  simp only [peekTest,down_left,down_right,marker_get,peek,Decode.lookup]

def oppositeTest (tags : Tags Q Γ) : Attribute (Option (Desc.Tag Q Γ)) :=
  down true (down true (down true (peekTest tags)))
theorem opposite_get (tags : Tags Q Γ) (t : Term) :
    (oppositeTest tags).get t = peek tags (right (right (right t))) := by
  simp only [oppositeTest,down_right,peek_get]

def keyTest (tags : Tags Q Γ) : Attribute (Option (Key Q Γ)) :=
  legacy ((down false (down true (peekTest tags))).both
    (fun a b => do return (← a, ← b)) (oppositeTest tags))
theorem key_get (tags : Tags Q Γ) (t : Term) :
    (keyTest tags).get t = keyOf tags t := by
  simp only [keyTest,legacy_get,get_both,down_left,down_right,peek_get,opposite_get,keyOf]

def writtenTest (tags : Tags Q Γ) (pred : Q → Bool) : Attribute Bool :=
  (legacy (oppositeTest tags)).map (fun v =>
    (v.bind (·.control)).any (fun m => pred m.state))
theorem written_get (tags : Tags Q Γ) (pred : Q → Bool) (t : Term) :
    (writtenTest tags pred).get t = flag tags pred (old t) := by
  simp only [writtenTest,get_map,legacy_get,opposite_get,flag]

structure Tests (Q Γ : Type) where
  active : Bool
  label : Option (Desc.Tag Q Γ)
  key : Option (Key Q Γ)
  bit : Bool

def tests (tags : Tags Q Γ) (pred : Q → Bool) : Attribute (Tests Q Γ) :=
  darkTest.both (fun a b => ⟨a,b.1,b.2.1,b.2.2⟩)
    ((labelTest tags).both Prod.mk ((keyTest tags).both Prod.mk (writtenTest tags pred)))
theorem tests_get (tags : Tags Q Γ) (pred : Q → Bool) (t : Term) :
    (tests tags pred).get t =
    ⟨decide (Dark t),tagOf tags t,keyOf tags t,flag tags pred (old t)⟩ := by
  simp only [tests,get_both,dark_get,label_get,key_get,written_get]

/-- The scan starts with no pending moves. All reset instructions have
the common bound from ShieldBounds and other moves only shorten a path. -/
abbrev Bounded (tags : Tags Q Γ) := {m : Mode Q Γ // m.1.length ≤ width tags}
abbrev Vector (tags : Tags Q Γ) := Bounded tags → Bits

private def paths : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => [] :: ((paths n).map (false :: ·) ++ (paths n).map (true :: ·))

private theorem paths_cover {p n} (h : p.length ≤ n) : p ∈ paths n := by
  induction n generalizing p with
  | zero => cases p <;> simp_all [paths]
  | succ n ih =>
    cases p with
    | nil => simp [paths]
    | cons b p =>
      have hp : p ∈ paths n := ih (by simpa using h)
      cases b <;> simp [paths,hp]

private def actions (keys : List (Key Q Γ)) : List (Op Q Γ) :=
  [.check,.lib none,.pop,.built false,.built true,.stop] ++
    keys.map (fun k => .lib (some k)) ++ keys.map .fork

omit [DecidableEq Q] [DecidableEq Γ] in
private theorem actions_cover {keys : List (Key Q Γ)} (h : ∀ k, k ∈ keys) (a : Op Q Γ) :
    a ∈ actions keys := by
  cases a with
  | check | pop | stop => simp [actions]
  | built b => cases b <;> simp [actions]
  | lib target => cases target <;> simp [actions,h]
  | fork k => simp [actions,h]

@[instance_reducible] def finiteModes (tags : Tags Q Γ) : FinStates (Bounded tags) := by
  let keys := tags.prod tags
  let states : List (Mode Q Γ) :=
    (paths (width tags)).flatMap (fun p => (actions keys.items).map (fun a => (p,a)))
  let f (q : Mode Q Γ) : Option (Bounded tags) :=
    if h : q.1.length ≤ width tags then some ⟨q,h⟩ else none
  refine ⟨states.filterMap f,?_⟩
  rintro ⟨⟨p,op⟩,hp⟩
  apply List.mem_filterMap.mpr
  refine ⟨(p,op),List.mem_flatMap.mpr ⟨p,paths_cover hp,?_⟩,?_⟩
  · exact List.mem_map.mpr ⟨op,actions_cover keys.cover op,rfl⟩
  · simp [f, show p.length ≤ width tags from hp]

def expand {tags : Tags Q Γ} (v : Vector tags) (m : Mode Q Γ) : Bits :=
  if h : m.1.length ≤ width tags then v ⟨m,h⟩ else noneSeen

def step (tags : Tags Q Γ) (h : Tests Q Γ) (l r : Mode Q Γ → Bits) (m : Mode Q Γ) : Bits :=
  if h.active then
    match m with
    | (false::p,op) => l (p,op)
    | (true::p,op) => r (p,op)
    | ([],.check) => putBit h.bit ((h.key.map fun k => r (goKey k)).getD noneSeen)
    | ([],.fork a) => splitBits (l (branch tags a)) (r (branch tags a))
    | ([],.stop) => noneSeen
    | ([],op) => (h.label.map fun k => r (afterTag op k)).getD noneSeen
  else noneSeen

def Matches (tags : Tags Q Γ) (f : Term → Bool) (t : Term) (v : Vector tags) :=
  ∀ m : Bounded tags, Correct f (v m) (scan tags t m.val)

theorem project {tags : Tags Q Γ} {f : Term → Bool} {t : Term} {v : Vector tags}
    (h : Matches tags f t v) (m : Mode Q Γ) (fit : m.1.length ≤ width tags) :
    Correct f (expand v m) (scan tags t m) := by
  rw [expand,dite_eq_left fit]
  exact h ⟨m,fit⟩

theorem step_correct {tags : Tags Q Γ} {pred : Q → Bool} {a b : Term} {l r : Vector tags}
    (il : Matches tags (flag tags pred) a l) (ir : Matches tags (flag tags pred) b r) :
    Matches tags (flag tags pred) (app a b)
      (fun m => step tags ((tests tags pred).get a) (expand l) (expand r) m.val) := by
  rintro ⟨⟨p,op⟩,hp⟩
  have fit : p.length ≤ width tags := hp
  dsimp only
  rw [tests_get,step.eq_def,scan.eq_def]
  by_cases d : Dark a
  · simp only [d,decide_true,↓reduceIte]
    cases p with
    | cons bit p =>
      have drop : p.length ≤ width tags := Nat.le_trans (Nat.le_succ _) fit
      cases bit
      · exact project il (p,op) drop
      · exact project ir (p,op) drop
    | nil =>
      cases op with
      | check =>
        apply record
        cases keyOf tags a with
        | none => exact silent _
        | some k => exact project ir (goKey k) (by simp [goKey,width])
      | fork k =>
        exact split (project il _ (branch_bound tags k)) (project ir _ (branch_bound tags k))
      | stop => exact silent _
      | pop | built _ | lib _ =>
        cases tagOf tags a with
        | none => exact silent _
        | some k => exact project ir _ (mode_bound tags _ k)
  · simp only [d,decide_false,Bool.false_eq_true,↓reduceIte]
    exact silent _

/-- A bottom-up fold. The auxiliary attributes and the complete two-bit
table for all bounded modes are computed simultaneously. -/
def detector (tags : Tags Q Γ) (pred : Q → Bool) :
    Fold ((tests tags pred).State × Vector tags) :=
  let a := tests tags pred
  a.alg.extend (fun _ => noneSeen)
    (fun l r m => step tags (a.out l.1) (expand l.2) (expand r.2) m.val)

theorem detector_correct (tags : Tags Q Γ) (pred : Q → Bool) (t : Term) :
    Matches tags (flag tags pred) t ((detector tags pred).run t).2 := by
  induction t with
  | s => intro m; exact silent _
  | app a b ia ib =>
    have eq (z : Term) : ((detector tags pred).run z).1 = (tests tags pred).alg.run z :=
      Fold.extend_base ..
    change Matches tags (flag tags pred) (app a b) (fun m =>
      step tags ((tests tags pred).out ((detector tags pred).run a).1)
        (expand ((detector tags pred).run a).2) (expand ((detector tags pred).run b).2) m.val)
    rw [eq]
    exact step_correct ia ib
end Signal

theorem accepts_regular (tags : Tags Q Γ) (pred : Q → Bool) :
    Regular (accepts tags pred) := by
  classical
  let _ := (Signal.tests tags pred).states
  let _ := Signal.finiteModes tags
  let init : Signal.Bounded tags := ⟨cp,Nat.zero_le _⟩
  exact ⟨_,inferInstance,Signal.detector tags pred,(fun s => (s.2 init).1),
    fun t => (Signal.detector_correct tags pred t init).1⟩

end Shield
