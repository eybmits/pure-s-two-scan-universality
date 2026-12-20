import DepthRawSpectrum

/-!
A partial, single-valued reader for the unrestricted contraction graph.
The reader returns the longest visible history while the image is a chain.
A fork makes the reader permanently undefined. No machine, input, choice
stream, scheduler, or previous observation is supplied to the reader.
-/
namespace Live.Branch.Raw.Uniform.Boundary
open TwoScans TwoScans.Term DirectMemory Shield
open MultiwayObstruction (Reach)
open DepthS.Branch (Machine₂ chain_iff chain_le chain_start Single stem stem_length)
open DepthS.Branch renaming chain → segmentTree
open DepthS.Branch.Machine₂ (point)
open DepthS.Branch.Cut (Includes full full_iff)
variable {q k : Nat} {s₀ t u v : Term} {w z : History} {c : Front}

/-- Follow the unique nonempty child, rejecting a branch point. -/
def longest : Front → Option History
  | .empty => none
  | .node l r =>
    if l = .empty then
      if r = .empty then some [] else (longest r).map (true :: ·)
    else if r = .empty then (longest l).map (false :: ·)
    else none

theorem on_chain (w : History) : longest (segmentTree w) = some w := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [segmentTree,longest,chain_start,ih]

theorem longest_iff : longest c = some w ↔ c = segmentTree w := by
  refine ⟨?_,fun h => h.symm ▸ on_chain w⟩
  induction c generalizing w with
  | empty => intro h; contradiction
  | node l r il ir =>
    rw [longest]
    split
    · rename_i e; subst l
      split
      · rename_i f; subst r
        intro h; rw [← Option.some.inj h]; rfl
      · intro h
        obtain ⟨a,k,rfl⟩ := Option.map_eq_some_iff.mp h
        rw [segmentTree,ir k]
    · split
      · rename_i f; subst r
        intro h
        obtain ⟨a,k,rfl⟩ := Option.map_eq_some_iff.mp h
        rw [segmentTree,il k]
      · intro h; contradiction

def word (t : Term) := longest (shape (decode t))
def config (t : Term) := (word t).bind (readAt t)

theorem shape_present (t : Term) (w : History) :
    (shape (decode t)).contains w=true ↔ present t w := by
  rw [shape_ok]; rfl

theorem word_iff : word t = some w ↔ only t w := by
  rw [word,longest_iff]
  constructor
  · intro h v
    rw [← shape_present,h,chain_iff]
  · intro h
    apply DepthS.Branch.Cut.ext
    intro v
    rw [Bool.eq_iff_iff,shape_present,chain_iff,h v]

theorem seen (h : word t=some w) : present t w :=
  (word_iff.mp h w).mpr (List.prefix_refl _)

/-- Two different visible addresses at the same depth witness a fork. -/
def forked (t : Term) :=
  ∃ w z, present t w ∧ present t z ∧ w.length=z.length ∧ w≠z

theorem conflict {a b d : History} (p : a <+: d) (r : b <+: d)
    (e : a.length = b.length) : a=b := by
  rw [List.prefix_iff_eq_take.mp p,List.prefix_iff_eq_take.mp r,e]

theorem off_iff (root : present t []) : word t=none ↔ forked t := by
  constructor
  · intro h
    by_contra no
    have single_ : Single (shape (decode t)) := by
      intro a b f g l
      exact Classical.byContradiction fun ne =>
        no ⟨a,b,(shape_present ..).mp f,(shape_present ..).mp g,l,ne⟩
    have ne : shape (decode t) ≠ .empty := by
      intro he
      have g := (shape_present ..).mpr root
      rw [he] at g; contradiction
    obtain ⟨a,ha⟩ := single_.thin.maximal ne
    have impossible := h.symm.trans (longest_iff.mpr ha)
    contradiction
  · rintro ⟨a,b,f,g,l,ne⟩
    apply Option.eq_none_iff_forall_ne_some.mpr
    intro y h
    have j := word_iff.mp h
    exact ne (conflict ((j _).mp f) ((j _).mp g) l)

/-- Prefix soundness makes no demand on undecoded intermediate terms. -/
def Sound (s₀ : Term) (R : Term → Option History) :=
  ∀ ⦃t u w z⦄, Reach s₀ t → Reach t u → R t=some w → R u=some z → w <+: z

def Silent (R : Term → Option History) (t : Term) :=
  ∀ u, Reach t u → R u=none

/-- This conclusion applies even to readers inspecting the entire raw term. -/
theorem joint_silence {R : Term → Option History} (sound : Sound s₀ R)
    (a : Reach s₀ t) (b : Reach s₀ u) (f : R t=some w) (g : R u=some z)
    (incompatible : ¬ (w <+: z ∨ z <+: w)) :
    (∃ v, Reach t v ∧ Reach u v) ∧ ∀ v, Reach t v → Reach u v → Silent R v := by
  refine ⟨MultiwayObstruction.confluent a b,fun v i j y k => ?_⟩
  apply Option.eq_none_iff_forall_ne_some.mpr
  intro l e
  exact incompatible (List.prefix_or_prefix_of_prefix
    (sound a (i.trans k) f e) (sound b (j.trans k) g e))

variable (m : Machine₂ (Letters q) (Letters k)) (zero : m.blank=default)
variable (x : Tape (Letters q) (Letters k))

theorem root (r : Reach (input m x) t) : present t [] :=
  (at_initial m x _ r []).mpr rfl

theorem first : word (input m x)=some [] := by
  apply word_iff.mpr
  intro a
  rw [List.prefix_nil,input,location,initial_only]

theorem sound : Sound (input m x) word := by
  intro t u w z r p f g
  exact (word_iff.mp g w).mp (persistent m x r p _ (seen f))

theorem silent_iff (r : Reach (input m x) t) : Silent word t ↔ forked t := by
  constructor
  · intro k; exact (off_iff (root m x r)).mp (k _ .refl)
  · rintro ⟨a,b,f,g,l,ne⟩ u p
    exact (off_iff (root m x (r.trans p))).mpr
      ⟨a,b,persistent m x r p _ f,persistent m x r p _ g,l,ne⟩

theorem absorbing (r : Reach (input m x) t) (off : word t=none) : Silent word t :=
  (silent_iff m x r).mpr ((off_iff (root m x r)).mp off)

include zero in
theorem label (r : Reach (input m x) t) (h : word t=some w) :
    config t=some (state m x w) := by
  rw [config,h]
  exact sound_all m zero x r (seen h)

include zero in
theorem label_iff (r : Reach (input m x) t) (y : Label) :
    config t=some y ↔ ∃ w, word t=some w ∧ y=state m x w := by
  constructor
  · intro h
    obtain ⟨w,e,_⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨w,e,Option.some.inj (h.symm.trans (label m zero x r e))⟩
  · rintro ⟨w,e,rfl⟩; exact label m zero x r e

theorem concatenate_walk (y : Cfg q k) (w z : History) :
    m.walk y (w++z)=m.walk (m.walk y w) z := by
  induction w generalizing y with
  | nil => rfl
  | cons d w ih => exact ih _

include zero in
theorem config_sound {a b : Label} (r : Reach (input m x) t) (p : Reach t u)
    (f : config t=some a) (g : config u=some b) :
    ∃ (y : Cfg q k) (l : History), a=Label.of q k y ∧ b=Label.of q k (m.walk y l) := by
  obtain ⟨w,e,rfl⟩ := (label_iff m zero x r a).mp f
  obtain ⟨z,h,rfl⟩ := (label_iff m zero x (r.trans p) b).mp g
  obtain ⟨l,rfl⟩ := sound m x r p e h
  exact ⟨m.walk (point x) w,l,rfl,by rw [state,concatenate_walk]⟩

include zero in
theorem config_off (r : Reach (input m x) t) : config t=none ↔ forked t := by
  rw [← off_iff (root m x r)]
  cases h : word t with
  | none => simp [config,h]
  | some w => rw [label m zero x r h]; simp

/-- A raw representative for each nonempty finite prefix tree. The observer
does not use this construction. It only witnesses reachability. -/
noncomputable def rep (c : Front) :=
  wrap q k (Raw.target (keys q k) m.delta m.blank x c)

theorem rep_reach (c : Front) : Reach (input m x) (rep m x c) :=
  wrap_reach (at_target ..)

theorem rep_shape (h : c.contains []=true) : shape (decode (rep m x c))=c := by
  apply DepthS.Branch.Cut.ext
  intro w
  rw [Bool.eq_iff_iff,shape_present,rep,location,observes _ _ _ _ h]

theorem rep_le {d : Front} (h : c.contains []=true) (i : Includes c d) :
    Reach (rep m x c) (rep m x d) := by
  apply wrap_reach
  exact Relation.ReflTransGen.mono (r:=atomic (keys q k)) (p:=Step) (fun _ _ g => g.1) _ _
    (interpolate (keys q k) m.delta m.blank x h i)

theorem rep_chain (w : History) : word (rep m x (segmentTree w))=some w := by
  rw [word,rep_shape m x ((chain_iff _ _).mpr List.nil_prefix),on_chain]

include zero in
theorem rep_same (r : Reach (input m x) t) :
    decode (rep m x (shape (decode t)))=decode t := by
  apply determined m x (well_formed m zero x (rep_reach m x _)) (well_formed m zero x r)
  intro w
  rw [← shape_ok,rep_shape m x ((shape_present ..).mpr (root m x r)),shape_ok]

/-- Every visible word has its chain representative as an actual predecessor
of the canonical representative of the entire image. -/
theorem rep_before (a : present t w) :
    Reach (rep m x (segmentTree w)) (rep m x (shape (decode t))) := by
  apply rep_le m x ((chain_iff _ _).mpr List.nil_prefix)
  intro v g
  obtain ⟨suffix,rfl⟩ := (chain_iff _ _).mp g
  exact DepthS.Branch.Cut.prefix _ _ _ ((shape_present ..).mpr a)

/-- Agreement at the canonical chains alone forces permanent silence
on the entire future cone of every canonical fork. -/
theorem forced {R : Term → Option History} (faith : Sound (input m x) R)
    (copies : ∀ w, R (rep m x (segmentTree w))=some w) (k : forked t) :
    Silent R (rep m x (shape (decode t))) := by
  obtain ⟨a,b,f,g,l,ne⟩ := k
  intro y p
  apply Option.eq_none_iff_forall_ne_some.mpr
  intro z h
  exact ne (conflict (faith (rep_reach m x _) ((rep_before m x f).trans p) (copies a) h)
    (faith (rep_reach m x _) ((rep_before m x g).trans p) (copies b) h) l)

include zero in
/-- Among history-sound readers of the image that read every chain correctly,
the partial function is unique, even without computability constraints. -/
theorem unique {R : Image (Option Label) → Option History}
    (faith : Sound (input m x) (R ∘ decode))
    (copies : ∀ w, R (decode (rep m x (segmentTree w)))=some w)
    (r : Reach (input m x) t) : R (decode t)=word t := by
  have eq := congrArg R (rep_same m zero x r)
  cases h : word t with
  | none =>
    exact eq.symm.trans (forced m x faith copies ((off_iff (root m x r)).mp h) _ .refl)
  | some w =>
    have e : shape (decode t)=segmentTree w := longest_iff.mp h
    rw [e] at eq
    exact eq.symm.trans (copies w)

/-- Confluence forces the silent region to be cofinal for *any* sound
term reader attaining two incompatible histories. Every development-fair
continuation of every reachable term eventually stays in that region. -/
theorem unavoidable {R : Term → Option History} (faith : Sound s₀ R)
    (a : Reach s₀ u) (b : Reach s₀ v) (f : R u=some w) (g : R v=some z)
    (incompatible : ¬ (w <+: z ∨ z <+: w)) (r : Reach s₀ t) :
    (∃ i, Reach t i ∧ Silent R i) ∧
    ∀ h, Path t h → DevelopmentFair h → ∃ n, ∀ j≥n, R (h j)=none := by
  obtain ⟨⟨d,l,k⟩,dead⟩ := joint_silence faith a b f g incompatible
  obtain ⟨i,p,q⟩ := MultiwayObstruction.confluent r (a.trans l)
  have no := dead i (l.trans q) (k.trans q)
  refine ⟨⟨i,p,no⟩,fun h path fair => ?_⟩
  obtain ⟨n,e⟩ := (fair_iff path).mp fair i p
  exact ⟨n,fun j le => no _ (e.trans (path.segment le))⟩

theorem unavoidable_forks (r : Reach (input m x) t) :
    (∃ i, Reach t i ∧ forked i) ∧
    ∀ h, Path t h → DevelopmentFair h → ∃ n, ∀ j≥n, word (h j)=none := by
  have ne : ¬ ([false] <+: [true] ∨ [true] <+: [false]) := by decide
  obtain ⟨⟨i,p,h⟩,k⟩ := unavoidable (sound m x) (rep_reach m x _) (rep_reach m x _)
    (rep_chain m x [false]) (rep_chain m x [true]) ne r
  exact ⟨⟨i,p,(silent_iff m x (r.trans p)).mp h⟩,k⟩

theorem between (r : Reach (input m x) t) (p : Reach t u) (l : Reach u v)
    (a : word t=some w) (b : word v=some w) : word u=some w := by
  apply word_iff.mpr
  intro z
  exact ⟨fun h => (word_iff.mp b _).mp (persistent m x (r.trans p) l _ h),
    fun h => persistent m x r p _ ((word_iff.mp a _).mpr h)⟩

/-- Strictly increasing last times of the stuttering blocks. -/
def Block (j : Nat → Nat) (i n : Nat) :=
  i ≤ j n ∧ ∀ l<n, j l < i

theorem covers {j : Nat → Nat} (inc : StrictMono j) (i : Nat) :
    ∃! n, Block j i n := by
  have large : ∃ n, i ≤ j n := ⟨i,inc.id_le i⟩
  refine ⟨Nat.find large,⟨Nat.find_spec large,fun _ e => lt_of_not_ge (Nat.find_min large e)⟩,?_⟩
  intro n a
  exact Nat.le_antisymm (le_of_not_gt (fun e => (a.2 _ e).not_ge (Nat.find_spec large)))
    (Nat.find_min' large a.1)

theorem jump {j : Nat → Nat} (inc : StrictMono j) (n : Nat) :
    Block j (j n) n ∧ Block j (j n+1) (n+1) :=
  ⟨⟨le_rfl,fun _ e => inc e⟩,
    ⟨inc (Nat.lt_succ_self _),fun _ e => Nat.lt_succ_of_le (inc.monotone (Nat.le_of_lt_succ e))⟩⟩

include zero in
/-- Each action stream is realized on one infinite path of ordinary S
steps. At *every* physical time the reader is defined. The successive
stuttering blocks have exact endpoint j n, so each logical move takes
place on the one contraction from time j n to time j n + 1. -/
theorem streams (β : Nat → Bool) :
    ∃ (g : Nat → Term) (j : Nat → Nat), Path (input m x) g ∧ single g ∧ StrictMono j ∧
      ∀ i n, Block j i n →
        word (g i)=some (stem β n) ∧ config (g i)=some (state m x (stem β n)) := by
  obtain ⟨g,j,p,inc,one,a⟩ := lift_path m zero x β
  refine ⟨g,j,p,one,inc,fun i n h => ?_⟩
  have b : word (g i)=some (stem β n) := by
    have right := word_iff.mpr (a n).1
    have segment := p.segment h.1
    cases n with
    | zero =>
      exact between m x (p.reached 0) (p.segment (Nat.zero_le i)) segment
        (by rw [p.1]; exact first m x) right
    | succ n =>
      exact between m x (p.reached (j n+1)) (p.segment (h.2 n (Nat.lt_succ_self n)))
        segment (word_iff.mpr (a n).2.1) right
  exact ⟨b,label m zero x (p.reached i) b⟩

/-- Lift the prefix order with an absorbing top element for silence. -/
def Extends : Option History → Option History → Prop
  | _, none => True
  | none, some _ => False
  | some a, some b => a <+: b

theorem monotone (r : Reach (input m x) t) (p : Reach t u) : Extends (word t) (word u) := by
  cases b : word u with
  | none => cases word t <;> trivial
  | some z =>
    cases a : word t with
    | none => have := b.symm.trans (absorbing m x r a _ p); contradiction
    | some w => exact sound m x r p a b

variable (C : Nat → Option History)

def height : Nat → Nat
  | 0 => 1
  | n+1 => height n + ((C n).getD []).length

theorem height_positive (i : Nat) : 1 ≤ height C i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [height]; exact Nat.le_add_right_of_le ih

/-- After silence, extend to a full finite tree large enough to retain
the last visible chain and both first-level children. -/
def picture (i : Nat) : Front :=
  match C i with
  | some w => segmentTree w
  | none => full (height C i)

theorem picture_root (i : Nat) : (picture C i).contains []=true := by
  unfold picture
  cases C i with
  | none => exact (full_iff ..).mpr (Nat.zero_le _)
  | some _ => exact (chain_iff ..).mpr List.nil_prefix

theorem picture_word (i : Nat) : longest (picture C i)=C i := by
  unfold picture
  cases C i with
  | some w => exact on_chain w
  | none =>
    apply Option.eq_none_iff_forall_ne_some.mpr
    intro w e
    have same := longest_iff.mp e
    have yes (b : Bool) : [b] <+: w := by
      rw [← chain_iff,← same,full_iff]
      exact height_positive C i
    have := conflict (yes false) (yes true) rfl
    contradiction

theorem pictures (h : ∀ i, Extends (C i) (C (i+1))) : Schedule (picture C) := by
  refine ⟨picture_root C,fun i => ?_⟩
  have e := h i
  simp only [picture]
  cases a : C i <;> cases b : C (i+1) <;> rw [a,b] at e
  · intro w g
    apply (full_iff ..).mpr
    rw [height]
    exact Nat.le_add_right_of_le ((full_iff ..).mp g)
  · exact False.elim e
  · intro w g
    apply (full_iff ..).mpr
    rw [height,a]
    exact Nat.le_add_left_of_le ((chain_iff ..).mp g).length_le
  · exact chain_le.mpr e

def Samples (s₀ : Term) (strict : Bool) (C : Nat → Option History) :=
  ∃ (g : Nat → Term) (f : Nat → Nat), Path s₀ g ∧ StrictMono f ∧
    (strict=true → single g) ∧ ∀ i, word (g (f i))=C i

/-- The complete spectrum at strictly increasing physical sample times.
Repeated samples and unbounded stuttering are allowed. The same spectrum
is realized by paths adding at most one visible address per contraction. -/
theorem spectrum (strict : Bool) :
    Samples (input m x) strict C ↔ ∀ i, Extends (C i) (C (i+1)) := by
  constructor
  · rintro ⟨g,f,p,inc,_,a⟩ i
    rw [← a,← a]
    exact monotone m x (p.reached _) (p.segment (inc.monotone (Nat.le_succ i)))
  · intro h
    obtain ⟨g,f,p,one,inc,_,shows⟩ := schedule m x (pictures C h)
    refine ⟨g,f,p,inc,fun _ => one,fun i => ?_⟩
    have s : shape (decode (g (f i)))=picture C i := by
      apply DepthS.Branch.Cut.ext
      intro w
      rw [Bool.eq_iff_iff,shape_present,shows]
    rw [word,s,picture_word]

include zero in
theorem config_word (r : Reach (input m x) t) :
    config t=(word t).map (state m x) := by
  cases h : word t with
  | none => rw [config,h]; rfl
  | some _ => exact label m zero x r h

include zero in
/-- Exact projected configuration traces, including possible machine
merges. One coherent sequence of histories must witness the entire trace. -/
theorem config_spectrum (strict : Bool) (A : Nat → Option Label) :
    (∃ (g : Nat → Term) (f : Nat → Nat), Path (input m x) g ∧ StrictMono f ∧
      (strict=true → single g) ∧ ∀ i, config (g (f i))=A i) ↔
      ∃ D : Nat → Option History, (∀ i, Extends (D i) (D (i+1))) ∧
        ∀ i, (D i).map (state m x)=A i := by
  constructor
  · rintro ⟨g,f,p,inc,one,a⟩
    exact ⟨fun i => word (g (f i)),(spectrum m x _ strict).mp ⟨g,f,p,inc,one,fun _ => rfl⟩,
      fun i => (config_word m zero x (p.reached _)).symm.trans (a i)⟩
  · rintro ⟨D,h,e⟩
    obtain ⟨g,f,p,inc,one,a⟩ := (spectrum m x D strict).mpr h
    exact ⟨g,f,p,inc,one,fun i => by rw [config_word m zero x (p.reached _),a,e]⟩

end Live.Branch.Raw.Uniform.Boundary
