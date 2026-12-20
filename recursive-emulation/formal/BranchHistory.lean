import BranchUniversal

/-! The very same unrestricted seed has both a finite-control output
reader and a prefix of physical configuration records. To find the
latest record on the zero arm, follow one decreasing selector until it
fails. No computation of the binary image or the transition table occurs
in either reader. -/
namespace Live.Branch.OneRoute
open TwoScans TwoScans.Automata DirectMemory DirectTerminal DirectOutput
open MultiwayObstruction (Reach)
open DirectPost (instruction)
open Shield.Universal (TM code)
open Live.Reader (Word)
open Live.Stream (origin)
open Raw.Uniform.Deterministic (Rounds repeated overtake)
open MultiwayChain (full)
open DepthS (Dictionary)
open DepthS.SerialIO (writer)
open DirectCertified (symbols)

variable {P : Type} [FinStates P] [DecidableEq P]
variable (δ : Physical P → UniversalPost.Cell → Instruction (Physical P) UniversalPost.Cell)
  (x : SourceTape P)
variable {t u : Term}

def time (P : Type) [FinStates P] [DecidableEq P] (t : Term) : Nat :=
  match h : descend P t with
  | none => 0
  | some v => time P v + 1
termination_by size t
decreasing_by exact (finite_choice ..).1.shrink h

theorem available (P : Type) [FinStates P] [DecidableEq P] (t : Term) (i : Nat) :
    (iter (descend P) i t).isSome=true ↔ i ≤ time P t := by
  induction i generalizing t with
  | zero => exact iff_of_true rfl (Nat.zero_le _)
  | succ i ih =>
    rw [iter_first,time]
    cases h : descend P t with
    | none => simp
    | some v => simpa using ih v

def snapshot (P : Type) [FinStates P] [DecidableEq P] (t : Term) (i : Nat) :=
  sampleTape (symbols P) (descend P) i t

/-- A fixed fallback on malformed trees. -/
def latest (P : Type) [FinStates P] [DecidableEq P] (t : Term) : SourceTape P :=
  (snapshot P t (time P t)).getD ⟨⟨.spent,true⟩,[],[]⟩

abbrev sourceAt (i : Nat) := clock (tick δ default) i x

theorem snapshot_exact (r : Reach (root δ x) t) (i : Nat) :
    snapshot P t i = if i≤time P t then some (sourceAt δ x i) else none := by
  obtain ⟨h,q,l⟩ := linked δ x i
  simp only [snapshot,sampleTape,← available]
  cases e : iter (descend P) i t with
  | none => rfl
  | some v => exact readCall_reach (book δ) q (l.sound r e)

theorem present_record (r : Reach (root δ x) t) :
    latest P t = sourceAt δ x (time P t) ∧
    ∃ v, Occ v t ∧ readCall (symbols P) v = some (latest P t) := by
  have a := snapshot_exact δ x r (time P t)
  rw [ite_eq_left le_rfl] at a
  have b : latest P t = sourceAt δ x (time P t) := by rw [latest,a]; rfl
  obtain ⟨v,q,h⟩ := Option.bind_eq_some_iff.mp a
  exact ⟨b,v,Flow.Tracks.occ (Flow.Tracks.iterate (tracked _ _ false) _) q,by rwa [b]⟩

theorem mono (r : Reach (root δ x) t) (a : Reach t u) : time P t ≤ time P u := by
  let i := time P t
  obtain ⟨_,_,l⟩ := linked δ x i
  obtain ⟨_,e⟩ := Option.isSome_iff_exists.mp ((available P t i).mpr le_rfl)
  obtain ⟨v,h,_⟩ := l.stable r a e
  exact (available P u i).mp (Option.isSome_iff_exists.mpr ⟨v,h⟩)

theorem all_visible (r : Reach (root δ x) t) (w : List Bool)
    (v : Raw.view (symbols P) t w) : inspect (symbols P) w t=some (sourceAt δ x w.length) := by
  rw [(read_visible _ _ _ _ r w).mp v, follows]

theorem grows {g : Nat → Term} (r : Reach (root δ x) t) (p : Rounds t g)
    (f : Shield.DevelopmentFair g) (N : Nat) :
    ∃ n, ∀ j≥n, N≤time P (g j) ∧ ∀ i≤N, snapshot P (g j) i=some (sourceAt δ x i) := by
  obtain ⟨_,_,l⟩ := linked δ x N
  obtain ⟨d,_,e⟩ := l.transfer Shield.inner
  have le := (available P _ N).mp (Option.isSome_iff_exists.mpr ⟨_,e 0⟩)
  have a := Shield.inner.later (d+0) (root δ x)
  obtain ⟨n,k⟩ := overtake r p f a
  refine ⟨n,fun j h => ?_⟩
  have b := le.trans (mono δ x a (k j h))
  exact ⟨b,fun i hi => by rw [snapshot_exact δ x (r.trans (p.reached j)),ite_eq_left (hi.trans b)]⟩

theorem initial : time P (root δ x) = 0 := by
  by_contra ne
  have h := (available P _ 1).mpr (Nat.one_le_iff_ne_zero.mpr ne)
  have v : Raw.view (symbols P) (root δ x) [false] := by
    change (descend P (root δ x)).isSome=true at h
    simpa [Raw.view,visible,walk,seqS,descend,nextPort] using h
  have z := (Raw.initial_only _ _ _ _ _).mp v
  contradiction

def Configurations (s₀ : Term) : Prop :=
  time P s₀=0 ∧ ∀ t, Reach s₀ t →
    (∀ w, Raw.view (symbols P) t w → inspect (symbols P) w t=some (sourceAt δ x w.length)) ∧
    (∀ i, snapshot P t i = if i≤time P t then some (sourceAt δ x i) else none) ∧
    latest P t=sourceAt δ x (time P t) ∧
    (∃ v, Occ v t ∧ readCall (symbols P) v=some (latest P t)) ∧
    (∀ u, Reach t u → time P t≤time P u) ∧
    (∀ g, Rounds t g → Shield.DevelopmentFair g → ∀ N, ∃ n, ∀ j≥n, N≤time P (g j) ∧
      ∀ i≤N, snapshot P (g j) i=some (sourceAt δ x i)) ∧
    (∀ N, ∃ n, ∀ j≥n, N≤time P (full t j) ∧
      ∀ i≤N, snapshot P (full t j) i=some (sourceAt δ x i))

theorem configurations : Configurations δ x (root δ x) :=
  ⟨initial δ x,fun _ r => ⟨all_visible δ x r,snapshot_exact δ x r,
    (present_record δ x r).1,(present_record δ x r).2,fun _ => mono δ x r,
    fun _ => grows δ x r,grows δ x r (repeated _).1 (repeated _).2⟩⟩

/-- The two interfaces refer to the identical physical term. The
configuration reader uses only the finite alphabet, and the answer
reader is a single fixed finite table before quantification over f. -/
theorem joint :
    ∃ (P : Type) (fp : FinStates P) (dp : DecidableEq P)
      (st : Inhabited P) (M : @Turing.TM0.Machine UniversalPost.Cell P st),
      letI := fp; letI := dp; letI := st
      ∃ (d : Dictionary) (I Q : Type) (_ : FinStates I) (_ : FinStates Q)
        (m : Reader.Machine I Q),
        (∀ p x, (writer d).run (DepthS.SerialIO.wire p x)=some (code (encode M p x))) ∧
        (∀ t, (m.run t).2 + 2 ≤ 4 * size t) ∧
        Regular (fun t => (m.run t).1.isSome=true) ∧
        (∀ (B : Type) [FinStates B] (δ : B → Bool → B) (b : B) (a : B → Bool),
          Regular (fun t => ∃ w, (m.run t).1=some w ∧ a (w.foldl δ b)=true)) ∧
        (∀ p x, Configurations (extend (instruction M)) (origin P p.reverse x.reverse)
          (encode M p x)) ∧
        ∀ f : Word →. Word, Partrec f → ∃ p, ∀ x,
          Robust (fun t => (m.run t).1) (encode M p x) (f x) := by
  obtain ⟨P,fp,dp,q,M,dom,out⟩ := FiniteUniversalPost.finite_universal
  let _ := fp
  let _ := dp
  let _ : Inhabited P := ⟨q⟩
  obtain ⟨d,writes⟩ := layout M
  obtain ⟨I,Q,fi,fq,m,read⟩ := read_by_machine P
  refine ⟨P,fp,dp,⟨q⟩,M,d,I,Q,fi,fq,m,writes,Reader.linear m,Reader.regular_domain m,
    fun _ _ δ b a => Reader.regular_inverse m δ b a,fun _ _ => configurations _ _,?_⟩
  intro f hf
  let g (x : Word) := f x.reverse
  have hg : Partrec g := hf.comp Primrec.list_reverse.to_comp
  obtain ⟨c,pg⟩ := StringCoding.program hg
  refine ⟨(BinaryInput.program c).reverse,fun x =>
    of_source M m read (BinaryInput.program c).reverse x (f x) (fun y => ?_)⟩
  simpa only [List.reverse_reverse,g] using Stream.source_exact M x.reverse y dom out c pg

end Live.Branch.OneRoute
