import DepthParser

/-! Composition with the finite source machine, using the very same
terminal protocol as the parallel construction. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Automata
open Live.Stream (Token)
open Shield.Universal (code code_prefix)
open TwoScans.UniversalPost Turing
open DirectMemory DirectTerminal DirectPost DirectOutput
open DirectCertified (symbols)
open Shield.Universal (TM)
open Live.Stream (observed display origin complete source)

variable {P : Type} [Inhabited P] (M : TM P) (p x y : Word)

def stream (v : SourceTape P) (i : Nat) :=
  observed (clock (DirectTerminal.step (instruction M)) i v)

/-- A stop token from a live tape requires an actual halting computation. -/
theorem stop_halted (v : DirectMemory.Tape (Control P) Cell) (i : Nat)
    (h : stream M (liftTape v) i = .stop) :
    ∃ t, t ∈ StateTransition.eval (Heap.tapeStep (instruction M) default) v := by
  induction i generalizing v with
  | zero => cases h
  | succ i ih =>
    change stream M (DirectTerminal.step (instruction M) (liftTape v)) i = .stop at h
    rw [live_step] at h
    cases e : Heap.tapeStep (instruction M) default v with
    | none => exact ⟨v,StateTransition.mem_eval.mpr ⟨.refl,e⟩⟩
    | some u =>
      rw [e] at h
      obtain ⟨t,ht⟩ := ih u h
      exact ⟨t,by rwa [StateTransition.reaches_eval
        (f:=Heap.tapeStep (instruction M) default) (Relation.ReflTransGen.single e)]⟩

variable [FinStates P] [DecidableEq P]

def book : Codebook (Physical P) Cell where
  index := fun _ => Index.full (symbols P)
  slots := (symbols P).items.length
  fits := fun _ => le_rfl
  delta := extend (instruction M)
  blank := default
  label := fun _ j => glyph (display j)
  normal := fun _ _ => normal_glyph _
  readSymbol := fun _ => rfl
  readTail := fun _ => rfl
  readMark := fun _ => rfl
  readEmpty := fun _ => rfl
  focusLabel := fun _ _ => rfl
  oppositeLabel := fun _ _ => rfl

def input := (book M).seed (origin P p x)
def rawAt (j : Nat) := code (run (book M).slots 0 j (input M p x))
def count (j : Nat) := (book M).doneCount (origin P p x) j

theorem emit_one (v : SourceTape P) (i) :
    symbol ((book M).expected v i).1 = some (stream M v i) := by
  change symbol (glyph (display (Live.flow (extend (instruction M)) default v i).opposite.tag)) = _
  rw [symbol_glyph, Live.Stream.display_flow]
  rfl

theorem read_all (v : SourceTape P) (l : List Nat) :
    (l.map ((book M).expected v)).filterMap (fun x => symbol x.1) = l.map (stream M v) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [emit_one,ih]

theorem slide_all (j : Nat) :
    slide (rawAt M p x j) = samples (stream M (origin P p x)) (count M p x j) := by
  unfold rawAt
  rw [slide_code,text_eq]
  change (receipts ((book M).snapshot (origin P p x) j)).filterMap _ = _
  rw [Codebook.completed]
  exact read_all _ _ _

theorem slide_mono {j k : Nat} (le : j≤k) :
    slide (rawAt M p x j) <+: slide (rawAt M p x k) := by
  rw [slide_all,slide_all]
  exact samples_mono ((book M).count_mono _ le)

theorem stays {j k : Nat} (le : j≤k) (a : decode (rawAt M p x j)=some y) :
    decode (rawAt M p x k)=some y := parse_persistent (slide_mono M p x le) a

theorem exact_source :
    (∃ j, decode (rawAt M p x j)=some y) ↔ complete y (source M (origin P p x)) := by
  constructor
  · rintro ⟨j,h⟩
    rw [decode,slide_all] at h
    exact parse_sound h
  · intro h
    obtain ⟨i,r⟩ := parse_total (g:=stream M (origin P p x)) h
    obtain ⟨j,q,_⟩ := (book M).exact_arrival (origin P p x) i
    exact ⟨j,by rw [decode,slide_all,count,q]; exact r⟩

/-- This predicate checks every bit offset of a single snapshot. -/
theorem ready (j : Nat) :
    beacon <:+: rawAt M p x j ↔ Token.stop ∈ samples (stream M (origin P p x)) (count M p x j) := by
  rw [←slide_all,slide_iff]; rfl

theorem decoded_ready (j : Nat) (r : decode (rawAt M p x j)=some y) :
    beacon <:+: rawAt M p x j := by
  rw [decode,slide_all] at r
  exact (ready M p x j).mpr (parse_stop r)

end DepthS
