import ExactMultiway
import DirectCertified

/-! A deterministic machine with one enabled bit. Its histories read full tapes. -/
namespace Shield.Universal
open TwoScans TwoScans.Term TwoScans.Automata Turing
open DirectMemory DirectTerminal DirectPost DirectOutput MultiwayFork
open MultiwayObstruction (Reach)
open MultiwayProduct (History)
open DirectCertified (symbols)

variable {Q Γ : Type} [Inhabited Γ]

def choices (δ : Q → Γ → Option (Instruction Q Γ)) : Choices (Phase Q) Γ
  | false => fun q a => some (extend δ q a)
  | true => fun _ _ => none

theorem to_clock {δ : Q → Γ → Option (Instruction Q Γ)} {x y : Tape (Phase Q) Γ}
    {w : History} (r : Run (choices δ) default x w y) :
    clock (DirectTerminal.step δ) w.length x = y := by
  induction r with
  | nil => rfl
  | cons b first rest ih =>
    cases b with
    | true => contradiction
    | false =>
      change some (DirectTerminal.step δ _) = some _ at first
      cases first
      exact ih

theorem of_clock (δ : Q → Γ → Option (Instruction Q Γ)) (x : Tape (Phase Q) Γ) (n : Nat) :
    Run (choices δ) default x (List.replicate n false) (clock (DirectTerminal.step δ) n x) := by
  induction n generalizing x with
  | zero => exact .nil _
  | succ n ih =>
    rw [List.replicate_succ]
    exact .cons false (show Heap.tapeStep (choices δ false) default x =
        some (DirectTerminal.step δ x) from rfl) (ih _)

variable {P : Type} [FinStates P] [DecidableEq P] [Inhabited P]
abbrev TM (P : Type) [Inhabited P] := TM0.Machine UniversalPost.Cell P

def seed {P : Type} [FinStates P] [DecidableEq P] [Inhabited P]
    (M : TM0.Machine UniversalPost.Cell P) (p x : List Bool) : Term :=
  input (symbols P) (choices (instruction M)) default (liftTape (start (BinaryInput.tape p x)))

theorem linear {P : Type} [FinStates P] [DecidableEq P] [Inhabited P]
    (M : TM0.Machine UniversalPost.Cell P) :
    ∃ a b, ∀ p x, size (seed M p x) ≤ a + b*(p.length+x.length) := by
  obtain ⟨a,b,cap⟩ := linear_size (symbols P) (choices (instruction M)) default
  refine ⟨a+b*3,b,?_⟩
  intro p x
  have z := cap (liftTape (start (P:=P) (BinaryInput.tape p x)))
  simpa [seed,liftTape,start,BinaryInput.tape_size,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using z


def returned (P : Type) [FinStates P] [DecidableEq P] (t : Term) (y : List Bool) : Prop :=
  ∃ w c, query (symbols P) t w = some c ∧ c.control.state = .signal ∧
    DirectCertified.outputBits c = y

theorem via_clock (M : TM P) (a : SourceTape P) (y : List Bool) :
    (∃ t, Reach (input (symbols P) (choices (instruction M)) default a) t ∧ returned P t y) ↔
    ∃ i, let v := clock (DirectTerminal.step (instruction M)) i a
         v.control.state = .signal ∧ DirectCertified.outputBits v = y := by
  constructor
  · rintro ⟨t,rt,w,c,h,hs,hb⟩
    have r := ((query_iff rt w c).mp h).2
    exact ⟨w.length,by rw [to_clock r]; exact ⟨hs,hb⟩⟩
  · rintro ⟨i,hs,hb⟩
    obtain ⟨t,rt,h⟩ := (query_legal (symbols P) _ _).mpr (of_clock (instruction M) a i)
    exact ⟨t,rt,_,_,h,hs,hb⟩

theorem via_fair (M : TM P) (p x y : List Bool) (f : Nat → Term)
    (start : f 0 = seed M p x) (advance : ∀ i, Reach (f i) (f (i+1)))
    (fair : DevelopmentFair f) :
    (∃ t, Reach (seed M p x) t ∧ returned P t y) ↔
      ∃ n, ∀ j ≥ n, returned P (f j) y := by
  constructor
  · rintro ⟨t,rt,w,c,h,hs,hb⟩
    unfold seed at rt start
    obtain ⟨n,k⟩ := query_fair start advance fair ((query_iff rt w c).mp h).2
    exact ⟨n,fun j hj => ⟨w,c,k j hj,hs,hb⟩⟩
  · rintro ⟨n,k⟩
    refine ⟨f n,?_,k n le_rfl⟩
    rw [←start]
    clear k
    induction n with
    | zero => exact .refl
    | succ i ih => exact ih.trans (advance i)

set_option linter.style.haveILetI false
theorem all_functions :
    ∃ (P : Type) (fp : FinStates P) (dp : DecidableEq P) (st : Inhabited P)
      (M : @TM0.Machine UniversalPost.Cell P st), letI := fp; letI := dp; letI := st
      ∀ f : List Bool →. List Bool, Partrec f → ∃ p : List Bool, ∀ x y,
        (∃ t, Reach (seed M p x) t ∧ returned P t y) ↔ y ∈ f x := by
  obtain ⟨P,fp,dp,q,M,dom,out⟩ := FiniteUniversalPost.finite_universal
  letI := fp
  letI := dp
  letI : Inhabited P := ⟨q⟩
  refine ⟨P,fp,dp,⟨q⟩,M,?_⟩
  intro f hf
  obtain ⟨c,pg⟩ := StringCoding.program hf
  refine ⟨BinaryInput.program c,?_⟩
  intro x y
  unfold seed
  rw [BinaryInput.source_tape,via_clock]
  let init := liftTape (start (P:=P) (UniversalPost.tapeInput c (StringCoding.pack x)))
  let run := fun i => clock (DirectTerminal.step (instruction M)) i init
  constructor
  · rintro ⟨i,hs,he⟩
    let bits := TapeDecoder.digits (previousRight (run i))
    obtain ⟨k,hk,bk⟩ := (source_signal M dom out c (StringCoding.pack x) bits).mp ⟨i,hs,rfl⟩
    rw [pg] at hk
    obtain ⟨z,hz,rfl⟩ := (Part.mem_map_iff _).mp hk
    rw [StringCoding.binary_pack] at bk
    change bits.dropLast = y at he
    have eq : z = y := by simpa [bk] using he
    exact eq ▸ hz
  · intro hy
    have hy' : StringCoding.pack y ∈ c.eval (StringCoding.pack x) := by
      rw [pg]
      exact (Part.mem_map_iff _).mpr ⟨y,hy,rfl⟩
    obtain ⟨i,hs,hyb⟩ := (source_signal M dom out c (StringCoding.pack x) _).mpr
      ⟨StringCoding.pack y,hy',rfl⟩
    exact ⟨i,hs,by simp [DirectCertified.outputBits,hyb,StringCoding.binary_pack]⟩


end Shield.Universal
