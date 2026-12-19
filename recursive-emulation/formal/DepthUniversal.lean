import DepthInput

/-! A single serial strategy, a single literal completion marker, and
a uniform sliding-window output decoder for all partial recursive functions. -/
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

variable [FinStates P] [DecidableEq P]

theorem complete_at
    (dom : ∀ (c : Code) (n : Nat), (TM0.eval M (tapeInput c n)).Dom ↔ (c.eval n).Dom)
    (out : ∀ (c : Code) (n m : Nat) t,
      m ∈ c.eval n → t ∈ TM0.eval M (tapeInput c n) → Outputs t m)
    {f : Word →. Word} (c : Code)
    (pg : ∀ w, c.eval (StringCoding.pack w) = (f w).map StringCoding.pack)
    (j : Nat) (r : beacon <:+: rawAt M (BinaryInput.program c) x j) :
    ∃ y, decode (rawAt M (BinaryInput.program c) x j)=some y := by
  let p := BinaryInput.program c
  have stop := (ready M p x j).mp r
  obtain ⟨i,_,h⟩ := List.mem_map.mp stop
  unfold origin at h
  rw [BinaryInput.source_tape] at h
  obtain ⟨v,hv⟩ := stop_halted M _ i h
  have result := (eval_tape M (tapeInput c (StringCoding.pack x)) (view v).right₀).mpr ⟨v,hv,rfl⟩
  have hx := (dom c _).mp result.1
  rw [pg] at hx
  obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp (show (f x).Dom from hx)
  have answered := (Live.Stream.source_exact M x y dom out c pg).mpr hy
  refine ⟨y,?_⟩
  rw [decode,slide_all]
  exact first_stop (g:=stream M (origin P p x)) answered stop

def bits (N : Nat) (t : Term) (j : Nat) := code (run N 0 j t)

/-- Correct at every intermediate term. The first occurrence of the
ten-bit word is already sufficient, with no external clock or timeout. -/
def Computes (N : Nat) (t : Term) (a : Part Word) : Prop :=
  (∀ j, beacon <:+: bits N t j ↔ ∃ y, decode (bits N t j)=some y) ∧
  (∀ j y, decode (bits N t j)=some y → y ∈ a ∧ ∀ k ≥ j, decode (bits N t k)=some y) ∧
  (∀ y, y ∈ a → ∃ j, decode (bits N t j)=some y)

theorem Computes.domain {N t a} (h : Computes N t a) :
    (∃ j, beacon <:+: bits N t j) ↔ a.Dom := by
  constructor
  · rintro ⟨j,r⟩
    obtain ⟨y,g⟩ := (h.1 j).mp r
    exact (h.2.1 j y g).1.1
  · intro ha
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp ha
    obtain ⟨j,r⟩ := h.2.2 y hy
    exact ⟨j,(h.1 j).mpr ⟨y,r⟩⟩

theorem Computes.permanent {N t a} (h : Computes N t a) (y : Word) :
    (∃ j, ∀ k ≥ j, decode (bits N t k)=some y) ↔ y ∈ a := by
  constructor
  · rintro ⟨j,q⟩
    exact (h.2.1 j y (q j le_rfl)).1
  · intro hy
    obtain ⟨j,r⟩ := h.2.2 y hy
    exact ⟨j,(h.2.1 j y r).2⟩

theorem universal_for
    (dom : ∀ (c : Code) (n : Nat), (TM0.eval M (tapeInput c n)).Dom ↔ (c.eval n).Dom)
    (out : ∀ (c : Code) (n m : Nat) t,
      m ∈ c.eval n → t ∈ TM0.eval M (tapeInput c n) → Outputs t m)
    (f : Word →. Word) (hf : Partrec f) :
    ∃ p, ∀ x, Computes (book M).slots (input M p x) (f x) := by
  obtain ⟨c,pg⟩ := StringCoding.program hf
  let p := BinaryInput.program c
  refine ⟨p,fun x => ?_⟩
  have eq (y : Word) := (exact_source M p x y).trans (Live.Stream.source_exact M x y dom out c pg)
  exact ⟨fun j => ⟨complete_at M x dom out c pg j, fun ⟨y,r⟩ => decoded_ready M p x y j r⟩,
    fun j y r => ⟨(eq y).mp ⟨j,r⟩,fun _ le => stays M p x y le r⟩,fun y => (eq y).mpr⟩

set_option linter.style.haveILetI false in
theorem universality :
    ∃ (N : Nat) (E : Word → Word → Term) (d : Dictionary),
      (∀ p x, code (E p x) = d.write p x) ∧
      (∀ p x j, Inner (run N 0 j (E p x)) (run N 0 (j+1) (E p x))) ∧
      (∀ f : Word →. Word, Partrec f → ∃ p, ∀ x, Computes N (E p x) (f x)) := by
  obtain ⟨P,fp,dp,q,M,dom,out⟩ := FiniteUniversalPost.finite_universal
  letI := fp
  letI := dp
  letI : Inhabited P := ⟨q⟩
  obtain ⟨d,h⟩ := fixed_layout M
  exact ⟨(book M).slots,(fun p x => input M p x),d,h,fun p x j =>
    innermost ((book M).all_steps (origin P p x) j).1,universal_for M dom out⟩

end DepthS
