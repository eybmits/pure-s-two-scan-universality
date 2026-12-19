import DepthBuild
import DirectMemoryRoute

/-! The depth of an emitted call determines which row is entered.
All indices are zero-based. The first row is the right child. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app

variable {a b k l r t u x y z g f : Term} {d N n : Nat}
variable {α : Type}

def rows (row : α → Term) : List α → Term
  | [] => s
  | i::is => pair (rows row is) (pad 1 (row i))

theorem rows_plain {row : α → Term} (hn : ∀ i, nf (row i)=true) (is) :
    Plain (rows row is) := by
  induction is with
  | nil => exact plain_s
  | cons i is ih => exact ih.pairing (nf_pad 1 _ |>.trans (hn i))

variable [DecidableEq α]

def readPhase (op : Bool) := if op then 61 else 52
def pulseLength (N : Nat) (op : Bool) (i : Nat) := N + (123-readPhase op) - i
def pulse (N : Nat) (op : Bool) (i : Nat) := pad (pulseLength N op i) (cell s)
theorem pulse_plain (N op i) : Plain (pulse N op i) := (plainCell nf_s).padAll _

def pack (t x : Term) := pair s (pair t x)
@[simp] theorem nf_pack (t x) : nf (pack t x) = (nf t && nf x) := by simp [pack]
theorem pack_plain (nt : nf t=true) (nx : nf x=true) : Plain (pack t x) :=
  plain_s.pairing (by simp [nt,nx])

theorem selectRow {row : α → Term} (hn : ∀ i, nf (row i)=true)
    (hx : nf x=true) (i : α) (is : List α) (mem : i ∈ is) (bd : is.length ≤ N) :
    Via N (period N - is.idxOf i) (rows row is ⋄ x) 2 (row i ⋄ x) (is.idxOf i+2) := by
  induction is with
  | nil => contradiction
  | cons j js ih =>
    rw [List.idxOf_cons]
    by_cases h : j=i
    · subst j
      simp only [beq_self_eq_true,↓reduceIte,Nat.sub_zero]
      have p0 : priority N 0=true := by rw [pref_small N (by decide)]; rfl
      have lead := preferR p0 (rows_plain hn js) (plainWrap (hn i) 0) hx
      exact .reset (by rw [Nat.mod_self,Nat.zero_mod]) (lead.comp (delay N 1 1 (hn i) hx))
    · have h' := List.mem_of_ne_of_mem (Ne.symm h) mem
      have j0 : js.idxOf i < js.length := List.idxOf_lt_length_iff.mpr h'
      have lt : js.length < N := by simp at bd; omega
      simp only [beq_eq_false_iff_ne.mpr h, Bool.false_eq_true,↓reduceIte]
      have p : strictL N (period N-(js.idxOf i+1)) :=
        sl_big (by unfold period; omega) (by unfold period; omega)
      have lead := preferL p (rows_plain hn js) (plainWrap (hn j) 0) hx
      have e : period N-(js.idxOf i+1)+1 = period N-js.idxOf i := by unfold period; omega
      rw [e] at lead
      exact lead.comp (ih h' (by omega))

theorem transmit (op : Bool) (lt : n < N) (pt : Plain t) (px : Plain x) :
    Via N (readPhase op+3) (pulse N op n ⋄ pair t x) (period N-n) (t ⋄ pack t x) (pulseLength N op n+3) := by
  have h : readPhase op ≤ 61 := by cases op <;> decide
  have y := pt.pairing px.normal
  have hop := (delay N (readPhase op+3) (pulseLength N op n) (plainCell nf_s).normal y.normal).comp
    (send N _ nf_s y.normal)
  have p : strictL N (readPhase op+3+pulseLength N op n+1) :=
    sl_big (by unfold pulseLength; omega) (by unfold pulseLength period; omega)
  have m : nf (pair s (pair t x))=true := (plain_s.pairing y.normal).normal
  have h : scan (x ⋄ pair s (pair t x)) = [] := px.on m
  have via : Via N (readPhase op+3+pulseLength N op n+1) (pair t x ⋄ pair s (pair t x))
      (readPhase op+3+pulseLength N op n+1+1) (t ⋄ pack t x) 1 :=
    .silent (forceRoot N _ y.normal m) (y.on m) (Via.left (.inl p) h)
  rw [show period N-n=readPhase op+3+pulseLength N op n+1+1 by unfold period pulseLength; omega]
  exact (hop.comp via).cost (by omega)

end DepthS
