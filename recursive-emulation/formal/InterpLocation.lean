import InterpProgram

/-! Relocation. Offsets computed before assembling a program agree with
the positions after all references have been filled in. -/
namespace DepthS.Interpreter
open DirectMemory
open DirectTerminal (clock clock_succ)
open Live.Stream (Token)

def Block (p : List Ins) (k : Nat) (w : List Ins) :=
  ∃ l r, p=l++(w++r) ∧ l.length=k

namespace Block

variable {p u v : List Ins} {k : Nat} {i : Ins}

theorem head (h : Block p k (i::v)) : p[k]?=some i := by
  obtain ⟨l,r,rfl,rfl⟩ := h
  exact at_head l i (v++r)

theorem tail (h : Block p k (i::v)) : Block p (k+1) v := by
  obtain ⟨l,r,rfl,rfl⟩ := h
  exact ⟨l++[i],r,by simp,by simp⟩

theorem split (h : Block p k (u++v)) : Block p k u ∧ Block p (k+u.length) v := by
  obtain ⟨l,r,rfl,rfl⟩ := h
  exact ⟨⟨l,v++r,by simp,rfl⟩,⟨l++u,r,by simp,by simp⟩⟩

theorem fits (h : Block p k u) (len : 0 < u.length) : Valid p (some k) := by
  obtain ⟨l,r,rfl,rfl⟩ := h
  intro j eq
  cases eq
  simp only [List.length_append]
  omega

theorem ok (h : Block p k (i::v)) : Valid p (some k) :=
  h.fits (Nat.succ_pos _)

end Block

variable {n : Nat} (g : Guest n)

theorem same_length (l : List (Fin n)) :
    (l.flatMap (row g (offset g))).length =
    (l.flatMap (row g fun _ => 0)).length := by
  induction l with
  | nil => rfl
  | cons q l h =>
    simp only [List.flatMap_cons,List.length_append,h]
    rw [row_length g (offset g) (fun _ => 0)]

theorem locateRow (q : Fin n) : Block (program g) (offset g q) (row g (offset g) q) := by
  have b : q.val < (List.finRange n).length := by simp
  have decomp := List.take_append_drop q.val (List.finRange n)
  rw [List.drop_eq_getElem_cons b, show (List.finRange n)[q.val]=q by simp] at decomp
  have h := congrArg (List.flatMap (row g (offset g))) decomp.symm
  rw [List.flatMap_append,List.flatMap_cons] at h
  exact ⟨_,_,h,same_length g _⟩

theorem validTarget (q : Option (Fin n)) : Valid (program g) (q.map (offset g)) := by
  cases q with
  | none => intro j h; cases h
  | some i => exact (locateRow g i).ok

end DepthS.Interpreter
