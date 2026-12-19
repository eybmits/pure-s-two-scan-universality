import InterpFragment

/-! A positive-time simulation of one guest step by the 40-state table.
The program is static and either stack may be empty. -/
namespace DepthS.Interpreter
open DirectMemory
open DirectTerminal (clock clock_succ)
open Live.Stream (Token)

variable {n : Nat} {t : Config} {g : Guest n} {q : Fin n} {x : Stacks}

def Represents (g : Guest n) (q : Fin n) (x : Stacks) :=
  Fetch (program g) (offset g q) x

theorem simulate (f : Represents g q x t) :
    ∃ z, Later t z ∧ Resume (program g) (move g q x).2
      ((move g q x).1.map (offset g)) z := by
  have seg := locateRow g q
  unfold row at seg
  obtain ⟨zero,one⟩ := seg.tail.split
  rw [fragment_length] at one
  have h := updateR x
  unfold move
  cases e : top x.r with
  | false =>
    rw [e] at h
    obtain ⟨s,a,fs⟩ := execute f seg.head h rfl
      (zero.fits (by rw [fragment_length]; apply positive))
    obtain ⟨z,c,w⟩ := runFragment false (g q false) zero fs
    exact ⟨z,a.trans c,w⟩
  | true =>
    rw [e] at h
    obtain ⟨s,a,fs⟩ := execute f seg.head h rfl
      (one.fits (by rw [fragment_length]; apply positive))
    obtain ⟨z,c,w⟩ := runFragment true (g q true) one fs
    exact ⟨z,a.trans c,w⟩

def initial (g : Guest n) (xs : Bits) : Config :=
  rt .fetch [.dollar,.dot] ((script (program g)).tail ++ rhs xs 0)

def load (xs : Bits) : Stacks := ⟨[],xs⟩

theorem initial_ok (g : Guest (n+1)) (xs : Bits) :
    Represents g 0 (load xs) (initial g xs) := by
  have block := locateRow g 0
  rw [offset_zero] at block
  obtain ⟨l,r,h,e⟩ := block
  obtain rfl : l=[] := List.length_eq_zero_iff.mp e
  unfold Represents initial
  rw [offset_zero,h]
  exact ⟨[],_,_,0,0,rfl,rfl,rfl⟩

end DepthS.Interpreter
