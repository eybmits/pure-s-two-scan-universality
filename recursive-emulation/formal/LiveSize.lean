import LiveStore

/-! Initial term length counted in S leaves. The constants include both
gate strips, the eight structural/output lamps, and the stored library.
The bounds are uniform over all input symbols and starting states. -/
namespace Live
open TwoScans TwoScans.Term DirectS
open DirectMemory MultiwayFork
open Shield (cap cellG)
local infixl:70 " ⋄ " => Term.app

private theorem szpair (a b : Term) : size (pair a b) = 1 + size a + size b := rfl
private theorem szcell (a : Term) : size (cellG a) = 14 + size a := by
  change 1 + 12 + (1 + size a) = _
  omega

theorem size_wire (seg : List Bool) (t : Term) :
    size (wire seg t) = 12 * seg.length + size t := by
  induction seg with
  | nil => simp [wire]
  | cons b seg ih =>
    cases b <;> simp only [wire,szpair,ih,List.length_cons,show size cap = 11 by rfl] <;> omega

theorem socket_bound (b : Bool) : size (socket b) ≤ 37 := by
  cases b <;> decide

theorem strip_bound (seg bs : List Bool) :
    size (strip seg bs) ≤ 11 + (38 + 12 * seg.length) * bs.length := by
  induction bs with
  | nil => simp only [strip,List.length_nil,Nat.mul_zero,Nat.add_zero]; exact Nat.le_refl _
  | cons b bs ih =>
    have h := socket_bound b
    simp only [strip,szpair,size_wire,List.length_cons,Nat.mul_succ]
    omega

variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

theorem head_bound (tags : Tags Q Γ) (k : Desc.Tag Q Γ) (z : Bool) :
    size (head tags k z) ≤ 341 + 209 * tags.items.length := by
  have v := strip_bound segV (mask tags k)
  have u := strip_bound segU (mask tags k)
  have w := strip_bound [] (lamps k z)
  have mk := Compiled.marker_bound tags k
  rw [show (mask tags k).length = tags.items.length by simp [mask]] at v u
  rw [show segV.length = 3 by rfl] at v
  rw [show segU.length = 8 by rfl] at u
  rw [show (lamps k z).length = 8 by rfl,List.length_nil] at w
  simp only [head,szpair,size]
  omega

/-- A bound for the extra cost of a single input cell. -/
def cellCost (e : Store Q Γ) := 357 + 209 * e.tags.items.length + size e.lib

theorem initial_size (e : Store Q Γ) (m : Mark Q) (xs : List Γ) :
    size (e.enc (Desc.initial m xs)) ≤ cellCost e * (xs.length+1) + size e.zero := by
  induction xs with
  | nil =>
    have hk := head_bound e.tags (Desc.baseEmpty m).tag false
    simp only [Desc.initial,Store.enc,szpair,szcell,List.length_nil,Nat.zero_add,Nat.mul_one,cellCost]
    omega
  | cons x xs ih =>
    have hk := head_bound e.tags (Desc.base m x (Desc.initial m xs)).tag false
    simp only [Desc.initial,Store.enc,szpair,szcell,List.length_cons]
    rw [Nat.mul_succ]
    have eq : cellCost e = 357 + 209 * e.tags.items.length + size e.lib := rfl
    omega

theorem call_bound (e : Store Q Γ) (t : Tape Q Γ) :
    size (e.call (Heap.initial t)) ≤
      28 + 2 * cellCost e + 2 * size e.zero +
        cellCost e * (t.focus.length + t.opposite.length) := by
  have one := initial_size e t.control t.focus
  have two := initial_size e t.control t.opposite
  change size (cellG (e.enc (Desc.initial t.control t.focus)) ⋄
      cellG (e.enc (Desc.initial t.control t.opposite))) ≤ _
  simp only [size,szcell,Nat.mul_add]
  rw [Nat.mul_succ] at one two
  omega

/-- The only program-dependent quantity here is the literal S size of
the table. The other parameter is the enumeration length, counting repeats. -/
theorem call_explicit (e : Store Q Γ) (t : Tape Q Γ) :
    size (e.call (Heap.initial t)) ≤
      2144 + 1254 * e.tags.items.length + 2 * size e.tab +
      (715 + 418 * e.tags.items.length + size e.tab) *
        (t.focus.length + t.opposite.length) := by
  have z : size e.zero ≤ 343 + 209 * e.tags.items.length := by
    have := head_bound e.tags (Desc.zero : Desc Q Γ).tag false
    simp only [Store.zero,szpair,size]
    omega
  have h : cellCost e ≤ 715 + 418 * e.tags.items.length + size e.tab := by
    simp only [cellCost,Store.lib,szpair,szcell]
    omega
  exact (call_bound e t).trans (Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ h))

theorem linear_size (e : Store Q Γ) :
    ∃ a b, ∀ t : Tape Q Γ, size (e.call (Heap.initial t)) ≤
      a + b * (t.focus.length + t.opposite.length) :=
  ⟨_,_,call_bound e⟩

end Live
