import ShieldStep
namespace Shield
open TwoScans TwoScans.Term TwoScans.Frames DirectS
open MultiwayObstruction (Reach)
open DirectMemory MultiwayFork
local infixl:70 " ⋄ " => Term.app
open MultiwayProduct (SetOfWords History)
open DirectMemory.Compiled (Key marker resultTag directory address)
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

private theorem szpair (a b : Term) : size (pair a b) = 1 + size a + size b := rfl
private theorem szcell (a : Term) : size (cellG a) = 1 + (1 + size cap) + (1 + size a) := rfl
private theorem szdesc (k a : Term) :
    size (descG k a) = 1 + (1 + size lock + (1 + size k)) + size a := rfl

theorem initial_size (e : Book Q Γ) (m : Mark Q) (xs : List Γ) :
    let b := 7 + size lock + size cap + e.tags.items.length + size e.lib
    size (e.enc (Desc.initial m xs)) ≤ b * (xs.length+1) + size e.zero := by
  induction xs with
  | nil =>
    have hk := Compiled.marker_bound e.tags (Desc.baseEmpty m).tag
    simp only [Desc.initial, Book.enc, szdesc, szpair, szcell, List.length_nil, Nat.zero_add, Nat.mul_one]
    omega
  | cons x xs ih =>
    have hk := Compiled.marker_bound e.tags (Desc.base m x (Desc.initial m xs)).tag
    simp only [Desc.initial, Book.enc, szdesc, szpair, szcell, List.length_cons, Nat.mul_succ]
    dsimp only at ih
    rw [Nat.mul_succ] at ih
    omega

theorem linear_size (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ) :
    ∃ a b, ∀ t : Tape Q Γ, size (input tags δ blank t) ≤
      a + b*(t.focus.length + t.opposite.length) := by
  let e := book tags δ blank
  let b := 7 + size lock + size cap + e.tags.items.length + size e.lib
  refine ⟨6 + 2*size cap + 2*b + 2*size e.zero,b,?_⟩
  intro t
  have one := initial_size e t.control t.focus
  have two := initial_size e t.control t.opposite
  change size (cellG (e.enc (Desc.initial t.control t.focus)) ⋄
      cellG (e.enc (Desc.initial t.control t.opposite))) ≤ _
  simp only [size,szcell,Nat.mul_add]
  change size _ ≤ b*(t.focus.length+1)+size e.zero at one
  change size _ ≤ b*(t.opposite.length+1)+size e.zero at two
  rw [Nat.mul_succ] at one two
  omega

theorem address_bound {α : Type} [DecidableEq α] (k : α) (ks : List α) :
    (address k ks).length ≤ ks.length := by
  induction ks with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    simp only [address, List.length_cons]
    split <;> simp [ih]

def width (tags : Tags Q Γ) := (tags.prod tags).items.length + 4

theorem branch_bound (tags : Tags Q Γ) (a : Key Q Γ) :
    (branch tags a).1.length ≤ width tags := by
  simp only [branch,width,List.length_append]
  exact Nat.add_le_add_right (address_bound _ _) _

omit [DecidableEq Q] [DecidableEq Γ] in
theorem mode_bound (tags : Tags Q Γ) (op : Op Q Γ) (k : Desc.Tag Q Γ) :
    (afterTag op k).1.length ≤ width tags := by
  cases op <;> cases hk : k.k <;> simp [afterTag,hk,width] <;> split <;> simp
end Shield
