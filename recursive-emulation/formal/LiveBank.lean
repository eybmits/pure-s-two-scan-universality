import LiveBase

namespace Live
open TwoScans TwoScans.Term TwoScans.Frames
open DirectMemory DirectS Shield
open MultiwayObstruction (Reach)
local infixl:70 " ⋄ " => Term.app

variable {α : Type}

/-- The last inert port never returns a value. Its normal lock makes the
empty bank itself admissible as a guarded argument. -/
def bankAux (leaf : α → Term) : List α → Term
  | [] => lock
  | i :: is => pair (leaf i) (bankAux leaf is)

variable [DecidableEq α]

def width (l : Alphabet α) := l.items.dedup.length

def bank (l : Alphabet α) (pad : α → Term → Term) (cmd : α → Term) :=
  bankAux (fun i => pad i (cmd i)) l.items.dedup

omit [DecidableEq α] in
theorem bankAux_nf (leaf : α → Term) (hn : ∀ i, nf (leaf i) = true) (is : List α) :
    nf (bankAux leaf is) = true := by
  induction is <;> simp [bankAux, *]

omit [DecidableEq α] in
theorem bankAux_hot (leaf : α → Term) (hh : ∀ i, Hot (leaf i)) (is : List α) :
    Hot (bankAux leaf is) := by
  cases is with
  | nil => exact hot_lock
  | cons i is => exact hot_pair (hh i) _

theorem bank_nf (l : Alphabet α) (pad : α → Term → Term) (cmd : α → Term)
    (nfpad : ∀ i t, nf t = true → nf (pad i t) = true)
    (hn : ∀ i, nf (cmd i) = true) : nf (bank l pad cmd) = true :=
  bankAux_nf _ (fun i => nfpad i _ (hn i)) _

theorem bank_hot (l : Alphabet α) (pad : α → Term → Term) (cmd : α → Term)
    (hotpad : ∀ i t, Hot t → Hot (pad i t))
    (hh : ∀ i, Hot (cmd i)) : Hot (bank l pad cmd) :=
  bankAux_hot _ (fun i => hotpad i _ (hh i)) _

/-- Every branch uses the very same port. The reader's only parameter
besides that port is a width. It sees no key, alphabet, pad or command. -/
def select : Nat → Sel → Sel
  | 0, _ => fun _ => none
  | n+1, port => fun t =>
      (seqS (step false) port t).orElse (fun _ => seqS (step true) (select n port) t)

variable {a b x : Term} {p q : Sel}

private theorem choose_left (hit : Link a p b) (miss : Block a q) :
    Link a (fun t => (p t).orElse (fun _ => q t)) b := by
  constructor
  · intro t u rt ok
    apply hit.sound rt
    cases e : p t <;> simp [e,miss rt] at ok ⊢
    exact ok
  · intro f
    obtain ⟨i,h⟩ := hit.transfer f
    exact ⟨i,fun k => by simp [h k]⟩

  · apply Stable.agree hit.stable
    intro t rt
    cases h : p t <;> simp [miss rt]

private theorem choose_right (miss : Block a p) (hit : Link a q b) :
    Link a (fun t => (p t).orElse (fun _ => q t)) b := by
  constructor
  · intro t u rt ok
    apply hit.sound rt
    simpa [miss rt] using ok
  · intro f
    obtain ⟨i,h⟩ := hit.transfer f
    exact ⟨i,fun k => by simp [miss (f.later _ _),h k]⟩

  · apply Stable.agree hit.stable
    intro t rt
    simp [miss rt]

omit [DecidableEq α] in
theorem bankAux_block (leaf : α → Term) (hn : ∀ i, nf (leaf i) = true)
    (hh : ∀ i, Hot (leaf i)) (hx : nf x = true) (port : Sel) (is : List α)
    (miss : ∀ i ∈ is, Block (leaf i ⋄ x) port) :
    Block (bankAux leaf is ⋄ x) (select is.length port) := by
  induction is with
  | nil => exact fun _ => rfl
  | cons i is ih =>
    have l : Link (bankAux leaf (i::is) ⋄ x) (step false) (leaf i ⋄ x) :=
      goPair false (hn i) (bankAux_nf _ hn is) hx (hh i)
    have r : Link (bankAux leaf (i::is) ⋄ x) (step true) (bankAux leaf is ⋄ x) :=
      goPair true (hn i) (bankAux_nf _ hn is) hx (hh i)
    intro t rt
    have left := l.block (miss i (by simp)) rt
    have right := r.block (ih (fun j m => miss j (List.mem_cons_of_mem _ m))) rt
    simp [select,left,right]

omit [DecidableEq α] in
theorem bankAux_link (leaf : α → Term) (hn : ∀ i, nf (leaf i) = true)
    (hh : ∀ i, Hot (leaf i)) (hx : nf x = true) (key : α) (port : Sel)
    (hit : Link (leaf key ⋄ x) port b)
    (miss : ∀ i, i ≠ key → Block (leaf i ⋄ x) port)
    (is : List α) (unique : is.Nodup) (mem : key ∈ is) :
    Link (bankAux leaf is ⋄ x) (select is.length port) b := by
  induction is with
  | nil => contradiction
  | cons i is ih =>
    have l : Link (bankAux leaf (i::is) ⋄ x) (step false) (leaf i ⋄ x) :=
      goPair false (hn i) (bankAux_nf _ hn is) hx (hh i)
    have r : Link (bankAux leaf (i::is) ⋄ x) (step true) (bankAux leaf is ⋄ x) :=
      goPair true (hn i) (bankAux_nf _ hn is) hx (hh i)
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    by_cases same : i = key
    · subst i
      have dead : Block (bankAux leaf is ⋄ x) (select is.length port) :=
        bankAux_block leaf hn hh hx port is (fun j m => miss j
        (by intro eq; exact fresh (eq ▸ m)))
      exact choose_left (l.comp hit) (r.block dead)
    · exact choose_right (l.block (miss i same))
        (r.comp (ih tail (List.mem_of_ne_of_mem (Ne.symm same) mem)))

theorem bank_link (l : Alphabet α) (pad : α → Term → Term) (cmd : α → Term)
    (nfpad : ∀ i t, nf t = true → nf (pad i t) = true)
    (hotpad : ∀ i t, Hot t → Hot (pad i t))
    (hn : ∀ i, nf (cmd i) = true) (hh : ∀ i, Hot (cmd i))
    {x : Term} (hx : nf x = true) (key : α) (port : Sel) {b : Term}
    (hit : Link (pad key (cmd key) ⋄ x) port b)
    (miss : ∀ i, i ≠ key → Block (pad i (cmd i) ⋄ x) port) :
    Link (bank l pad cmd ⋄ x) (select (width l) port) b :=
  bankAux_link (fun i => pad i (cmd i)) (fun i => nfpad i _ (hn i))
    (fun i => hotpad i _ (hh i)) hx key port hit miss _ (List.nodup_dedup _)
    (List.mem_dedup.mpr (l.cover key))

theorem bank_block (l : Alphabet α) (pad : α → Term → Term) (cmd : α → Term)
    (nfpad : ∀ i t, nf t = true → nf (pad i t) = true)
    (hotpad : ∀ i t, Hot t → Hot (pad i t))
    (hn : ∀ i, nf (cmd i) = true) (hh : ∀ i, Hot (cmd i))
    {x : Term} (hx : nf x = true) (port : Sel)
    (miss : ∀ i, Block (pad i (cmd i) ⋄ x) port) :
    Block (bank l pad cmd ⋄ x) (select (width l) port) :=
  bankAux_block (fun i => pad i (cmd i)) (fun i => nfpad i _ (hn i))
    (fun i => hotpad i _ (hh i)) hx port _ (fun i _ => miss i)

private theorem bank_descend (side : Bool) (h : Shrink p) : Shrink (seqS (step side) p) := by
  intro t u hit
  obtain ⟨v,e,ok⟩ := Option.bind_eq_some_iff.mp hit
  apply Nat.lt_trans (h ok)
  cases t with
  | s => contradiction
  | app l r =>
    simp only [step] at e
    split at e
    · cases e
      have hl := sizePos l
      have hr := sizePos r
      cases side <;> simp only [Shield.pick, Bool.false_eq_true, ↓reduceIte, size] <;> omega
    · contradiction

/-- A scan that returns an inner subterm in every port also returns an
inner subterm from the entire bank, even for an arbitrary input tree. -/
theorem select_shrink (n : Nat) (port : Sel) (h : Shrink port) :
    Shrink (select n port) := by
  induction n with
  | zero => intro t u hit; contradiction
  | succ n ih =>
    intro t u hit
    simp only [select] at hit
    cases e : seqS (step false) port t with
    | none =>
      rw [e] at hit
      exact bank_descend true ih hit
    | some z =>
      rw [e] at hit
      exact bank_descend false h (show seqS (step false) port t = some u by
        rw [e]; exact hit)

end Live

