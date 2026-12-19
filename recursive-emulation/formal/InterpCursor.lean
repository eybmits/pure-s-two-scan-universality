import InterpReturn

/-! A record cursor commutes with crossing out a transfer field, even when
the cursor visits the very record that contains the field. -/
namespace DepthS.Interpreter
open DirectMemory
open DirectTerminal (clock clock_succ)
open Live.Stream (Token)

def dots (w : W) := w.count .dot

def pin : Nat → W → W
  | _,[] => []
  | i,a::w =>
    if a = .dot then
      match i with
      | 0 => .cursor::w
      | j+1 => .dot::pin j w
    else a::pin i w

def clear (x : Sym) (w : W) : Prop := x ∉ w

@[simp] theorem clear_append {x u v} : clear x (u++v) ↔ clear x u ∧ clear x v := by
  simp [clear]

@[simp] theorem clear_cons {x a v} : clear x (a::v) ↔ x≠a ∧ clear x v := by
  simp [clear]

theorem dots_append (u v) : dots (u++v) = dots u + dots v := by simp [dots]

theorem dots_cons (a : Sym) (w : W) :
    dots (a::w) = if a = .dot then dots w + 1 else dots w := by
  by_cases e : a = .dot <;> simp [dots,e]

theorem pin_prefix (u v : W) (i : Nat) :
    pin (dots u+i) (u++v) = u ++ pin i v := by
  induction u generalizing i with
  | nil => simp [dots]
  | cons a u ih =>
    rw [dots_cons,List.cons_append,pin.eq_def]
    by_cases h : a = .dot
    · subst a
      rw [show (if Sym.dot = Sym.dot then dots u + 1 else dots u) + i = (dots u+i)+1 from
        by simp; omega]
      simp [ih]
    · simp [h,ih]

theorem pin_before {u : W} {i} (h : i < dots u) (v) : pin i (u++v) = pin i u ++ v := by
  induction u generalizing i with
  | nil => simp [dots] at h
  | cons a u ih =>
    rw [dots_cons] at h
    by_cases ha : a = .dot
    · subst a
      cases i with
      | zero => simp [pin]
      | succ i =>
        have k : i < dots u := by simpa using h
        simp [pin,ih k]
    · simp [ha] at h
      simp [pin,ha,ih h]

theorem pin_at (u v : W) : pin (dots u) (u ++ .dot::v) = u ++ .cursor::v := by
  simpa [pin] using pin_prefix u (.dot::v) 0

theorem clear_pin {a : Sym} (e : a≠.cursor) {u : W} (h : clear a u) (i) :
    clear a (pin i u) := by
  induction u generalizing i with
  | nil => simp [pin,clear]
  | cons b u ih =>
    obtain ⟨hb,hu⟩ := clear_cons.mp h
    by_cases j : b=.dot
    · subst b; cases i <;> simp [pin,hb,hu,e,ih hu]
    · simp [pin,j,hb,ih hu]

theorem locate (w : W) (i : Nat) (k : i < dots w) :
    ∃ a b, w=a++ .dot::b ∧ dots a=i := by
  induction w generalizing i with
  | nil => simp [dots] at k
  | cons c w ih =>
    rw [dots_cons] at k
    by_cases e : c=.dot
    · subst c
      cases i with
      | zero => exact ⟨[],_,rfl,rfl⟩
      | succ i =>
        obtain ⟨a,b,rfl,h⟩ := ih i (by simpa using k)
        exact ⟨.dot::a,b,rfl,by rw [dots_cons,h]; simp⟩
    · obtain ⟨a,b,rfl,h⟩ := ih i (by simpa [e] using k)
      exact ⟨c::a,b,rfl,by rw [dots_cons,h]; simp [e]⟩

theorem adjacent (w : W) (i : Nat) (k : i+1 < dots w) :
    ∃ a b c, w=a ++ .dot::(b ++ .dot::c) ∧ dots a=i ∧ dots b=0 := by
  obtain ⟨a,r,rfl,h⟩ := locate w i (by omega)
  rw [dots_append,dots_cons,h] at k
  obtain ⟨b,c,rfl,j⟩ := locate r 0 (by simp at k; omega)
  exact ⟨a,b,c,rfl,h,j⟩

theorem no_dots {w} (k : dots w=0) : clear .dot w := by
  exact List.count_eq_zero.mp k

def endsField (w : W) : Prop :=
  ∃ a r, w=a::r ∧ (a=Sym.endMark ∨ a=.next ∨ a=.bar ∨ a=.dot ∨ a=.cursor ∨ a=.fence)

theorem endsField.pin {w : W} (e : endsField w) (i : Nat) : endsField (Interpreter.pin i w) := by
  obtain ⟨a,r,rfl,h⟩ := e
  by_cases q : a=.dot
  · subst a; cases i <;> simp [Interpreter.pin,endsField]
  · simp only [Interpreter.pin,q,↓reduceIte]
    exact ⟨_,_,rfl,h⟩

theorem field_pin (i : Nat) (u v : W) (h : clear .mark u) (j : endsField v) :
    ∃ l r, clear .mark l ∧ endsField r ∧
      ∀ w : W, dots w = 0 → pin i (u++w++v)=l++w++r := by
  by_cases e : i < dots u
  · refine ⟨pin i u,v,clear_pin (by decide) h _,j,fun w _ => ?_⟩
    rw [List.append_assoc,pin_before e,List.append_assoc]
  · let d := i - dots u
    refine ⟨u,pin d v,h,j.pin _,fun w hw => ?_⟩
    have a : i=dots (u++w)+d := by rw [dots_append,hw]; unfold d; omega
    rw [a,pin_prefix]

end DepthS.Interpreter
