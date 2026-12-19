import Downward
import StreamLamps

/-! A three-state parser. The input is the sequence of lamps at the
successively selected calls. Every token of the accepted frame must
actually be present, including its final blank. -/
namespace Live.Reader
open TwoScans TwoScans.Term TwoScans.Automata Live.Stream Live.Downward

inductive Mode where
  | wait | lead | bits
  deriving DecidableEq

instance : FinStates Mode := ⟨[.wait,.lead,.bits],by intro i; cases i <;> simp⟩

abbrev Word := List Bool
variable (P : Type) [FinStates P] [DecidableEq P]
variable (t : Term) (w : Word)

def data (w : Word) : List Token := w.map Token.bit ++ [.stop]
def spec : Mode → Term → Word → Prop
  | .wait,t,w => reports P t w.reverse
  | .lead,t,w => Matches (traceAt P t) (.bit true :: data w)
  | .bits,t,w => Matches (traceAt P t) (data w)

theorem lamp_table : Local (lamp P) := by
  suffices h : ∀ l : List (Label P), Local (fun t => (l.find? (lit P t)).map display) from h _
  intro l
  induction l with
  | nil => exact Local.const none
  | cons k ks ih =>
    have a : Local (fun t => lit P t k) := by
      unfold lit alarmPath
      exact Local.test (path_ok _ _).1
    have b := (a.pair ih).map (fun z => if z.1 then some (display k) else z.2)
    convert b using 1
    funext u
    cases e : lit P u k <;> simp [e]

private theorem front (a : Token) (v : List Token) :
    Matches (traceAt P t) (a::v) ↔
      lamp P t = some a ∧ Matches (fun i => traceAt P t (i+1)) v := by
  constructor
  · intro h
    exact ⟨h 0 a rfl,fun i b e => h (i+1) b e⟩
  · rintro ⟨h,k⟩ (_|i) b e
    · cases e; exact h
    · exact k i b e

private theorem shift (q : Sel) (l : Term → Option Token) (t : Term)
    (v : List Token) (ne : v ≠ []) :
    Matches (fun i => (iter q (i+1) t).bind l) v ↔
      ∃ u, q t = some u ∧ Matches (fun i => (iter q i u).bind l) v := by
  cases h : q t with
  | none =>
    rcases v with _|⟨b,v⟩
    · contradiction
    have no : ¬ Matches (fun i => (iter q (i+1) t).bind l) (b::v) := by
      intro k
      have j := k 0 b rfl
      simp [iter_first,h] at j
    simp [no]
  | some u =>
    have eq : (fun i => (iter q (i+1) t).bind l) = fun i => (iter q i u).bind l := by
      funext i; simp [iter_first,h]
    simp [eq]

private theorem pass (a : Token) (v : List Token) (ne : v ≠ []) :
    Matches (traceAt P t) (a::v) ↔
      lamp P t = some a ∧ ∃ u, follow P t = some u ∧ Matches (traceAt P u) v := by
  rw [front]
  exact and_congr_right' (shift (follow P) (lamp P) t v ne)

theorem wait_iff :
    spec P .wait t w ↔
      (lamp P t = some .go ∧ ∃ u, follow P t = some u ∧ spec P .wait u w) ∨
      (lamp P t = some .start ∧ ∃ u, follow P t = some u ∧ spec P .lead u w) := by
  have eq : frame w.reverse = .start :: .bit true :: data w := by simp [frame,data]
  constructor
  · rintro ⟨_|i,h⟩
    · rw [eq] at h; exact .inr ((pass _ _ _ _ (by simp)).mp h)
    · rw [List.replicate_succ,List.cons_append] at h
      obtain ⟨g,u,j,k⟩ := (pass _ _ _ _ (by simp [frame])).mp h
      exact .inl ⟨g,u,j,i,k⟩
  · rintro (⟨h,u,j,i,k⟩|⟨h,u,j,k⟩)
    · refine ⟨i+1,?_⟩
      rw [List.replicate_succ,List.cons_append,pass _ _ _ _ (by simp [frame])]
      exact ⟨h,u,j,k⟩
    · refine ⟨0,?_⟩
      rw [eq]
      exact (pass _ _ _ _ (by simp)).mpr ⟨h,u,j,k⟩

theorem lead_iff : spec P .lead t w ↔
    lamp P t = some (.bit true) ∧ ∃ u, follow P t = some u ∧ spec P .bits u w :=
  pass _ _ _ _ (by simp [data])

theorem empty_iff : spec P .bits t [] ↔ lamp P t = some .stop := by
  rw [spec,show data [] = [.stop] from rfl,front]
  simp [Matches]

theorem bit_iff (b : Bool) : spec P .bits t (b::w) ↔
    lamp P t = some (.bit b) ∧ ∃ u, follow P t = some u ∧ spec P .bits u w :=
  pass P t (.bit b) (data w) (by simp [data])

end Live.Reader
