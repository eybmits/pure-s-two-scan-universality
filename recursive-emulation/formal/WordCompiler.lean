import FiniteReader
namespace Live.Reader
open TwoScans TwoScans.Term TwoScans.Automata Live.Downward Live.Stream
abbrev Ix (L : List Sel) := Mode × Option {p : Sel // p ∈ L}

variable {L : List Sel} (P : Type) [FinStates P] [DecidableEq P]
def meaning : Ix L → Term → Word → Prop
  | (m,none),t,w => spec P m t w
  | (m,some p),t,w => ∃ u, p.val t = some u ∧ spec P m u w

noncomputable def target (L : List Sel) (v : Option Sel) : Option {p : Sel // p ∈ L} := by
  classical
  exact v.bind (fun p => if h : p ∈ L then some ⟨p,h⟩ else none)

noncomputable def send (L : List Sel) (m : Mode) (b : Option Bool) : Jump → Cmd (Ix L)
  | none => .fail
  | some (d,v) => .move d (m,target L v) b

theorem send_iff (m : Mode) (b : Option Bool) (t : Term) (w : Word) (j : Jump)
    (ok : Within L j) :
    Means (meaning P) t w (send L m b j) ↔
      ∃ xs, w = push b xs ∧ ∃ u, land t j = some u ∧ spec P m u xs := by
  classical
  rcases t with _|⟨l,r⟩
  · rcases j with _|⟨d,v⟩ <;> simp [send,land,Means]
  rcases j with _|⟨d,_|v⟩
  · simp [send,land,Means]
  · simp [send,target,Means,meaning,land]
  · simp [send,target,Means,meaning,land,ok d v rfl]

noncomputable def parse (L : List Sel) (j : Jump) : Mode → Option Token → Cmd (Ix L)
  | .wait,some .go => send L .wait none j
  | .wait,some .start => send L .lead none j
  | .lead,some (.bit true) => send L .bits none j
  | .bits,some .stop => .stop
  | .bits,some (.bit b) => send L .bits (some b) j
  | _,_ => .fail

theorem parse_iff (m : Mode) (t : Term) (w : Word) (j : Jump)
    (ok : Within L j) (e : land t j = follow P t) :
    spec P m t w ↔ Means (meaning P) t w (parse L j m (lamp P t)) := by
  have act (a b) := send_iff P a b t w j ok
  simp only [e] at act
  cases m with
  | wait =>
    rw [wait_iff]
    rcases h : lamp P t with _|(_|_|b|_|_) <;> simp only [parse,act] <;> simp [push,Means]
  | lead =>
    rw [lead_iff]
    rcases h : lamp P t with _|(_|_|(_|_)|_|_) <;> simp only [parse,act] <;> simp [push,Means]
  | bits =>
    cases w with
    | nil =>
      rw [empty_iff]
      rcases h : lamp P t with _|(_|_|b|_|_) <;> simp only [parse,act] <;> simp [push,Means]
    | cons x w =>
      rw [bit_iff]
      rcases h : lamp P t with _|(_|_|b|_|_) <;> simp only [parse,act] <;> simp [push,Means,eq_comm]

theorem commands (init : One L (follow P)) (closed : ∀ p ∈ L, One L p) (i : Ix L) :
    ∃ c : Term → Cmd (Ix L), Local c ∧
      ∀ t w, meaning P i t w ↔ Means (meaning P) t w (c t) := by
  rcases i with ⟨m,_|p⟩
  · obtain ⟨j,l,h,e⟩ := init
    exact ⟨_,(l.pair (lamp_table P)).map (fun z => parse L z.1 m z.2),
      fun t w => parse_iff P m t w _ (h t) (e t)⟩
  · obtain ⟨j,l,h,e⟩ := closed p.val p.property
    refine ⟨_,l.map (send L m none),?_⟩
    intro t w
    simp only [meaning,send_iff P m none t w _ (h t),e,push,exists_eq_left']

theorem compile :
    ∃ (I Q : Type) (_ : FinStates I) (_ : FinStates Q) (m : Machine I Q),
      ∀ t y, (m.run t).1 = some y ↔ reports P t y := by
  classical
  have walk : Walk (follow P) := walk_successor _ _
  obtain ⟨_,L,initial,closed⟩ := walk
  let : FinStates {p : Sel // p ∈ L} :=
    ⟨L.attach,fun p => List.mem_attach _ p⟩
  choose c localc eq using commands P (closed _ initial) closed
  obtain ⟨Q,u,a,o,e⟩ := simultaneous c localc
  let m : Machine (Ix L) Q := ⟨a,o,(.wait,none)⟩
  have ex (i : Ix L) (t : Term) (w : Word) :
      meaning P i t w ↔ Means (meaning P) t w (m.table i (m.label.run t)) := by
    change _ ↔ Means _ _ _ (o i (a.run t))
    rw [e,eq]
  refine ⟨Ix L,Q,inferInstance,u,m,?_⟩
  intro t y
  have ok (w) : (scan m.table (mark m.label t).1 m.initial).1 = some w ↔
      reports P t w.reverse := scan_correct m (meaning P) ex t m.initial w
  simp only [Machine.run,Option.map_eq_some_iff,ok]
  constructor
  · rintro ⟨w,h,rfl⟩; exact h
  · intro h; exact ⟨y.reverse,by simpa using h,List.reverse_reverse _⟩
end Live.Reader
