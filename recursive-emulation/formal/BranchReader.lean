import WordRegular
import BranchLive

/-!
The three-state frame reader, parameterized by any finite-state descent
and local token map. The command language and the transducer are the
same as in WordCompiler. We use its existing tables 'parse' and 'send'.
-/
namespace Live.Branch.OneRoute
open TwoScans TwoScans.Term TwoScans.Automata Live.Downward
open Live.Reader
open Live.Stream (Token Matches frame)

def nextPort (n m : Nat) := choose n m false

theorem finite_choice (n m : Nat) : Walk (nextPort n m) :=
  Walk.seq (Walk.seq (Walk.step _) (Walk.seq walk_seek
    (Walk.seq (Downward.router_ok _ _ _) (Downward.router_ok _ _ _)))) (Walk.seq (Walk.step _)
    (Walk.seq (Walk.seq (Walk.step _) (Walk.seq (Walk.step _) (Walk.seq (Walk.step _) (Walk.step _))))
      walk_continue))

variable (go : Sel) (port : Term → Option Token)
variable (t : Term) (w : Word)

def trace (t : Term) (i : Nat) := (iter go i t).bind port

def accepted (t : Term) (y : Word) : Prop :=
  ∃ i : Nat, Matches (trace go port t) (List.replicate i Token.go ++ frame y)

def spec : Mode → Term → Word → Prop
  | .wait,t,w => accepted go port t w.reverse
  | .lead,t,w => Matches (trace go port t) (.bit true :: data w)
  | .bits,t,w => Matches (trace go port t) (data w)

private theorem front (a : Token) (v : List Token) :
    Matches (trace go port t) (a::v) ↔
      port t = some a ∧ Matches (fun i => trace go port t (i+1)) v := by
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
    Matches (trace go port t) (a::v) ↔
      port t = some a ∧ ∃ u, go t = some u ∧ Matches (trace go port u) v := by
  rw [front]
  exact and_congr_right' (shift go port t v ne)

theorem wait_iff :
    spec go port .wait t w ↔
      (port t = some .go ∧ ∃ u, go t = some u ∧ spec go port .wait u w) ∨
      (port t = some .start ∧ ∃ u, go t = some u ∧ spec go port .lead u w) := by
  have eq : frame w.reverse = .start :: .bit true :: data w := by simp [frame,data]
  constructor
  · rintro ⟨_|i,h⟩
    · rw [eq] at h; exact .inr ((pass _ _ _ _ _ (by simp)).mp h)
    · rw [List.replicate_succ,List.cons_append] at h
      obtain ⟨g,u,j,k⟩ := (pass _ _ _ _ _ (by simp [frame])).mp h
      exact .inl ⟨g,u,j,i,k⟩
  · rintro (⟨h,u,j,i,k⟩|⟨h,u,j,k⟩)
    · refine ⟨i+1,?_⟩
      rw [List.replicate_succ,List.cons_append,pass _ _ _ _ _ (by simp [frame])]
      exact ⟨h,u,j,k⟩
    · refine ⟨0,?_⟩
      rw [eq]
      exact (pass _ _ _ _ _ (by simp)).mpr ⟨h,u,j,k⟩

theorem lead_iff : spec go port .lead t w ↔
    port t = some (.bit true) ∧ ∃ u, go t = some u ∧ spec go port .bits u w :=
  pass _ _ _ _ _ (by simp [data])

theorem empty_iff : spec go port .bits t [] ↔ port t = some .stop := by
  rw [spec,show data [] = [.stop] from rfl,front]
  simp [Matches]

theorem bit_iff (b : Bool) : spec go port .bits t (b::w) ↔
    port t = some (.bit b) ∧ ∃ u, go t = some u ∧ spec go port .bits u w :=
  pass go port t (.bit b) (data w) (by simp [data])


variable {L : List Sel}
def meaning : Ix L → Term → Word → Prop
  | (m,none),t,w => spec go port m t w
  | (m,some p),t,w => ∃ u, p.val t = some u ∧ spec go port m u w

theorem send_iff (m : Mode) (b : Option Bool) (t : Term) (w : Word) (j : Jump)
    (ok : Within L j) :
    Means (meaning go port) t w (Reader.send L m b j) ↔
      ∃ xs, w = push b xs ∧ ∃ u, land t j = some u ∧ spec go port m u xs := by
  classical
  rcases t with _|⟨l,r⟩
  · rcases j with _|⟨d,v⟩ <;> simp [Reader.send,land,Means]
  rcases j with _|⟨d,_|v⟩
  · simp [Reader.send,land,Means]
  · simp [Reader.send,target,Means,meaning,land]
  · simp [Reader.send,target,Means,meaning,land,ok d v rfl]

theorem parse_iff (m : Mode) (t : Term) (w : Word) (j : Jump)
    (ok : Within L j) (e : land t j = go t) :
    spec go port m t w ↔ Means (meaning go port) t w (parse L j m (port t)) := by
  have act (a b) := send_iff go port a b t w j ok
  simp only [e] at act
  cases m with
  | wait =>
    rw [wait_iff]
    rcases h : port t with _|(_|_|b|_|_) <;> simp only [parse,act] <;> simp [push,Means]
  | lead =>
    rw [lead_iff]
    rcases h : port t with _|(_|_|(_|_)|_|_) <;> simp only [parse,act] <;> simp [push,Means]
  | bits =>
    cases w with
    | nil =>
      rw [empty_iff]
      rcases h : port t with _|(_|_|b|_|_) <;> simp only [parse,act] <;> simp [push,Means]
    | cons x w =>
      rw [bit_iff]
      rcases h : port t with _|(_|_|b|_|_) <;> simp only [parse,act] <;> simp [push,Means,eq_comm]

theorem commands (loc : Local port) (init : One L go) (closed : ∀ p ∈ L, One L p) (i : Ix L) :
    ∃ c : Term → Cmd (Ix L), Local c ∧
      ∀ t w, meaning go port i t w ↔ Means (meaning go port) t w (c t) := by
  rcases i with ⟨m,_|p⟩
  · obtain ⟨j,l,h,e⟩ := init
    exact ⟨_,(l.pair loc).map (fun z => parse L z.1 m z.2),
      fun t w => parse_iff go port m t w _ (h t) (e t)⟩
  · obtain ⟨j,l,h,e⟩ := closed p.val p.property
    refine ⟨_,l.map (Reader.send L m none),?_⟩
    intro t w
    simp only [meaning,send_iff go port m none t w _ (h t),e,push,exists_eq_left']

theorem compile (walk : Walk go) (loc : Local port) :
    ∃ (I Q : Type) (_ : FinStates I) (_ : FinStates Q) (m : Machine I Q),
      ∀ t y, (m.run t).1 = some y ↔ accepted go port t y := by
  classical
  obtain ⟨_,L,initial,closed⟩ := walk
  let : FinStates {p : Sel // p ∈ L} :=
    ⟨L.attach,fun p => List.mem_attach _ p⟩
  choose c localc eq using commands go port loc (closed _ initial) closed
  obtain ⟨Q,u,a,o,e⟩ := Reader.simultaneous c localc
  let m : Machine (Ix L) Q := ⟨a,o,(.wait,none)⟩
  have ex (i : Ix L) (t : Term) (w : Word) :
      meaning go port i t w ↔ Means (meaning go port) t w (m.table i (m.label.run t)) := by
    change _ ↔ Means _ _ _ (o i (a.run t))
    rw [e,eq]
  refine ⟨Ix L,Q,inferInstance,u,m,?_⟩
  intro t y
  have ok (w) : (scan m.table (mark m.label t).1 m.initial).1 = some w ↔
      accepted go port t w.reverse := scan_correct m (meaning go port) ex t m.initial w
  simp only [Machine.run,Option.map_eq_some_iff,ok]
  constructor
  · rintro ⟨w,h,rfl⟩; exact h
  · intro h; exact ⟨y.reverse,by simpa using h,List.reverse_reverse _⟩

end Live.Branch.OneRoute
