import BranchReader
import DepthRawDeterministic
import StreamTheorem

/-!
Duplicate one deterministic transition table into both arms of the
branching compiler. Read the all-false arm, using only physical output
ports. No tape reconstruction and no tree of configurations is needed.
-/
namespace Live.Branch.OneRoute
open TwoScans TwoScans.Automata DirectMemory DirectTerminal DirectOutput
open MultiwayObstruction (Reach)
open DirectCertified (symbols)
open Live.Stream (observed lamp lit Token Matches frame ideal)
open Live.Reader (Word)
open Raw.Uniform.Deterministic (Rounds overtake repeated)
open MultiwayChain (full)

variable {P : Type} [FinStates P] [DecidableEq P]
variable (δ : Physical P → UniversalPost.Cell → Instruction (Physical P) UniversalPost.Cell)
  (x : SourceTape P)

def book := memory (symbols P) (fun _ => δ) default

def root := seed (symbols P) (fun _ => δ) default x

def descend (P : Type) [FinStates P] [DecidableEq P] : Sel :=
  nextPort (symbols P).items.length (width (symbols P))

def reports (P : Type) [FinStates P] [DecidableEq P] :=
  accepted (descend P) (lamp P)

theorem read_by_machine (P : Type) [FinStates P] [DecidableEq P] :
    ∃ (I Q : Type) (_ : FinStates I) (_ : FinStates Q) (m : Reader.Machine I Q),
      ∀ t y, (m.run t).1=some y ↔ reports P t y :=
  compile _ _ (finite_choice ..) (Reader.lamp_table P)

variable {t u : Term}

omit [FinStates P] [DecidableEq P] in
theorem follows (w : List Bool) :
    follow (fun _ => δ) default x w = clock (tick δ default) w.length x := by
  induction w generalizing x with
  | nil => rfl
  | cons _ w ih => exact ih _

/-- Each iterated selector addresses a genuine descendant of the
corresponding source call, with all earlier and later activity allowed. -/
theorem linked (i : Nat) :
    ∃ h : Heap (Physical P) UniversalPost.Cell,
      h.Represents (clock (tick δ default) i x) ∧
      LateLink (root δ x) (iter (descend P) i) ((book δ).call h) := by
  have eq : walk (symbols P).items.length (width (symbols P)) (List.replicate i false) =
      iter (descend P) i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      funext a
      rw [List.replicate_succ,walk,ih,iter_first]
      rfl
  obtain ⟨h,r,l⟩ := chain (symbols P) (fun _ => δ) default (Heap.represents_initial x)
    (List.replicate i false)
  rw [eq] at l
  rw [follows,List.length_replicate] at r
  exact ⟨h,r,l⟩

omit [FinStates P] [DecidableEq P] in
theorem tagged {h : Heap (Physical P) UniversalPost.Cell} {c : SourceTape P}
    (rk : h.Represents c) : Stream.display h.opposite.tag=observed c := by
  obtain ⟨hm,_,_,ho⟩ := rk
  simp only [Stream.display,Desc.tag,hm,observed,←ho,Desc.top_contents]

abbrev tokenAt (P : Type) [FinStates P] [DecidableEq P] :=
  trace (descend P) (lamp P)

theorem lamp_iff {t : Term} (h : Heap (Physical P) UniversalPost.Cell)
    (r : Reach ((book δ).call h) t) (b : Token) :
    lamp P t = some b ↔ lit P t h.opposite.tag = true ∧ Stream.display h.opposite.tag = b := by
  have correct {k : Stream.Label P} (kLit : lit P t k = true) : k = h.opposite.tag := by
    by_contra miss
    have d := alarm_off (book δ) h miss r
    change route (alarmPath ((symbols P).items.idxOf k)) t = none at d
    simp [lit,d] at kLit
  unfold lamp
  cases e : (symbols P).items.find? (lit P t) with
  | none =>
    have hn := List.find?_eq_none.mp e _ ((symbols P).cover h.opposite.tag)
    simp [hn]
  | some k =>
    have hl := List.find?_some e
    have hk := correct hl
    subst k
    simp [hl]

theorem at_sound (r : Reach (root δ x) t) {i : Nat} {b : Token}
    (hit : tokenAt P t i = some b) :
    ideal δ x i = some b ∧ ∀ u, Reach t u → tokenAt P u i = some b := by
  obtain ⟨v,hv,ans⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨h,rk,link⟩ := linked δ x i
  have rv := link.sound r hv
  obtain ⟨on,eq⟩ := (lamp_iff δ h rv b).mp ans
  refine ⟨congrArg some ((tagged rk).symm.trans eq),?_⟩
  intro u ru
  obtain ⟨w,hw,rw⟩ := link.stable r ru hv
  obtain ⟨_,gate⟩ := Option.isSome_iff_exists.mp on
  obtain ⟨z,hz,_⟩ := (alarm_on (book δ) h).stable rv rw gate
  exact Option.bind_eq_some_iff.mpr ⟨w,hw,
    (lamp_iff δ h (link.sound (r.trans ru) hw) b).mpr
      ⟨Option.isSome_iff_exists.mpr ⟨z,hz⟩,eq⟩⟩

theorem at_sweep (s : Shield.Sweep) (i : Nat) :
    ∃ n, ∀ k, tokenAt P (s.atTime (n+k) (root δ x)) i = ideal δ x i := by
  obtain ⟨h,rk,link⟩ := linked δ x i
  obtain ⟨n,l,hit⟩ := (link.comp (alarm_on (book δ) h).late).transfer s
  refine ⟨n,fun k => ?_⟩
  obtain ⟨v,hv,lit⟩ := Option.bind_eq_some_iff.mp (hit k)
  exact Option.bind_eq_some_iff.mpr ⟨v,hv,
    (lamp_iff δ h (link.sound (s.later _ _) hv) _).mpr
      ⟨Option.isSome_iff_exists.mpr ⟨_,lit⟩,tagged rk⟩⟩

theorem matches_sound (r : Reach (root δ x) t) {w : List Token}
    (m : Matches (tokenAt P t) w) :
    Matches (ideal δ x) w ∧ ∀ u, Reach t u → Matches (tokenAt P u) w :=
  ⟨fun i b e => (at_sound δ x r (m i b e)).1,
   fun u ru i b e => (at_sound δ x r (m i b e)).2 u ru⟩

theorem matches_sweep (s : Shield.Sweep) {w : List Token} (m : Matches (ideal δ x) w) :
    ∃ n, ∀ k, Matches (tokenAt P (s.atTime (n+k) (root δ x))) w := by
  have uniform (d : Nat) :
      ∃ n, ∀ k, ∀ i < d, tokenAt P (s.atTime (n+k) (root δ x)) i =
        ideal δ x i := by
    induction d with
    | zero => exact ⟨0,fun _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ d ih =>
      obtain ⟨n,hn⟩ := ih
      obtain ⟨l,hl⟩ := at_sweep δ x s d
      refine ⟨n+l,fun k i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt|rfl
      · rw [Nat.add_assoc]
        exact hn _ i lt
      · rw [Nat.add_comm n l,Nat.add_assoc]
        exact hl _
  obtain ⟨n,hn⟩ := uniform w.length
  refine ⟨n,fun k i b e => ?_⟩
  have ilt : i < w.length := by
    by_contra! h
    rw [List.getElem?_eq_none h] at e
    contradiction
  exact (hn k i ilt).trans (m i b e)

theorem safe (r : Reach (root δ x) t) {y : Word} (h : reports P t y) :
    Stream.complete y (ideal δ x) ∧ ∀ u, Reach t u → reports P u y := by
  obtain ⟨i,m⟩ := h
  obtain ⟨a,b⟩ := matches_sound δ x r m
  exact ⟨⟨i,a⟩,fun u e => ⟨i,b u e⟩⟩

theorem sweeps (s : Shield.Sweep) {y : Word} (h : Stream.complete y (ideal δ x)) :
    ∃ n, ∀ k, reports P (s.atTime (n+k) (root δ x)) y := by
  obtain ⟨i,m⟩ := h
  obtain ⟨n,d⟩ := matches_sweep δ x s m
  exact ⟨n,fun k => ⟨i,d k⟩⟩

theorem fair {g : Nat → Term} (r : Reach (root δ x) t) (p : Rounds t g)
    (f : Shield.DevelopmentFair g) {y : Word} (h : Stream.complete y (ideal δ x)) :
    ∃ n, ∀ j≥n, reports P (g j) y := by
  obtain ⟨n,h⟩ := sweeps δ x Shield.inner h
  have d := Shield.inner.later (n+0) (root δ x)
  obtain ⟨l,e⟩ := overtake r p f d
  exact ⟨l,fun j le => (safe δ x d (h 0)).2 _ (e j le)⟩

end Live.Branch.OneRoute
