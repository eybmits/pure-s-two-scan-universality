import StreamLamps

/-! A finite sequence of fully lit opposite-descriptor ports is stable.
On every admissible sweep each finite sequence of physical outputs is
eventually available on a single tree. -/
namespace Live.Stream
open TwoScans TwoScans.Automata
open DirectMemory DirectTerminal DirectOutput
open MultiwayObstruction (Reach)
open DirectCertified (symbols)

variable {P : Type} [FinStates P] [DecidableEq P]
variable (δ : Physical P → UniversalPost.Cell → Instruction (Physical P) UniversalPost.Cell)
  (x : SourceTape P)

def observed (c : SourceTape P) : Token :=
  emit c.control.state (c.opposite.head?.getD default)

def ideal (i : Nat) : Option Token := some (observed (clock (tick δ default) i x))

omit [FinStates P] [DecidableEq P] in
theorem display_flow (i : Nat) :
    display (flow δ default x i).opposite.tag = observed (clock (tick δ default) i x) := by
  obtain ⟨hm,_,_,ho⟩ := flow_rep δ default x i
  simp only [display,Desc.tag,hm,observed,←ho,Desc.top_contents]

theorem lamp_iff {t : Term} (h : Heap (Physical P) UniversalPost.Cell)
    (r : Reach (node (symbols P) δ default h) t) (b : Token) :
    lamp P t = some b ↔ lit P t h.opposite.tag = true ∧ display h.opposite.tag = b := by
  have correct {k : Label P} (kLit : lit P t k = true) : k = h.opposite.tag := by
    by_contra miss
    have d := alarm_off (store (symbols P) δ default) h miss r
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

variable {t u : Term}
theorem at_sound (r : Reach (input (symbols P) δ default x) t) {i : Nat} {b : Token}
    (hit : traceAt P t i = some b) :
    ideal δ x i = some b ∧ ∀ u, Reach t u → traceAt P u i = some b := by
  obtain ⟨v,hv,ans⟩ := Option.bind_eq_some_iff.mp hit
  let h := flow δ default x i
  have link := LateLink.iter_link
    (configs := fun j => node (symbols P) δ default (flow δ default x j))
    (recursive_step (symbols P) δ default x) i
  have rv := link.sound r hv
  obtain ⟨on,eq⟩ := (lamp_iff δ h rv b).mp ans
  refine ⟨congrArg some ((display_flow δ x i).symm.trans eq),?_⟩
  intro u ru
  obtain ⟨w,hw,rw⟩ := link.stable r ru hv
  obtain ⟨_,gate⟩ := Option.isSome_iff_exists.mp on
  obtain ⟨z,hz,_⟩ := (alarm_on (store (symbols P) δ default) h).stable rv rw gate
  exact Option.bind_eq_some_iff.mpr ⟨w,hw,
    (lamp_iff δ h (link.sound (r.trans ru) hw) b).mpr
      ⟨Option.isSome_iff_exists.mpr ⟨z,hz⟩,eq⟩⟩

theorem at_sweep (s : Shield.Sweep) (i : Nat) :
    ∃ n, ∀ k, traceAt P (s.atTime (n+k) (input (symbols P) δ default x)) i = ideal δ x i := by
  let h := flow δ default x i
  have link := LateLink.iter_link
    (configs := fun j => node (symbols P) δ default (flow δ default x j))
    (recursive_step (symbols P) δ default x) i
  obtain ⟨n,l,hit⟩ := (link.comp (alarm_on (store (symbols P) δ default) h).late).transfer s
  refine ⟨n,fun k => ?_⟩
  obtain ⟨v,hv,lit⟩ := Option.bind_eq_some_iff.mp (hit k)
  exact Option.bind_eq_some_iff.mpr ⟨v,hv,
    (lamp_iff δ h (link.sound (s.later _ _) hv) _).mpr
      ⟨Option.isSome_iff_exists.mpr ⟨_,lit⟩,display_flow δ x i⟩⟩

theorem matches_sound (r : Reach (input (symbols P) δ default x) t) {w : List Token}
    (m : Matches (traceAt P t) w) :
    Matches (ideal δ x) w ∧ ∀ u, Reach t u → Matches (traceAt P u) w :=
  ⟨fun i b e => (at_sound δ x r (m i b e)).1,
   fun u ru i b e => (at_sound δ x r (m i b e)).2 u ru⟩

theorem matches_sweep (s : Shield.Sweep) {w : List Token} (m : Matches (ideal δ x) w) :
    ∃ n, ∀ k, Matches (traceAt P (s.atTime (n+k) (input (symbols P) δ default x))) w := by
  have uniform (d : Nat) :
      ∃ n, ∀ k, ∀ i < d, traceAt P (s.atTime (n+k) (input (symbols P) δ default x)) i =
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

end Live.Stream
