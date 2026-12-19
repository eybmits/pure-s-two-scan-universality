import StreamProbe

/-! The terminal motion emits the main track of the tape one cell at a time.
The output terminator is the actual blank following the digits. -/
namespace Live.Stream
open TwoScans TwoScans.UniversalPost Turing Turing.PartrecToTM2
open DirectMemory DirectTerminal DirectPost DirectOutput
open BinaryInput (digit)
open StringCoding (pack binary_pack)

variable {P : Type}

private def columns : PointedMap Cell (K' → Option Γ') := ⟨Prod.snd,rfl⟩

private def track (t : SourceTape P) : ListBlank (Option Γ') :=
  ((ListBlank.mk (previousRight t)).map columns).map (Turing.proj K'.main)

private def digits (bs : List Bool) := bs.map (fun b => some (digit b))

private theorem track_output (v : DirectMemory.Tape (Control P) Cell) (y : List Bool)
    (out : Outputs (view v).right₀ (StringCoding.pack y)) :
    track (signalTape v) = ListBlank.mk (some .cons :: digits (true :: y.reverse)) := by
  obtain ⟨L,first,rest⟩ := out
  have enc := BinaryInput.digits_inv (StringCoding.pack y)
  rw [binary_pack] at enc
  have rev : ((trList [StringCoding.pack y]).map some).reverse =
      some Γ'.cons :: digits (true :: y.reverse) := by
    simp [trList,←enc,digits,digit,List.map_reverse,Function.comp_def]
  rw [track,previousRight_spec,signal_view,←first,←rev,←rest]
  exact congrArg (ListBlank.map (Turing.proj K'.main)) (TM2to1.addBottom_map L)

private theorem spent_token (t : SourceTape P)
    (st : t.control.state = .spent) (rt : t.control.rightward = true) :
    observed t = glyph (track t).head := by
  rcases t with ⟨⟨q,d⟩,f,o⟩
  change q = _ at st
  change d = _ at rt
  subst q d
  rfl

private theorem raw_track (t : SourceTape P) (rt : t.control.rightward = true) :
    ListBlank.mk (previousRight t) =
      (ListBlank.mk t.focus).cons (t.opposite.head?.getD default) := by
  have h : (ListBlank.mk t.focus).head = t.focus.head?.getD default := by
    cases t.focus <;> rfl
  have rebuild := ListBlank.cons_head_tail (ListBlank.mk t.focus)
  rw [h] at rebuild
  simp only [previousRight,rt,ite_true]
  exact congrArg (ListBlank.cons _) rebuild

variable [Inhabited P] (M : TM0.Machine Cell P)
private abbrev advance := DirectTerminal.step (instruction M)

private theorem terminal_step (t : SourceTape P)
    (st : t.control.state = .signal ∨ t.control.state = .spent)
    (rt : t.control.rightward = true) :
    (advance M t).control.state = .spent ∧ (advance M t).control.rightward = true ∧
    track (advance M t) = (track t).tail := by
  rcases t with ⟨⟨q,d⟩,f,o⟩
  change q = _ ∨ q = _ at st
  change d = _ at rt
  subst d
  rcases st with rfl|rfl <;> refine ⟨rfl,rfl,?_⟩ <;>
    rw [track,track,raw_track _ rfl,raw_track _ rfl,ListBlank.tail_map,ListBlank.tail_map,
      ListBlank.tail_cons] <;> apply congrArg (ListBlank.map (Turing.proj K'.main)) <;>
      apply congrArg (ListBlank.map columns) <;>
      have h := ListBlank.cons_head_tail (ListBlank.mk f) <;>
      cases f <;> exact h

abbrev source (t : SourceTape P) := ideal (extend (instruction M)) t

private theorem source_cons {t : SourceTape P} {b : Token} {bs : List Token} :
    Matches (source M t) (b :: bs) ↔
      observed t = b ∧ Matches (source M (advance M t)) bs := by
  constructor
  · intro h
    exact ⟨Option.some.inj (h 0 b rfl), fun i c e => h (i+1) c e⟩
  · rintro ⟨e,m⟩ (_|i) c hc
    · change some b = some c at hc
      exact (congrArg some e).trans hc
    · exact m i c hc

private theorem spent_matches (t : SourceTape P) (bs : List Bool)
    (st : t.control.state = .spent) (rt : t.control.rightward = true)
    (eq : track t = ListBlank.mk (digits bs)) :
    Matches (source M t) (bs.map Token.bit ++ [.stop]) := by
  induction bs generalizing t with
  | nil =>
    apply source_cons M |>.mpr
    refine ⟨?_,?_⟩
    · rw [spent_token _ st rt,eq]; rfl
    · intro i a h
      simp at h
  | cons b bs ih =>
    obtain ⟨s,r,e⟩ := terminal_step M t (.inr st) rt
    apply source_cons M |>.mpr
    refine ⟨?_,ih _ s r ?_⟩
    · rw [spent_token _ st rt,eq]
      cases b <;> rfl
    · rw [e,eq]; rfl

theorem signal_matches (v : DirectMemory.Tape (Control P) Cell) (y : List Bool)
    (out : Outputs (view v).right₀ (StringCoding.pack y)) :
    Matches (source M (signalTape v)) (frame y) := by
  obtain ⟨s,r,e⟩ := terminal_step M (signalTape v) (.inl rfl) rfl
  refine (source_cons M).mpr ⟨rfl,?_⟩
  apply spent_matches M _ (true :: y.reverse) s r
  rw [e,track_output v y out]
  rfl
private theorem payload_unique {t : SourceTape P} {xs ys : List Bool}
    (h : Matches (source M t) (xs.map Token.bit ++ [.stop]))
    (k : Matches (source M t) (ys.map Token.bit ++ [.stop])) : xs = ys := by
  induction xs generalizing ys t with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b ys =>
      have e := ((source_cons M).mp h).1.symm.trans ((source_cons M).mp k).1
      contradiction
  | cons a xs ih =>
    cases ys with
    | nil =>
      have e := ((source_cons M).mp h).1.symm.trans ((source_cons M).mp k).1
      contradiction
    | cons b ys =>
      obtain ⟨ha,hs⟩ := (source_cons M).mp h
      obtain ⟨hb,ks⟩ := (source_cons M).mp k
      exact congrArg₂ List.cons (Token.bit.inj (ha.symm.trans hb)) (ih hs ks)

theorem frame_unique {t : SourceTape P} {x y : List Bool}
    (h : Matches (source M t) (frame x)) (k : Matches (source M t) (frame y)) : x = y := by
  have eq := payload_unique M ((source_cons M).mp ((source_cons M).mp h).2).2
    ((source_cons M).mp ((source_cons M).mp k).2).2
  simpa only [List.reverse_reverse] using congrArg List.reverse eq

omit [Inhabited P] in
private theorem start_iff (t : SourceTape P) : observed t = .start ↔ t.control.state = .signal := by
  unfold observed emit
  cases t.control.state with
  | live a => simp
  | signal => simp
  | spent =>
    cases (t.opposite.head?.getD default).2 K'.main with
    | none => simp [glyph]
    | some a => cases a <;> simp [glyph]

/-- At every time strictly before a signal the phase was live. -/
private theorem before (t : SourceTape P) (i : Nat)
    (h : (clock (advance M) (i+1) t).control.state = .signal) : observed t = .go := by
  cases e : t.control.state with
  | live q => simp [observed,emit,e]
  | signal | spent =>
    have dead : (advance M t).control.state = .spent := by
      simp [advance,DirectTerminal.step,Heap.tapeAdvance,e,extend]
    have no := spent_forever (instruction M) (advance M t) dead i
    change (clock (advance M) i (advance M t)).control.state = .signal at h
    cases h.symm.trans no

theorem wait_iff (t : SourceTape P) (i : Nat) (y : List Bool) :
    Matches (source M t) (List.replicate i Token.go ++ frame y) ↔
      let v := clock (DirectTerminal.step (instruction M)) i t
      v.control.state = .signal ∧ Matches (source M v) (frame y) := by
  induction i generalizing t with
  | zero =>
    change Matches (source M t) (frame y) ↔
      t.control.state = .signal ∧ Matches (source M t) (frame y)
    exact ⟨fun h => ⟨(start_iff t).mp ((source_cons M).mp h).1,h⟩,fun h => h.2⟩
  | succ i ih =>
    rw [List.replicate_succ,List.cons_append,source_cons,ih]
    exact ⟨fun h => h.2,fun h => ⟨before M t i h.1,h⟩⟩

end Live.Stream
