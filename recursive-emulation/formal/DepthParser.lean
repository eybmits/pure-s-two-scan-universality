import DepthWindow

/-! A fixed output parser on bit strings. The last reversal only restores
the bit order used by the source machine. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Automata
open Live.Stream (Token)
open Shield.Universal (code code_prefix)

open Live.Stream (Matches frame complete)

def readBits : List Token → Option Word
  | .stop :: _ => some []
  | .bit b :: w => (readBits w).map (b :: ·)
  | _ => none

def parse : List Token → Option Word
  | .go :: w => parse w
  | .start :: .bit true :: w => (readBits w).map List.reverse
  | _ => none

def decode (w : Word) : Option Word := parse (slide w)

theorem readBits_iff {w : List Token} {z : Word} :
    readBits w=some z ↔ z.map Token.bit ++ [Token.stop] <+: w := by
  induction w generalizing z with
  | nil => cases z <;> simp [readBits]
  | cons a w ih =>
    cases a with
    | bit b =>
      cases z with
      | nil => simp [readBits,List.cons_prefix_cons]
      | cons c z =>
        simp [readBits,Option.map_eq_some_iff,List.cons_prefix_cons,ih,eq_comm,and_comm]
    | _ => cases z <;> simp [readBits,List.cons_prefix_cons]

private theorem atStart {w : List Token} {y : Word} :
    parse (.start::w) = some y ↔ frame y <+: .start::w := by
  cases w with
  | nil => simp [parse,frame,List.cons_prefix_cons]
  | cons a w =>
    cases a with
    | bit b =>
      cases b
      · simp [parse,frame,List.cons_prefix_cons]
      · simp only [parse,Option.map_eq_some_iff,frame,List.cons_prefix_cons,true_and]
        constructor
        · rintro ⟨z,h,rfl⟩
          rw [List.reverse_reverse]
          exact readBits_iff.mp h
        · intro h
          exact ⟨_,readBits_iff.mpr h,List.reverse_reverse _⟩
    | _ => simp [parse,frame,List.cons_prefix_cons]

theorem parse_iff {w : List Token} {y : Word} :
    parse w=some y ↔ ∃ i, List.replicate i Token.go ++ frame y <+: w := by
  induction w with
  | nil =>
    simp [parse,frame]
  | cons a w ih =>
    constructor
    · intro h
      cases a with
      | go =>
        obtain ⟨i,m⟩ := ih.mp h
        exact ⟨i+1,by simpa only [List.replicate_succ,List.cons_append,
          List.cons_prefix_cons,true_and] using m⟩
      | start => exact ⟨0,atStart.mp h⟩
      | _ => cases h
    · rintro ⟨(_|i),m⟩
      · change frame y <+: _ at m
        have eq := (List.cons_prefix_cons.mp m).1
        subst a
        exact atStart.mpr m
      · rw [List.replicate_succ,List.cons_append,List.cons_prefix_cons] at m
        obtain ⟨rfl,k⟩ := m
        exact ih.mpr ⟨i,k⟩

theorem parse_persistent {w v : List Token} {y : Word} (h : w <+: v) (p : parse w=some y) :
    parse v=some y := by
  obtain ⟨i,m⟩ := parse_iff.mp p
  exact parse_iff.mpr ⟨i,m.trans h⟩

def samples (g : Nat → Token) (n : Nat) := (List.range n).map g

theorem sample_prefix {w : List Token} {g : Nat → Token} {n : Nat} :
    w <+: samples g n ↔ w.length ≤ n ∧ Matches (fun i => some (g i)) w := by
  rw [List.prefix_iff_getElem]
  simp only [samples,List.length_map,List.length_range,List.getElem_map,List.getElem_range]
  constructor
  · rintro ⟨l,h⟩
    refine ⟨l,fun i a eq => ?_⟩
    obtain ⟨j,rfl⟩ := List.getElem?_eq_some_iff.mp eq
    rw [h i j]
  · rintro ⟨l,h⟩
    exact ⟨l,fun i j => (Option.some.inj (h i _ (List.getElem?_eq_getElem j))).symm⟩

theorem samples_mono {g : Nat → Token} {m n : Nat} (h : m≤n) :
    samples g m <+: samples g n := by
  refine List.IsPrefix.map _ ?_
  rw [List.prefix_iff_getElem]
  simpa only [List.length_range,List.getElem_range] using
    (show ∃ _ : m≤n, ∀ i, i<m → i=i from ⟨h,fun _ _ => rfl⟩)

theorem parse_sound {y : Word} {g : Nat → Token} {n : Nat} (h : parse (samples g n)=some y) :
    complete y (fun i => some (g i)) := by
  obtain ⟨i,k⟩ := parse_iff.mp h
  exact ⟨i,(sample_prefix.mp k).2⟩

theorem parse_total {y : Word} {g : Nat → Token} (h : complete y (fun i => some (g i))) :
    ∃ n, parse (samples g n)=some y := by
  obtain ⟨i,k⟩ := h
  exact ⟨_, parse_iff.mpr ⟨i,sample_prefix.mpr ⟨le_rfl,k⟩⟩⟩

theorem parse_stop {w : List Token} {y : Word} (h : parse w=some y) : Token.stop ∈ w := by
  obtain ⟨i,k⟩ := parse_iff.mp h
  exact k.mem (by simp [frame])

private theorem shorter {a b c : List Token} (ac : a <+: c) (bc : b <+: c)
    (le : a.length ≤ b.length) : a <+: b := by
  rcases List.prefix_or_prefix_of_prefix ac bc with h|h
  · exact h
  · rw [h.eq_of_length (Nat.le_antisymm h.length_le le)]

/-- On a stream with a well-formed answer, the first stop token is the
exact point at which the whole answer is available. -/
theorem first_stop {g : Nat → Token} {n : Nat} {y : Word}
    (h : complete y (fun i => some (g i))) (s : Token.stop ∈ samples g n) :
    parse (samples g n)=some y := by
  obtain ⟨i,m⟩ := h
  let u := List.replicate i Token.go ++ (Token.start :: Token.bit true :: y.reverse.map Token.bit)
  have no : Token.stop ∉ u := by simp [u]
  have ok : Live.Stream.Matches (fun i => some (g i)) (u ++ [.stop]) := by
    simpa [u,frame] using m
  let k := n + (u ++ [Token.stop]).length
  have a : u ++ [Token.stop] <+: samples g k := sample_prefix.mpr ⟨by unfold k; omega,ok⟩
  have b : samples g n <+: samples g k := samples_mono (Nat.le_add_right _ _)
  have le : (u ++ [Token.stop]).length ≤ (samples g n).length := by
    by_contra v
    have q := (List.prefix_append u [Token.stop]).trans a
    exact no ((shorter b q (by simp at v; omega)).mem s)
  apply parse_iff.mpr
  exact ⟨i,by simpa [u,frame] using shorter a b le⟩

end DepthS
