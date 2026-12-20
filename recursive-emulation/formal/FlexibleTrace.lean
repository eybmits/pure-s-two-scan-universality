import FlexibleFocus
import DepthOneWay

/-! A deterministic source on both arms. Every run in the line relation
visits arbitrarily long prefixes of the original stream. This stronger
nondeterministic statement includes all fixed address postorders. -/
namespace DepthS.Flexible
open TwoScans DirectMemory Branch
open Shield.Universal (code)
open SerialIO (Realizes reader)
open Live.Stream (Token)

variable {Q Γ : Type} (m : Machine Q Γ)

def twin : Machine₂ Q Γ := ⟨m.states,m.symbols,fun _ => m.delta,m.blank,fun _ => m.output⟩

theorem transcript (x : Tape Q Γ) (w : List Bool) :
    (twin m).transcript x w = samples (m.trace x) w.length := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih =>
    rw [Machine₂.transcript,ih,List.length_cons,samples,samples,List.range_succ_eq_map,
        List.map_cons,List.map_map]
    rfl

variable [DecidableEq Q] [DecidableEq Γ] {x : Tape Q Γ} {r : Nat → Term}

theorem agrees (a : LineRun (twin m).slots ((twin m).seed x) r) (i : Nat) :
    ∃ j, slide (code (r i))=slide (bits m.table.slots (m.table.seed x) j) := by
  obtain ⟨w,z⟩ := (twin m).line_state x (a.to_at i)
  obtain ⟨j,e,_⟩ := m.table.exact_arrival x w.length
  refine ⟨j,?_⟩
  change _=slide (code (m.table.snapshot x j))
  rw [(twin m).line_output x (a.to_at i) z.visible_iff,transcript,m.exact,e]

theorem cofinal (a : LineRun (twin m).slots ((twin m).seed x) r) (j : Nat) :
    ∃ i, slide (bits m.table.slots (m.table.seed x) j) <+: slide (code (r i)) := by
  obtain ⟨β,k⟩ := (twin m).branch_of x a.run
  obtain ⟨i,p⟩ := k (m.table.doneCount x j)
  obtain ⟨w,z⟩ := (twin m).line_state x (a.to_at i)
  have le := ((tip.visible (w:=w) z.visible_iff _).mp p).length_le
  rw [stem_length] at le
  refine ⟨i,?_⟩
  change slide (code (m.table.snapshot x j)) <+: _
  rw [(twin m).line_output x (a.to_at i) z.visible_iff,transcript,m.exact]
  exact samples_mono le

def Returns (r : Nat → Term) (a : Part Word) : Prop :=
  (∀ i, beacon <:+: code (r i) ↔ ∃ y, reader.run (code (r i))=some y) ∧
  (∀ i y, reader.run (code (r i))=some y →
    y ∈ a ∧ ∀ j ≥ i, reader.run (code (r j))=some y) ∧
  (∀ y, y ∈ a → ∃ j, reader.run (code (r j))=some y)

theorem transfer (a : LineRun (twin m).slots ((twin m).seed x) r) {y : Part Word}
    (h : Realizes m.table.slots (m.table.seed x) y) : Returns r y := by
  have bridge (i) : ∃ j, reader.run (code (r i))=SerialIO.output m.table.slots
      (m.table.seed x) j ∧ (beacon <:+: code (r i) ↔
      beacon <:+: bits m.table.slots (m.table.seed x) j) := by
    obtain ⟨j,k⟩ := agrees m a i
    refine ⟨j,?_,?_⟩
    · rw [SerialIO.output,SerialIO.read_all,SerialIO.read_all,decode,decode,k]
    · change mark .stop <:+: _ ↔ mark .stop <:+: _
      rw [←slide_iff,←slide_iff,k]
  have detects (i) : beacon <:+: code (r i) ↔ ∃ z, reader.run (code (r i))=some z := by
    obtain ⟨_,u,v⟩ := bridge i
    rw [v,h.1,u]
  have sound (i z) (e : reader.run (code (r i))=some z) : z ∈ y := by
    obtain ⟨j,u,_⟩ := bridge i
    exact (h.2.1 j z (u.symm.trans e)).1
  refine ⟨detects,?_,?_⟩
  · intro i z e
    refine ⟨sound _ _ e,fun j le => ?_⟩
    have old := (detects i).mpr ⟨_,e⟩
    obtain ⟨z',e'⟩ := (detects j).mp ((twin m).permanent x a.run le .stop old)
    rw [e',Part.mem_unique (sound j z' e') (sound i z e)]
  · intro z hz
    obtain ⟨j,read⟩ := h.2.2 z hz
    obtain ⟨i,k⟩ := cofinal m a j
    rw [SerialIO.output,SerialIO.read_all,decode] at read
    obtain ⟨_,f,rfl⟩ := Option.map_eq_some_iff.mp read
    exact ⟨i,by rw [SerialIO.read_all,decode,parse_persistent k f]; rfl⟩

end DepthS.Flexible
