import ShieldAll
namespace Shield
open TwoScans TwoScans.Term TwoScans.Frames DirectS
open MultiwayObstruction (Reach)
open DirectMemory MultiwayFork
local infixl:70 " ⋄ " => Term.app
open MultiwayProduct (SetOfWords History)
open DirectMemory.Compiled (Key marker resultTag directory address)
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
open MultiwayPermissions (rootAnd empty_node left_node right_node)
variable {tags : Tags Q Γ} {δ : Choices Q Γ} {blank : Γ} {x y : Tape Q Γ} {t u : Term}
open MultiwayProduct (PrefixClosed)

open DirectMemory.Decode (at_nil atPath_strict basePath straightPath turnPath)
def stack (symbols : Alphabet (Desc.Tag Q Γ)) (t : Term) : Option (List Γ) :=
  match peek symbols t with
  | none => none
  | some tag =>
    match tag.k with
    | .zero | .baseEmpty => some []
    | .base =>
      match _hb : atPath t basePath with
      | none => none
      | some old => do return (← tag.head) :: (← stack symbols old)
    | .straight =>
      match _hs : atPath t straightPath with
      | none => none
      | some old => do return (← tag.head) :: (← stack symbols old)
    | .turn =>
      match _ht : atPath t turnPath with
      | none => none
      | some old => do return (← tag.head) :: (← stack symbols old).tail
termination_by size t
decreasing_by all_goals apply atPath_strict; assumption

/-- An encoding represents its complete stack, independently of the machine
table used in the library. Reversals may be arbitrarily deeply nested. -/
theorem stack_correct (e : Book Q Γ) (u : Desc Q Γ) :
    stack e.tags (e.enc u) = some u.contents := by
  induction u with
  | zero => rw [stack,Book.peek_enc]; rfl
  | baseEmpty m => rw [stack,Book.peek_enc]; rfl
  | base m c t ih =>
    have path : atPath (e.enc (Desc.base m c t)) basePath = some (e.enc t) := at_nil _
    rw [stack,Book.peek_enc]
    simp only [Desc.tag, Desc.kind, Desc.top, Desc.contents]
    split <;> rename_i hp <;> rw [path] at hp
    · contradiction
    · cases hp; simp [ih]
  | grown b m c u v hu hv =>
    cases b with
    | false =>
      have path : atPath (e.enc (Desc.grown false m c u v)) straightPath = some (e.enc v) := at_nil _
      rw [stack,Book.peek_enc]
      simp only [Desc.tag, Desc.kind, Desc.top, Desc.contents]
      split <;> rename_i hp <;> rw [path] at hp
      · contradiction
      · cases hp; simp [hv]
    | true =>
      have path : atPath (e.enc (Desc.grown true m c u v)) turnPath = some (e.enc u) := at_nil _
      rw [stack,Book.peek_enc]
      simp only [Desc.tag, Desc.kind, Desc.top, Desc.contents]
      split <;> rename_i hp <;> rw [path] at hp
      · contradiction
      · cases hp; simp [hu]


def decode (tags : Tags Q Γ) (ctx : Term) : Option (Tape Q Γ) := do
  let u := right (left ctx)
  let v := right (right (right ctx))
  let k ← peek tags v
  let m ← k.control
  let f ← stack tags u
  let o ← stack tags v
  return ⟨m,f,o⟩

theorem decode_ctx (e : Book Q Γ) {h : Heap Q Γ} (rep : h.Represents x) :
    decode e.tags (e.ctx h) = some x := by
  obtain ⟨control,_,hf,ho⟩ := rep
  change (do
    let k ← peek e.tags (e.enc h.opposite)
    let m ← k.control
    let f ← stack e.tags (e.enc h.focus)
    let o ← stack e.tags (e.enc h.opposite)
    pure (Tape.mk m f o)) = some x
  rw [e.peek_enc]
  simp [Desc.tag,control,stack_correct,hf,ho]

theorem Seen.value {o : Obs} (v : Seen tags δ blank (some x) o) (w : History) (seen : w ∈ o.now) :
    ∃ y, Run δ blank x w y ∧ (o.data w).bind (decode tags) = some y := by
  induction w generalizing x o with
  | nil =>
    rcases decompose _ _ _ v with ⟨zero,_⟩ | ⟨l,r,h,rep,_,_,rfl⟩
    · simp [zero] at seen
    exact ⟨x,.nil x,decode_ctx (book tags δ blank) rep⟩
  | cons b w ih =>
    rcases decompose _ _ _ v with ⟨zero,_⟩ | ⟨l,r,_,_,hl,hr,rfl⟩
    · simp [zero] at seen
    change b::w ∈ rootAnd l.now r.now at seen
    cases b with
    | false =>
      have hit := left_node.mp seen
      cases h : Heap.tapeStep (δ false) blank x with
      | none => rw [h] at hl; cases hl; contradiction
      | some z =>
        rw [h] at hl
        obtain ⟨_,run,get⟩ := ih hl hit
        exact ⟨_,.cons false h run,get⟩
    | true =>
      have hit := right_node.mp seen
      cases h : Heap.tapeStep (δ true) blank x with
      | none => rw [h] at hr; cases hr; contradiction
      | some z =>
        rw [h] at hr
        obtain ⟨_,run,get⟩ := ih hr hit
        exact ⟨_,.cons true h run,get⟩


/-- No transition function, blank convention, or initial configuration is passed to the reader. -/
def query (tags : Tags Q Γ) (t : Term) (w : History) : Option (Tape Q Γ) :=
  if w ∈ report tags t then ((read tags cp t).record w).bind (decode tags) else none

theorem tape_readout (rt : Reach (input tags δ blank x) t) (w : History) (p : w ∈ report tags t) :
    ∃ y, Run δ blank x w y ∧ query tags t w = some y := by
  obtain ⟨y,r,h⟩ := (initialSeen rt).value w p
  exact ⟨y,r,by rw [query, ite_eq_left p]; exact h⟩

end Shield
