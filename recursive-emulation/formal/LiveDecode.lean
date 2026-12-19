import LiveStore

/-! Reconstruction of the ordinary tape from a stored context. A descriptor
has a marker under its head. Its two command wrappers each contribute two
additional right edges before a grown descriptor reaches the old environment.
Each recursive query visits one smaller subtree and uses no instruction table. -/
namespace Live
open TwoScans TwoScans.Term TwoScans.Frames DirectS
open DirectMemory MultiwayFork
open DirectMemory.Decode (at_nil atPath_strict basePath)
open Shield (left right old Dark cap cellG)
local infixl:70 " ⋄ " => Term.app
open MultiwayObstruction (Reach)

variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

/-- From the descriptor, read its head, then bypass the three gates and
unwrap the unary marker. -/
def peek (tags : Tags Q Γ) (t : Term) : Option (Desc.Tag Q Γ) :=
  Decode.lookup tags (right (right (right (right (right (left t))))))

theorem Store.peek_enc (e : Store Q Γ) (u : Desc Q Γ) :
    peek e.tags (e.enc u) = some u.tag := by
  cases u <;> exact Decode.lookup_marker _ _

def straightPath := [true,true,true,true,true,false,true]
def turnPath := [true,true,true,true,true,true,true,false,true]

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
theorem stack_correct (e : Store Q Γ) (u : Desc Q Γ) :
    stack e.tags (e.enc u) = some u.contents := by
  induction u with
  | zero => rw [stack,Store.peek_enc]; rfl
  | baseEmpty m => rw [stack,Store.peek_enc]; rfl
  | base m c t ih =>
    have path : atPath (e.enc (Desc.base m c t)) basePath = some (e.enc t) := at_nil _
    rw [stack,Store.peek_enc]
    simp only [Desc.tag, Desc.kind, Desc.top, Desc.contents]
    split <;> rename_i hp <;> rw [path] at hp
    · contradiction
    · cases hp; simp [ih]
  | grown b m c u v hu hv =>
    cases b with
    | false =>
      have path : atPath (e.enc (Desc.grown false m c u v)) straightPath = some (e.enc v) := at_nil _
      rw [stack,Store.peek_enc]
      simp only [Desc.tag, Desc.kind, Desc.top, Desc.contents]
      split <;> rename_i hp <;> rw [path] at hp
      · contradiction
      · cases hp; simp [hv]
    | true =>
      have path : atPath (e.enc (Desc.grown true m c u v)) turnPath = some (e.enc u) := at_nil _
      rw [stack,Store.peek_enc]
      simp only [Desc.tag, Desc.kind, Desc.top, Desc.contents]
      split <;> rename_i hp <;> rw [path] at hp
      · contradiction
      · cases hp; simp [hu]

/-- Decode only after the two physical locations have been selected. -/
def decodeStacks (tags : Tags Q Γ) (u v : Term) : Option (Tape Q Γ) := do
  let k ← peek tags v
  let m ← k.control
  let f ← stack tags u
  let o ← stack tags v
  return ⟨m,f,o⟩

def decode (tags : Tags Q Γ) (ctx : Term) : Option (Tape Q Γ) :=
  decodeStacks tags (right (left ctx)) (right (right (right ctx)))

theorem decode_ctx (e : Store Q Γ) {h : Heap Q Γ} {x : Tape Q Γ} (rep : h.Represents x) :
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

theorem decode_initial (e : Store Q Γ) (x : Tape Q Γ) :
    decode e.tags (e.ctx (Heap.initial x)) = some x :=
  decode_ctx e (Heap.represents_initial x)

/-- A guarded occurrence of the context remains decodable throughout its
entire reduction cone. -/
theorem decode_guarded (e : Store Q Γ) {h : Heap Q Γ} {x : Tape Q Γ}
    (rep : h.Represents x) {u : Term} (r : Reach (Shield.cap.app (e.ctx h)) u) :
    decode e.tags (Shield.old u) = some x := by
  rw [Shield.old_stable (e.nc h) r]
  exact decode_ctx e rep

def contextStacks (ctx : Term) : Term × Term :=
  (right (left ctx),right (right (right ctx)))

/-- The two original normal descriptors can be located throughout the call.
Before its first contraction the two cells are separate. After the first
they occur in the right context. From the second contraction onwards the
protected left arm retains the context. The phase check touches no tags. -/
def stacksAt (t : Term) : Term × Term :=
  if Dark (left t) then contextStacks (old (left t))
  else match right (left (left t)) with
    | .app .s _ => (right (right (left t)),right (right (right t)))
    | _ => contextStacks (right t)

private theorem childL (t : Term) : Occ (left t) t := by
  cases t
  · exact .here
  · exact .left .here

private theorem childR (t : Term) : Occ (right t) t := by
  cases t
  · exact .here
  · exact .right .here

private theorem component_occ {ctx t : Term} (h : Occ ctx t) :
    Occ (contextStacks ctx).1 t ∧ Occ (contextStacks ctx).2 t :=
  ⟨(childR _).trans ((childL _).trans h),
   (childR _).trans ((childR _).trans ((childR _).trans h))⟩

theorem stacksAt_occ (t : Term) : Occ (stacksAt t).1 t ∧ Occ (stacksAt t).2 t := by
  unfold stacksAt
  split
  · apply component_occ
    unfold old
    split
    · exact (childR _).trans ((childR _).trans (childL _))
    · exact (childR _).trans (childL _)
  · split
    · exact ⟨(childR _).trans ((childR _).trans (childL _)),
        (childR _).trans ((childR _).trans (childR _))⟩
    · exact component_occ (childR _)

theorem stacksAt_call (e : Store Q Γ) (h : Heap Q Γ) {u : Term}
    (r : Reach (e.call h) u) :
    stacksAt u = (e.enc h.focus,e.enc h.opposite) := by
  have ha : nf (s ⋄ cap) = true := by simp
  have hb : nf (s ⋄ e.enc h.focus) = true := by simp
  have hc : nf (cellG (e.enc h.opposite)) = true := by simp
  rcases (Shield.unique_root ha hb hc).cases' r with rfl | s1
  · change stacksAt (e.call h) = _
    have cold : ¬Dark (left (e.call h)) := Shield.pair_cold _ _
    rw [stacksAt,ite_eq_right cold]
    rfl
  rcases (Shield.unique_root Shield.nf_cap hc (e.nc h)).cases' s1 with rfl | s2
  · have cold : ¬Dark (left ((pair cap (cellG (e.enc h.opposite))) ⋄ e.ctx h)) :=
      Shield.pair_cold _ _
    rw [stacksAt,ite_eq_right cold]
    rfl
  obtain ⟨l,m,rfl,hl,_⟩ := (Shield.hot_cap (e.ctx h)).cone s2
  have hot : Dark (left (l ⋄ m)) := (Shield.hot_cap (e.ctx h)).future hl
  rw [stacksAt,ite_eq_left hot]
  change contextStacks (old l) = _
  rw [Shield.old_stable (e.nc h) hl]
  rfl

def readCall (tags : Tags Q Γ) (t : Term) : Option (Tape Q Γ) :=
  decodeStacks tags (stacksAt t).1 (stacksAt t).2

theorem readCall_reach (e : Store Q Γ) {h : Heap Q Γ} {x : Tape Q Γ}
    (rep : h.Represents x) {u : Term} (r : Reach (e.call h) u) :
    readCall e.tags u = some x := by
  rw [readCall,stacksAt_call e h r]
  exact decode_ctx e rep

/-- An iterated locator first selects the call. Only the last decoding
operation inspects configuration labels. -/
def sampleTape (tags : Tags Q Γ) (sel : Sel) (n : Nat) (t : Term) : Option (Tape Q Γ) :=
  (iter sel n t).bind (readCall tags)

theorem sampleTape_sound (e : Store Q Γ) {sel : Sel} {hs : Nat → Heap Q Γ}
    {n : Nat} {x : Tape Q Γ}
    (chain : ∀ i < n, Link (e.call (hs i)) sel (e.call (hs (i+1))))
    (rep : (hs n).Represents x) {t : Term} (r : Reach (e.call (hs 0)) t) :
    sampleTape e.tags sel n t = none ∨ sampleTape e.tags sel n t = some x := by
  unfold sampleTape
  cases eq : iter sel n t with
  | none => exact .inl rfl
  | some z =>
    have link := iter_prefix (configs:=fun j => e.call (hs j)) (n:=n) chain
    exact .inr (readCall_reach e rep (link.sound r eq))

/-- Each finite prefix is eventually readable at every later sweep.
No hypothesis about the transition out of the last state is needed. -/
theorem sampleTape_prefix (e : Store Q Γ) {sel : Sel}
    {hs : Nat → Heap Q Γ} {xs : Nat → Tape Q Γ} {n : Nat}
    (chain : ∀ i < n, Link (e.call (hs i)) sel (e.call (hs (i+1))))
    (rep : ∀ i ≤ n, (hs i).Represents (xs i)) (f : Shield.Sweep) :
    ∃ start, ∀ j ≥ start, ∀ i ≤ n,
      sampleTape e.tags sel i (f.atTime j (e.call (hs 0))) = some (xs i) := by
  induction n with
  | zero =>
    refine ⟨0,fun j _ i hi => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact readCall_reach e (rep 0 le_rfl) (f.later j _)
  | succ n ih =>
    obtain ⟨start,earlier⟩ := ih (fun i h => chain i (by omega)) (fun i h => rep i (by omega))
    have link := iter_prefix (configs:=fun j => e.call (hs j)) (n:=n+1) chain
    obtain ⟨m,delay⟩ := link.transfer f
    refine ⟨max start m,fun j hj i hi => ?_⟩
    by_cases earlier' : i ≤ n
    · exact earlier j (by omega) i earlier'
    have : i = n+1 := by omega
    subst i
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ j by omega)
    rw [sampleTape,delay k,Option.bind_some]
    exact readCall_reach e (rep _ le_rfl) (f.later _ _)

end Live
