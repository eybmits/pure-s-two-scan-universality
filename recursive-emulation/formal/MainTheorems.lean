import MainSpec
import StandardCorollaries
import DepthRawSpectrum
import BranchReader

/-!
# Proofs of the statements in `MainSpec.lean`

Theorems 1 and 3 are read off from the construction in the other files of this
directory. The addendum to Theorem 1, Corollary 2, Theorem 4 and Proposition 5 are
proved here.
-/

namespace StandardS
open Term

/-! ## Regular sets and reductions -/

/-- A finite bottom-up labelling with states in any finite type defines a regular set. -/
theorem regular_of {K : Type} [Finite K] {P : Term → Prop} (run : Term → K)
    (fork : K → K → K) (accept : K → Prop)
    (step : ∀ l r, run (app l r) = fork (run l) (run r))
    (ok : ∀ t, accept (run t) ↔ P t) : Regular P := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin K
  let a : Test n := ⟨e (run s), fun x y => e (fork (e.symm x) (e.symm y))⟩
  have h (t : Term) : a.run t = e (run t) := by
    induction t with
    | s => rfl
    | app l r ih jh => rw [Test.run, ih, jh, step]; simp [a]
  exact ⟨n, a, fun k => decide (accept (e.symm k)), fun t => by rw [h]; simp [ok]⟩

theorem reader_regular : ReaderRegular := by
  intro q i D n δ b F
  let G := Fin i → Fin n → Option (Fin n)
  let g : Term → G := fun t j x => (D.visit t j).map (List.foldl δ x)
  let next : Cmd i → G → G → Fin n → Option (Fin n) := fun c l r x =>
    match c with
    | .fail => none
    | .stop => some x
    | .move false k o => l k (o.toList.foldl δ x)
    | .move true k o => r k (o.toList.foldl δ x)
  refine regular_of (K := Fin q × G) (fun t => (D.label.run t, g t))
    (fun u v => (D.label.fork u.1 v.1, fun j => next (D.table j (D.label.fork u.1 v.1)) u.2 v.2))
    (fun k => ∃ x, k.2 D.start b = some x ∧ F x = true) ?_ ?_
  · intro l r
    refine Prod.ext rfl (funext fun j => funext fun x => ?_)
    simp only [g, Reader.visit, Test.run]
    cases D.table j (D.label.fork (D.label.run l) (D.label.run r)) with
    | fail => rfl
    | stop => rfl
    | move c k o =>
      cases c <;> simp [next, Option.map_map, Function.comp_def, List.foldl_append]
  · intro t
    simp only [g, Reader.emit, Option.map_eq_some_iff]
    constructor
    · rintro ⟨_, ⟨y, h, rfl⟩, k⟩; exact ⟨y, h, k⟩
    · rintro ⟨y, h, k⟩; exact ⟨_, ⟨y, h, rfl⟩, k⟩

theorem confluence : Confluence := by
  intro a b c hb hc
  obtain ⟨d, h, k⟩ := MultiwayObstruction.confluent (Bridge.reach_to hb) (Bridge.reach_to hc)
  exact ⟨Bridge.fromT d, by simpa using Bridge.reach_from h, by simpa using Bridge.reach_from k⟩

theorem orders : Orders :=
  ⟨fun _ _ => Dynamic.reachable, Dynamic.round_of_maximal inner_maximal,
    Dynamic.round_of_maximal outer_maximal⟩

theorem reach_seq {g : ℕ → Term} (h : ∀ i, Reach (g i) (g (i + 1))) {i j : ℕ} (le : i ≤ j) :
    Reach (g i) (g j) := by
  induction le with
  | refl => exact .refl
  | step _ ih => exact ih.trans (h _)

/-- A cofinal reduction catches up with every complete development. -/
theorem Cofinal.catches {g : ℕ → Term} (h : Cofinal g) (i : ℕ) :
    ∃ j ≥ i, Reach (develop (g i)) (g j) := by
  obtain ⟨j, r⟩ := h.2 _ ((reach_seq h.1 (Nat.zero_le i)).trans (Bridge.legitimate (.inr rfl) _))
  exact ⟨max i j, le_max_left _ _, r.trans (reach_seq h.1 (le_max_right _ _))⟩

theorem code_injective : Function.Injective code := by
  intro t u h
  rw [← Bridge.code_to, ← Bridge.code_to] at h
  rw [← Bridge.from_to t, ← Bridge.from_to u, Shield.Universal.code_inj h]

/-! ## Theorem 1 and Corollary 2 -/

theorem theorem1 : Theorem1 := by
  obtain ⟨q, i, D, a, d, _, _, works⟩ := streaming
  refine ⟨q, i, D, a, d, fun f => ⟨⟨fun hf => ?_, ?_⟩, fun hf => ?_⟩⟩
  · obtain ⟨b, hb⟩ := (works f).mp hf
    refine ⟨b, fun x => ?_⟩
    obtain ⟨t, c, g, _⟩ := hb x
    exact ⟨t, c, g⟩
  · rintro ⟨b, hb⟩
    exact emit_converse D (a := a) (b := b) (d := d) hb
  · obtain ⟨b, hb⟩ := (works f).mp hf
    refine ⟨b, fun x => ?_⟩
    obtain ⟨t, c, g, rob, uni⟩ := hb x
    exact ⟨t, c, g, fun u y r e => rob.1 u y r e, uni,
      fun y hy k z cof => rob.2.2 y hy k z cof.1 cof.catches⟩

/-- A partial computable function on words whose domain is undecidable. The
word `x` stands for the program with the number `x.length`. -/
theorem undecidable_domain : ∃ f : Word →. Word, Partrec f ∧
    ∃ w : Nat.Partrec.Code → Word, Primrec w ∧
      ∀ c, (f (w c)).Dom ↔ (Nat.Partrec.Code.eval c 0).Dom := by
  let parse (l : Word) : Nat.Partrec.Code := (Encodable.decode l.length).getD default
  let write (c : Nat.Partrec.Code) : Word :=
    (List.range (Encodable.encode c)).map fun _ => false
  have pr : Primrec parse := Primrec.option_getD.comp
    (Primrec.decode.comp Primrec.list_length) (Primrec.const default)
  have wr : Primrec write := Primrec.list_map (Primrec.list_range.comp Primrec.encode)
    (Primrec.const false).to₂
  have inv (c) : parse (write c) = c := by simp [parse, write]
  refine ⟨fun x => (Nat.Partrec.Code.eval (parse x) 0).map fun _ => [], ?_, write, wr, ?_⟩
  · exact (Nat.Partrec.Code.eval_part.comp pr.to_comp (Computable.const 0)).map
      (Computable.const []).to₂
  · intro c
    simp [inv]

theorem corollary2 : Corollary2 := by
  obtain ⟨q, i, D, a, d, reg, _, works⟩ := streaming
  obtain ⟨f, hf, w, hw, dom⟩ := undecidable_domain
  obtain ⟨b, hb⟩ := (works f).mp hf
  have key (P : Term → Prop)
      (h : ∀ x t, code t = a ++ x.flatMap d ++ b → (P t ↔ (f x).Dom)) : Undecidable P := by
    intro c
    refine ComputablePred.halting_problem 0
      (ComputablePred.computable_of_manyOneReducible
        ⟨fun c => a ++ (w c).flatMap d ++ b,
          ((Executable.blocks a b d).comp hw).to_comp, fun c => ?_⟩ c)
    obtain ⟨t, ht, _⟩ := hb (w c)
    refine ((dom c).symm.trans (h _ t ht).symm).trans ?_
    constructor
    · exact fun p => ⟨t, ht, p⟩
    · rintro ⟨u, hu, p⟩
      rwa [code_injective (ht.trans hu.symm)]
  refine ⟨fun t => (D.emit t).isSome = true, reg, key _ ?_, key _ ?_⟩
  all_goals
    intro x t ht
    obtain ⟨u, hu, g, rob, _⟩ := hb x
    obtain rfl := code_injective (ht.trans hu.symm)
    rw [Part.dom_iff_mem]
  · constructor
    · rintro ⟨n, h⟩
      obtain ⟨y, e⟩ := Option.isSome_iff_exists.mp h
      exact ⟨y, (g y).mp ⟨n, e⟩⟩
    · rintro ⟨y, hy⟩
      obtain ⟨n, e⟩ := (g y).mpr hy
      exact ⟨n, Option.isSome_iff_exists.mpr ⟨y, e⟩⟩
  · constructor
    · rintro ⟨u, r, h⟩
      obtain ⟨y, e⟩ := Option.isSome_iff_exists.mp h
      exact ⟨y, (rob.1 u y r e).1⟩
    · rintro ⟨y, hy⟩
      obtain ⟨n, e⟩ := (g y).mpr hy
      refine ⟨inner^[n] t, ?_, Option.isSome_iff_exists.mpr ⟨y, e⟩⟩
      clear e
      induction n with
      | zero => exact .refl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans (Bridge.legitimate (.inl inner_maximal) _)

/-! ## Theorem 3 -/

namespace Branching
open Live (readCall width peek stacksAt contextStacks)
open Live.Branch (visible walk inspect)
open Live.Branch.Raw (view vertex render exact_read)
open DirectMemory MultiwayFork
open DepthS.Branch (Machine₂)
open DepthS.Branch.Machine₂ (point)
open Bridge (toT fromT)
open Shield (left right old Dark)
abbrev R := MultiwayObstruction.Reach

theorem get_ext {α : Type} {I J : Tree α} (h : ∀ w, I.get w = J.get w) : I = J := by
  induction I generalizing J with
  | empty =>
    cases J with
    | empty => rfl
    | node y l r => exact absurd (h []) (by simp [Tree.get])
  | node y l r ih jh =>
    cases J with
    | empty => exact absurd (h []) (by simp [Tree.get])
    | node z u v =>
      have e : y = z := Option.some.inj (h [])
      rw [e, ih fun w => h (false :: w), jh fun w => h (true :: w)]

/-- The vertices of a tree, in the format of the library. -/
def shape {α : Type} : Tree α → DepthS.Branch.Cut
  | .empty => .empty
  | .node _ l r => .node (shape l) (shape r)

theorem shape_iff {α : Type} (I : Tree α) (w : Word) : (shape I).contains w = true ↔ I.Has w := by
  induction I generalizing w with
  | empty => cases w <;> simp [shape, DepthS.Branch.Cut.contains, Tree.Has, Tree.get]
  | node y l r ih jh =>
    match w with
    | [] => simp [shape, DepthS.Branch.Cut.contains, Tree.Has, Tree.get]
    | false :: w => exact ih w
    | true :: w => exact jh w

def ofImage {α : Type} : Live.Branch.Raw.Image α → Tree α
  | .empty => .empty
  | .node y l r => .node y (ofImage l) (ofImage r)

theorem ofImage_get {α : Type} (I : Live.Branch.Raw.Image α) (w : Word) :
    (ofImage I).get w = I.lookup w := by
  induction I generalizing w with
  | empty => cases w <;> rfl
  | node y l r ih jh =>
    match w with
    | [] => rfl
    | false :: w => exact ih w
    | true :: w => exact jh w

/-! ### Finite bottom-up labellings -/

/-- The value `f t` can be read off from a finite bottom-up labelling of `t`. -/
def Finitary {K : Type} (f : TwoScans.Term → K) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (run : TwoScans.Term → S) (fork : S → S → S) (out : S → K),
    (∀ l r, run (.app l r) = fork (run l) (run r)) ∧ ∀ t, out (run t) = f t

namespace Finitary
variable {K H : Type} {f : TwoScans.Term → K} {g : TwoScans.Term → H}

theorem congr {f' : TwoScans.Term → K} (h : Finitary f) (e : ∀ t, f t = f' t) : Finitary f' :=
  (funext e : f = f') ▸ h

theorem map (e : K → H) (h : Finitary f) : Finitary fun t => e (f t) := by
  obtain ⟨S, i, run, fork, out, step, ok⟩ := h
  exact ⟨S, i, run, fork, fun k => e (out k), step, fun t => congrArg e (ok t)⟩

theorem pair (h : Finitary f) (k : Finitary g) : Finitary fun t => (f t, g t) := by
  obtain ⟨S, _, run, fork, out, step, ok⟩ := h
  obtain ⟨S', _, run', fork', out', step', ok'⟩ := k
  exact ⟨S × S', inferInstance, fun t => (run t, run' t),
    fun x y => (fork x.1 y.1, fork' x.2 y.2), fun x => (out x.1, out' x.2),
    fun l r => Prod.ext (step l r) (step' l r), fun t => Prod.ext (ok t) (ok' t)⟩

theorem ite {c : TwoScans.Term → Prop} [DecidablePred c] {f g : TwoScans.Term → K}
    (hc : Finitary fun t => decide (c t)) (h : Finitary f) (k : Finitary g) :
    Finitary fun t => if c t then f t else g t :=
  ((hc.pair (h.pair k)).map fun x => if x.1 = true then x.2.1 else x.2.2).congr
    fun t => by simp

theorem onLeft (h : Finitary f) : Finitary fun t => f (left t) := by
  obtain ⟨S, _, run, fork, out, step, ok⟩ := h
  exact ⟨S × S, inferInstance, fun t => (run t, run (left t)), fun x y => (fork x.1 y.1, x.1),
    fun x => out x.2, fun l r => Prod.ext (step l r) rfl, fun t => ok _⟩

theorem onRight (h : Finitary f) : Finitary fun t => f (right t) := by
  obtain ⟨S, _, run, fork, out, step, ok⟩ := h
  exact ⟨S × S, inferInstance, fun t => (run t, run (right t)), fun x y => (fork x.1 y.1, y.1),
    fun x => out x.2, fun l r => Prod.ext (step l r) rfl, fun t => ok _⟩

theorem recursion [Fintype K] (h : Finitary g) (F : H → K → K → K)
    (eq : ∀ l r, f (.app l r) = F (g (.app l r)) (f l) (f r)) : Finitary f := by
  obtain ⟨S, _, run, fork, out, step, ok⟩ := h
  exact ⟨S × K, inferInstance, fun t => (run t, f t),
    fun x y => (fork x.1 y.1, F (out (fork x.1 y.1)) x.2 y.2), Prod.snd,
    fun l r => Prod.ext (step l r) (by
      change f _ = F (out (fork _ _)) _ _
      rw [← step, ok, eq]), fun t => rfl⟩

theorem exact (u : TwoScans.Term) : Finitary fun t => decide (t = u) := by
  induction u with
  | s =>
    exact ⟨Bool, inferInstance, fun t => decide (t = .s), fun _ _ => false, id,
      fun l r => by simp, fun t => rfl⟩
  | app a b ih jh =>
    obtain ⟨S, _, run, fork, out, step, ok⟩ := ih.pair jh
    refine ⟨S × Bool, inferInstance, fun t => (run t, decide (t = .app a b)),
      fun x y => (fork x.1 y.1, (out x.1).1 && (out y.1).2), Prod.snd, fun l r => ?_, fun t => rfl⟩
    exact Prod.ext (step l r) (by simp [ok])

theorem dark : Finitary fun t => decide (Dark t) := by
  let _ : Fintype StarlingAlgebra.State :=
    Fintype.ofList StarlingAlgebra.states StarlingAlgebra.member
  exact ⟨StarlingAlgebra.State, inferInstance, Shield.color, StarlingAlgebra.mul,
    fun k => decide (k = 34), fun _ _ => rfl, fun _ => rfl⟩

/-- The first member `k` of a finite list for which `t` is the term `m k`. -/
theorem find {α : Type} (m : α → TwoScans.Term) (l : List α) :
    Finitary fun t => l.find? fun k => decide (m k = t) := by
  induction l with
  | nil => exact (exact .s).map fun _ => none
  | cons a l ih =>
    refine (ite (exact (m a)) ((exact .s).map fun _ => some a) ih).congr fun t => ?_
    by_cases h : t = m a <;> simp [h, eq_comm]

end Finitary

/-- The words of length at most `n`. -/
def words : ℕ → List Word
  | 0 => [[]]
  | n + 1 => [] :: ((words n).map (false :: ·) ++ (words n).map (true :: ·))

theorem words_iff (w : Word) (n : ℕ) : w ∈ words n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words, ih]

instance (n : ℕ) : Fintype {p : Word // p.length ≤ n} :=
  Fintype.subtype (words n).toFinset fun w => by simp [words_iff]

section
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] (a : Tags Q Γ)
open Finitary DirectS

theorem peek_finitary : Finitary (peek a) :=
  (find (Compiled.marker a) a.items).onRight.onRight.onRight.onRight.onRight.onLeft

/-- The path from a record to the next record of the same stack. -/
def older : Kind → Word
  | .straight => Live.straightPath
  | .turn => Live.turnPath
  | _ => Decode.basePath

/-- The contents of a stack are defined if they are defined for the next record. -/
def defined (k : Option (Desc.Tag Q Γ)) (next : Kind → Option Bool) : Bool :=
  match k with
  | none => false
  | some k =>
    match k.k with
    | .zero | .baseEmpty => true
    | c => k.head.isSome && (next c).getD false

theorem stack_root (t : TwoScans.Term) : (Live.stack a t).isSome =
    defined (peek a t) fun c => (atPath t (older c)).map fun u => (Live.stack a u).isSome := by
  rw [Live.stack]
  cases peek a t with
  | none => rfl
  | some k =>
    obtain ⟨c, m, x, e⟩ := k
    cases c with
    | zero => rfl
    | baseEmpty => rfl
    | base =>
      simp only [defined, older]
      split <;> rename_i h <;> rw [h]
      · simp
      · rename_i u; cases x <;> cases e : Live.stack a u <;> simp [e]
    | straight =>
      simp only [defined, older]
      split <;> rename_i h <;> rw [h]
      · simp
      · rename_i u; cases x <;> cases e : Live.stack a u <;> simp [e]
    | turn =>
      simp only [defined, older]
      split <;> rename_i h <;> rw [h]
      · simp
      · rename_i u; cases x <;> cases e : Live.stack a u <;> simp [e]

/-- The entry of a table for the word `p`, if `p` is not too long. -/
def look {n : ℕ} (T : {p : Word // p.length ≤ n} → Option Bool) (p : Word) : Option Bool :=
  if h : p.length ≤ n then T ⟨p, h⟩ else none

theorem stack_finitary : Finitary fun t => (Live.stack a t).isSome := by
  let g (t : TwoScans.Term) := (Live.stack a t).isSome
  let T (t : TwoScans.Term) (p : {p : Word // p.length ≤ 9}) := (atPath t p.1).map g
  let next (L R : {p : Word // p.length ≤ 9} → Option Bool) (c : Kind) : Option Bool :=
    match older c with
    | [] => none
    | b :: p => look (if b then R else L) p
  have h : Finitary T := recursion (peek_finitary a) (fun k L R p =>
    match p with
    | ⟨[], _⟩ => some (defined k (next L R))
    | ⟨b :: p, h⟩ => (if b then R else L) ⟨p, by simp at h; omega⟩) (by
      intro l r
      funext p
      match p with
      | ⟨[], _⟩ =>
        change some (g _) = some _
        rw [show g _ = _ from stack_root a _]
        exact congrArg (fun v => some (defined _ v)) (funext fun c => by cases c <;> rfl)
      | ⟨false :: p, h⟩ => rfl
      | ⟨true :: p, h⟩ => rfl)
  have k := h.map (H := Bool) fun v => (v ⟨[], Nat.zero_le 9⟩).getD false
  exact k.congr fun t => by cases t <;> rfl

theorem stacks_rule (t : TwoScans.Term) : stacksAt t =
    if Dark (left t) then contextStacks (old (left t))
    else if right (left (left t)) ≠ .s ∧ left (right (left (left t))) = .s
      then (right (right (left t)), right (right (right t))) else contextStacks (right t) := by
  rw [stacksAt]
  split
  · rfl
  · generalize right (left (left t)) = x
    rcases x with _ | ⟨_ | ⟨_, _⟩, _⟩ <;> simp [left]

theorem stacks_finitary {K : Type} {f : TwoScans.Term → K} (h : Finitary f) :
    (Finitary fun t => f (stacksAt t).1) ∧ Finitary fun t => f (stacksAt t).2 := by
  have strip : Finitary fun t : TwoScans.Term => decide (t ≠ .s ∧ left t = .s) :=
    (((exact .s).pair (exact .s).onLeft).map fun x => !x.1 && x.2).congr fun t => by simp
  have under {g : TwoScans.Term → K} (h : Finitary g) : Finitary fun t => g (old t) :=
    (ite dark.onLeft h.onRight.onRight h.onRight).congr fun t => (apply_ite g _ _ _).symm
  constructor
  · refine (ite dark.onLeft (under h.onRight.onLeft).onLeft
      (ite strip.onRight.onLeft.onLeft h.onRight.onRight.onLeft h.onRight.onLeft.onRight)).congr
      fun t => ?_
    rw [stacks_rule]; split_ifs <;> rfl
  · refine (ite dark.onLeft (under h.onRight.onRight.onRight).onLeft
      (ite strip.onRight.onLeft.onLeft h.onRight.onRight.onRight
        h.onRight.onRight.onRight.onRight)).congr fun t => ?_
    rw [stacks_rule]; split_ifs <;> rfl

theorem state_finitary :
    Finitary fun t => (readCall a t).map fun x => x.control.state := by
  have h := (stacks_finitary (stack_finitary a)).1.pair
    ((stacks_finitary (stack_finitary a)).2.pair (stacks_finitary (peek_finitary a)).2)
  refine (h.map fun x => if x.1 && x.2.1
    then (x.2.2.bind fun k => k.control).map fun m => m.state else none).congr fun t => ?_
  simp only [readCall, Live.decodeStacks]
  cases Live.stack a (stacksAt t).1 <;> cases Live.stack a (stacksAt t).2 <;>
    cases peek a (stacksAt t).2 with
    | none => simp
    | some k => cases h : k.control <;> simp [h]

end

section
variable {Q Γ : Type} [Fintype Q] [Fintype Γ] [Inhabited Γ] [DecidableEq Q] [DecidableEq Γ]

noncomputable def letters (α : Type) [Fintype α] : Alphabet α :=
  ⟨Finset.univ.toList, fun a => by simp⟩

noncomputable def keys (Q Γ : Type) [Fintype Q] [Fintype Γ] : Tags Q Γ :=
  Alphabet.tags (letters Q) (letters Γ)

def config (c : Turing.TM0.Cfg Γ Q) : Config Q Γ := (c.q, c.Tape)

/-- The label of a vertex whose walk ends at the subterm `u`. -/
noncomputable def label (z : Config Q Γ) (u : TwoScans.Term) : Config Q Γ :=
  ((readCall (keys Q Γ) u).map fun x => config (point x)).getD z

/-- The map `V`. It uses the alphabets and no instruction. -/
noncomputable def V (z : Config Q Γ) (t : Term) : Tree (Config Q Γ) :=
  ofImage (render (label z) (keys Q Γ).items.length (width (keys Q Γ)) (toT t))

theorem V_get (z : Config Q Γ) (t : Term) (w : Word) :
    (V z t).get w =
      (walk (keys Q Γ).items.length (width (keys Q Γ)) w (toT t)).map (label z) := by
  rw [V, ofImage_get, exact_read]

theorem V_has (z : Config Q Γ) (t : Term) (w : Word) :
    (V z t).Has w ↔ view (keys Q Γ) (toT t) w := by
  rw [Tree.Has, V_get, Option.isSome_map]; rfl

theorem label_finitary (z : Config Q Γ) : Finitary fun u => (label z u).1 :=
  ((state_finitary (keys Q Γ)).map fun o => o.getD z.1).congr fun u => by
    rw [label]; cases readCall (keys Q Γ) u <;> rfl

theorem V_regular (z : Config Q Γ) (n : ℕ) (δ : Fin n → Bool → Fin n) (i : Fin n)
    (F : Fin n → Bool) (q : Q) :
    Regular fun t => ∃ w y, F (w.foldl δ i) = true ∧ (V z t).get w = some y ∧ y.1 = q := by
  classical
  let choose := Live.Branch.choose (keys Q Γ).items.length (width (keys Q Γ))
  let walk := Live.Branch.walk (keys Q Γ).items.length (width (keys Q Γ))
  let P (t : TwoScans.Term) (s : Fin n) : Prop :=
    ∃ w u, F (w.foldl δ s) = true ∧ walk w t = some u ∧ (label z u).1 = q
  have next (t s) : P t s ↔ F s = true ∧ (label z t).1 = q ∨
      (∃ u, choose false t = some u ∧ P u (δ s false)) ∨
      ∃ u, choose true t = some u ∧ P u (δ s true) := by
    constructor
    · rintro ⟨w, u, hw, hu, hq⟩
      match w with
      | [] => cases hu; exact .inl ⟨hw, hq⟩
      | b :: w =>
        obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp hu
        cases b
        · exact .inr (.inl ⟨v, hv, w, u, hw, h, hq⟩)
        · exact .inr (.inr ⟨v, hv, w, u, hw, h, hq⟩)
    · rintro (⟨hs, hq⟩ | ⟨v, hv, w, u, hw, hu, hq⟩ | ⟨v, hv, w, u, hw, hu, hq⟩)
      · exact ⟨[], t, hs, rfl, hq⟩
      · exact ⟨false :: w, u, hw, Option.bind_eq_some_iff.mpr ⟨v, hv, hu⟩, hq⟩
      · exact ⟨true :: w, u, hw, Option.bind_eq_some_iff.mpr ⟨v, hv, hu⟩, hq⟩
  let hit (t : TwoScans.Term) (s : Fin n) : Bool := decide (P t s)
  obtain ⟨S, _, run, fork, out, step, ok⟩ := label_finitary z
  obtain ⟨A, fa, ⟨a⟩⟩ := Live.Branch.simple (keys Q Γ).items.length (width (keys Q Γ)) false
    (Fin n → Bool)
  obtain ⟨B, fb, ⟨b⟩⟩ := Live.Branch.simple (keys Q Γ).items.length (width (keys Q Γ)) true
    (Fin n → Bool)
  let _ : Fintype A := Fintype.ofList fa.enum fa.covers
  let _ : Fintype B := Fintype.ofList fb.enum fb.covers
  let value (k : S × A × B) (s : Fin n) : Bool := F s && decide (out k.1 = q) ||
    ((a.out k.2.1).any (· (δ s false)) || (b.out k.2.2).any (· (δ s true)))
  let state (t : TwoScans.Term) : S × A × B := (run t, a.summary hit t, b.summary hit t)
  have spec (t) : value (state t) = hit t := by
    funext s
    rw [Bool.eq_iff_iff]
    simp only [value, state, a.correct, b.correct, ok, hit, decide_eq_true_eq, next t s,
      Bool.or_eq_true, Bool.and_eq_true]
    refine or_congr Iff.rfl (or_congr ?_ ?_)
    · cases h : Live.Branch.choose (keys Q Γ).items.length (width (keys Q Γ)) false t <;>
        simp [choose, h]
    · cases h : Live.Branch.choose (keys Q Γ).items.length (width (keys Q Γ)) true t <;>
        simp [choose, h]
  refine regular_of (fun t => state (toT t))
    (fun k l => (fork k.1 l.1, a.node (k.2.1, value k) (l.2.1, value l),
      b.node (k.2.2, value k) (l.2.2, value l))) (fun k => value k i = true) ?_ ?_
  · intro l r
    simp only [spec]
    exact Prod.ext (step _ _) (Prod.ext (a.atNode ..) (b.atNode ..))
  · intro t
    simp only [spec, hit, decide_eq_true_eq, P, V_get, Option.map_eq_some_iff]
    constructor
    · rintro ⟨w, u, hw, hu, hq⟩; exact ⟨w, _, hw, ⟨u, hu, rfl⟩, hq⟩
    · rintro ⟨w, _, hw, ⟨u, hu, rfl⟩, hq⟩; exact ⟨w, u, hw, hu, hq⟩

/-- The machine in the format of the library. -/
noncomputable def machine (M : Machine Q Γ) : Machine₂ Q Γ where
  states := letters Q
  symbols := letters Γ
  delta b q g := ⟨(M b q g).1, (M b q g).2.1, decide ((M b q g).2.2 = .right)⟩
  blank := default
  label _ _ _ := .go

omit [DecidableEq Q] [DecidableEq Γ] in
theorem config_move (M : Machine Q Γ) (y : Turing.TM0.Cfg Γ Q) (b : Bool) :
    config ((machine M).move y b) = M.move b (config y) := by
  have dir (d : Turing.Dir) :
      (if decide (d = .right) = true then Turing.Dir.right else .left) = d := by
    cases d <;> rfl
  exact congrArg (fun d => ((M b y.q y.Tape.head).1,
    (y.Tape.write (M b y.q y.Tape.head).2.1).move d)) (dir _)

omit [DecidableEq Q] [DecidableEq Γ] in
theorem config_walk (M : Machine Q Γ) (y : Turing.TM0.Cfg Γ Q) (w : Word) :
    config ((machine M).walk y w) = M.tree (config y) w := by
  induction w generalizing y with
  | nil => rfl
  | cons b w ih => rw [Machine₂.walk, ih, config_move]; rfl

/-- The input word, followed by one blank. The last move was to the right. -/
def input (q : Q) (x : List Γ) : DirectMemory.Tape Q Γ := ⟨⟨q, true⟩, x ++ [default], []⟩

omit [Fintype Q] [Fintype Γ] [DecidableEq Q] [DecidableEq Γ] in
theorem input_config (q : Q) (x : List Γ) :
    config (point (input q x)) = (q, Turing.Tape.mk₁ x) := by
  have blank : Turing.ListBlank.mk (x ++ [default]) = Turing.ListBlank.mk x :=
    Quotient.sound' (Or.inr ⟨1, rfl⟩)
  have view : DirectPost.view (input q x) = Turing.Tape.mk₁ (x ++ [default]) := by
    cases x <;> rfl
  rw [config, point, view]
  simp only [Turing.Tape.mk₁, Turing.Tape.mk₂, blank]
  rfl

variable (M : Machine Q Γ) (q : Q) (x : List Γ)

noncomputable def start : TwoScans.Term :=
  Live.Branch.seed (keys Q Γ) (machine M).delta (machine M).blank (input q x)

theorem start_code : ∃ (a b : Word) (d : Γ → Word), ∀ x : List Γ,
    code (fromT (start M q x)) = a ++ x.flatMap d ++ b := by
  let e := Live.Branch.memory (keys Q Γ) (machine M).delta (machine M).blank
  let m : Mark Q := ⟨q, true⟩
  refine ⟨true :: Shield.Universal.cf,
    LiveRegularTarget.encoded e m [default] ++
      Shield.Universal.code (Shield.cellG (e.enc (.baseEmpty m))),
    LiveRegularTarget.front e m, fun x => ?_⟩
  rw [← Bridge.code_to, Bridge.to_from]
  change true :: (Shield.Universal.code (Shield.cellG (e.enc (Desc.initial m (x ++ [default])))) ++
    Shield.Universal.code (Shield.cellG (e.enc (.baseEmpty m)))) = _
  rw [Shield.Universal.code_cell]
  change true :: (Shield.Universal.cf ++ LiveRegularTarget.encoded e m (x ++ [default]) ++ _) = _
  rw [LiveRegularTarget.encoded_prefix e m x [default] (by simp)]
  simp only [List.cons_append, List.append_assoc]

variable {M q x} {t u : Term} {w : Word} (z : Config Q Γ)

theorem from_start (r : Reach (fromT (start M q x)) t) : R (start M q x) (toT t) := by
  simpa using Bridge.reach_to r

theorem V_label (r : Reach (fromT (start M q x)) t) (h : view (keys Q Γ) (toT t) w) :
    (V z t).get w = some (M.tree (q, Turing.Tape.mk₁ x) w) := by
  have k := Live.Branch.Raw.read (keys Q Γ) (input q x) (machine M) rfl (from_start r) h
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h
  rw [vertex, inspect, hu, Option.bind_some, Option.map_eq_some_iff] at k
  obtain ⟨y, hy, e⟩ := k
  rw [V_get, hu, Option.map_some, label, hy, Option.map_some, Option.getD_some, e, config_walk,
    input_config]

theorem V_part (r : Reach (fromT (start M q x)) t) :
    PartOf (M.tree (q, Turing.Tape.mk₁ x)) (V z t) := by
  refine ⟨(V_has z t []).mpr rfl, fun w y h => ?_⟩
  rw [V_label z r ((V_has z t w).mp (by rw [Tree.Has, h]; rfl))] at h
  exact (Option.some.inj h).symm

theorem V_mono (r : Reach (fromT (start M q x)) t) (s : Reach t u)
    (h : view (keys Q Γ) (toT t) w) : view (keys Q Γ) (toT u) w :=
  Live.Branch.visible_mono _ _ _ _ (from_start r) (Bridge.reach_to s) w h

theorem V_eventually (w : Word) :
    ∃ N, ∀ n ≥ N, ∀ t, Through n (fromT (start M q x)) t → view (keys Q Γ) (toT t) w := by
  obtain ⟨N, h⟩ := Live.Branch.sweep (keys Q Γ) (machine M).delta (machine M).blank (input q x)
    Dynamic.slowSweep w
  refine ⟨N, fun n hn t r => ?_⟩
  have c := Dynamic.catches r
  rw [Bridge.to_from] at c
  have s := Dynamic.slowSweep.later n (start M q x)
  exact Live.Branch.visible_mono _ _ _ _ s c w
    ((Live.Branch.read_visible _ _ _ _ s w).mpr (h n hn))

theorem V_cofinal (w : Word) {g : ℕ → Term} (g0 : g 0 = fromT (start M q x)) (h : Cofinal g) :
    ∃ n, ∀ k ≥ n, view (keys Q Γ) (toT (g k)) w := by
  have s0 : toT (g 0) = start M q x := by rw [g0, Bridge.to_from]
  obtain ⟨n, k⟩ := Live.Branch.fair (keys Q Γ) (machine M).delta (machine M).blank (input q x)
    (fun i => toT (g i)) s0 (fun i => Bridge.reach_to (h.1 i))
    (fun i => by
      obtain ⟨j, le, r⟩ := h.catches i
      exact ⟨j, le, by rw [← Bridge.develop_to]; exact Bridge.reach_to r⟩) w
  refine ⟨n, fun j hj => (Live.Branch.read_visible _ _ _ _ ?_ w).mpr (k j hj)⟩
  change R (start M q x) _
  rw [← s0]
  exact Bridge.reach_to (reach_seq h.1 (Nat.zero_le j))

theorem V_new (t u : Term) (w : Word) :
    (V z t).New (V z u) w ↔ Live.Branch.Raw.change (keys Q Γ) (toT t) (toT u) w := by
  rw [Tree.New, V_has, V_has, and_comm]; rfl

theorem emulates : Emulates (V z) M (q, Turing.Tape.mk₁ x) (fromT (start M q x)) := by
  refine ⟨fun t r => V_part z r, fun t u r s w y h => ?_, fun I part inc => ?_,
    fun y y' b => ⟨?_, ?_⟩, fun w => ⟨?_, fun g g0 h => ?_⟩⟩
  · have v := (V_has z t w).mp (by rw [Tree.Has, h]; rfl)
    rw [(V_part z r).2 w y h]
    exact V_label z (r.trans s) (V_mono r s v)
  · have sch : Live.Branch.Raw.Schedule (fun i => shape (I i)) := by
      refine ⟨fun i => (shape_iff _ _).mpr (part i).1, fun i w h => ?_⟩
      obtain ⟨y, e⟩ := Option.isSome_iff_exists.mp ((shape_iff _ _).mp h)
      exact (shape_iff _ _).mpr (by rw [Tree.Has, inc i w y e]; rfl)
    obtain ⟨g, n, k⟩ := Live.Branch.Raw.schedule (keys Q Γ) (machine M).delta (machine M).blank
      (input q x) sch
    have reach (j) : Reach (fromT (start M q x)) (fromT (g j)) := Bridge.reach_from (k.path.reached j)
    refine ⟨fun j => fromT (g j), n, congrArg fromT k.path.1,
      fun j => Dynamic.step_from (k.path.2 j), k.inc, fun i => get_ext fun w => ?_,
      fun j v w hv hw => ?_⟩
    · have same : (V z (fromT (g (n i)))).Has w ↔ (I i).Has w := by
        rw [V_has, Bridge.to_from, ← shape_iff]; exact k.shows i w
      by_cases h : (I i).Has w
      · obtain ⟨y, e⟩ := Option.isSome_iff_exists.mp h
        rw [e, (part i).2 w y e]
        exact V_label z (reach _) ((V_has z _ w).mp (same.mpr h))
      · have h' := mt same.mp h
        rw [Tree.Has, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h h'
        rw [h, h']
    · rw [V_new, Bridge.to_from, Bridge.to_from] at hv hw
      exact (k.one j).2 v w hv hw
  · rintro ⟨⟨w, rfl⟩, rfl⟩
    obtain ⟨t, u, v, r, s, c, _, hu, one⟩ := (Live.Branch.Raw.graph (keys Q Γ) (input q x)
      (machine M) rfl true ((machine M).walk (point (input q x)) w) b _).mpr ⟨⟨w, rfl⟩, rfl⟩
    obtain ⟨ht, alone⟩ := one rfl
    have rt : Reach (fromT (start M q x)) (fromT t) := Bridge.reach_from r
    have su : Step (fromT t) (fromT u) := Dynamic.step_from s
    have seen {t : TwoScans.Term} {w y} (h : vertex (keys Q Γ) t w = some y) :
        view (keys Q Γ) t w := by
      obtain ⟨y, h, _⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨v, h, _⟩ := Option.bind_eq_some_iff.mp h
      exact Option.isSome_iff_exists.mpr ⟨v, h⟩
    have labels {t : TwoScans.Term} {w y} (r : R (start M q x) t)
        (h : vertex (keys Q Γ) t w = some y) : (V z (fromT t)).get w = some (config y) := by
      have k := Live.Branch.Raw.read (keys Q Γ) (input q x) (machine M) rfl r (seen h)
      rw [h] at k
      rw [V_label z (Bridge.reach_from r) (by rw [Bridge.to_from]; exact seen h),
        Option.some.inj k, config_walk, input_config]
    refine ⟨fromT t, fromT u, v, rt, su, fun a => ?_, ?_, ?_⟩
    · rw [V_new, Bridge.to_from, Bridge.to_from]
      constructor
      · rintro ⟨no, yes⟩; exact ((alone a).mp yes).resolve_left no
      · rintro rfl; exact c
    · rw [labels r ht, config_walk, input_config]
    · rw [labels (r.tail s) hu, config_move, config_walk, input_config]
  · rintro ⟨t, u, w, r, s, _, ht, hu⟩
    have e := (V_part z r).2 w y ht
    have e' := (V_part z (r.tail s)).2 _ y' hu
    refine ⟨⟨w, e.symm⟩, ?_⟩
    rw [e, e', Machine.tree, Machine.tree, List.foldl_append]; rfl
  · obtain ⟨N, h⟩ := V_eventually (M := M) (q := q) (x := x) w
    exact ⟨N, fun n hn t r => (V_has z t w).mpr (h n hn t r)⟩
  · obtain ⟨n, k⟩ := V_cofinal w g0 h
    exact ⟨n, fun j hj => (V_has z _ w).mpr (k j hj)⟩

end
end Branching

theorem theorem3 : Theorem3 := by
  classical
  intro Q Γ _ _ _
  rcases isEmpty_or_nonempty Q with h | ⟨⟨q⟩⟩
  · exact ⟨fun _ => .empty, fun _ _ _ _ q => h.elim q, fun _ q => h.elim q⟩
  · refine ⟨Branching.V (q, default), Branching.V_regular _, fun M q₀ => ?_⟩
    obtain ⟨a, b, d, h⟩ := Branching.start_code M q₀
    exact ⟨a, b, d, fun x => ⟨_, h x, Branching.emulates _⟩⟩

/-! ## The addendum to Theorem 1

A deterministic machine is a machine with two equal instructions, so that the terms of
Theorem 3 can be used. The reader always takes the route for the instruction 0. It is
built from the tags and the labels of the states and does not refer to any instruction. -/

namespace Branching
open Live (width)
open Live.Branch (walk)
open Live.Branch.Raw (view)
open Live.Downward (Local Walk Jump land Within)
open Live.Reader (Means push target)
open TwoScans.Automata (FinStates Fold)
open Bridge (toT fromT)

theorem Finitary.toLocal {K : Type} {f : TwoScans.Term → K} (h : Finitary f) : Local f := by
  obtain ⟨S, _, run, fork, out, step, ok⟩ := h
  let a : Fold S := ⟨run .s, fork⟩
  have e (t : TwoScans.Term) : a.run t = run t := by
    induction t with
    | s => rfl
    | app l r ih jh => rw [Fold.run, ih, jh, step]
  exact ⟨S, ⟨Finset.univ.toList, fun k => by simp⟩, a, out, fun t => by rw [e, ok]⟩

section
variable (go : TwoScans.Term → Option TwoScans.Term) (f : TwoScans.Term → Sign)

/-- The signs along the way that `go` takes from `t` announce the word. -/
inductive Spells : TwoScans.Term → Word → Prop
  | stop {t} : f t = .stop → Spells t []
  | dot {t u y} : f t = .dot → go t = some u → Spells u y → Spells t y
  | letter {t u b y} : f t = .letter b → go t = some u → Spells u y → Spells t (b :: y)

theorem spells_iff (t : TwoScans.Term) (w : Word) : Spells go f t w ↔ match f t with
    | .stop => w = []
    | .dot => ∃ xs, w = push none xs ∧ ∃ u, go t = some u ∧ Spells go f u xs
    | .letter b => ∃ xs, w = push (some b) xs ∧ ∃ u, go t = some u ∧ Spells go f u xs := by
  constructor
  · intro h
    cases h with
    | stop h => simp [h]
    | dot h g s => simp only [h]; exact ⟨_, rfl, _, g, s⟩
    | letter h g s => simp only [h]; exact ⟨_, rfl, _, g, s⟩
  · intro h
    cases e : f t with
    | stop => simp only [e] at h; subst h; exact .stop e
    | dot => simp only [e] at h; obtain ⟨xs, rfl, u, g, s⟩ := h; exact .dot e g s
    | letter b => simp only [e] at h; obtain ⟨xs, rfl, u, g, s⟩ := h; exact .letter e g s

/-- A finite reader follows a finite-state walk and writes the announced word. -/
theorem compile (walk : Walk go) (loc : Local f) :
    ∃ (q i : ℕ) (D : Reader q i), ∀ t y, D.emit t = some y ↔ Spells go f (toT t) y := by
  classical
  obtain ⟨_, L, initial, closed⟩ := walk
  let I := Option {p : TwoScans.Term → Option TwoScans.Term // p ∈ L}
  let _ : FinStates {p : TwoScans.Term → Option TwoScans.Term // p ∈ L} :=
    ⟨L.attach, fun p => List.mem_attach _ p⟩
  let meaning (i : I) (t : TwoScans.Term) (w : Word) : Prop := match i with
    | none => Spells go f t w
    | some p => ∃ u, p.val t = some u ∧ Spells go f u w
  let send (b : Option Bool) (j : Jump) : Live.Reader.Cmd I := match j with
    | none => .fail
    | some (d, v) => .move d (target L v) b
  have act (b : Option Bool) (t : TwoScans.Term) (w : Word) (j : Jump) (ok : Within L j) :
      Means meaning t w (send b j) ↔
        ∃ xs, w = push b xs ∧ ∃ u, land t j = some u ∧ Spells go f u xs := by
    rcases t with _ | ⟨l, r⟩
    · rcases j with _ | ⟨d, v⟩ <;> simp [send, land, Means]
    rcases j with _ | ⟨d, _ | v⟩
    · simp [send, land, Means]
    · simp [send, target, Means, meaning, land]
    · simp [send, target, Means, meaning, land, ok d v rfl]
  have commands (i : I) : ∃ c : TwoScans.Term → Live.Reader.Cmd I, Local c ∧
      ∀ t w, meaning i t w ↔ Means meaning t w (c t) := by
    rcases i with _ | p
    · obtain ⟨j, l, h, e⟩ := closed _ initial
      refine ⟨_, (l.pair loc).map fun z => match z.2 with
        | .stop => .stop
        | .dot => send none z.1
        | .letter b => send (some b) z.1, fun t w => ?_⟩
      refine (spells_iff go f t w).trans ?_
      cases k : f t with
      | stop => simp [Means]
      | dot => simp only [act none t w _ (h t), e]
      | letter b => simp only [act (some b) t w _ (h t), e]
    · obtain ⟨j, l, h, e⟩ := closed p.val p.property
      refine ⟨_, l.map (send none), fun t w => ?_⟩
      rw [act none t w _ (h t), e]
      simp [meaning, push]
  choose c localc eq using commands
  obtain ⟨Q, fq, a, o, e⟩ := Live.Reader.simultaneous c localc
  let m : Live.Reader.Machine I Q := ⟨a, o, none⟩
  have ex (i : I) (t : TwoScans.Term) (w : Word) :
      meaning i t w ↔ Means meaning t w (m.table i (m.label.run t)) := by
    change _ ↔ Means _ _ _ (o i (a.run t))
    rw [e, eq]
  obtain ⟨q, ⟨x⟩⟩ := Bridge.finite fq
  obtain ⟨i, ⟨j⟩⟩ := Bridge.finite (inferInstance : FinStates I)
  refine ⟨q, i, Bridge.convert x j m, fun t y => ?_⟩
  rw [Reader.emit, show (Bridge.convert x j m).start = j m.initial from rfl, Bridge.visit_eq]
  exact Live.Reader.scan_correct m meaning ex (toT t) none y

/-- `k` times `go`. -/
def path : ℕ → TwoScans.Term → Option TwoScans.Term
  | 0, t => some t
  | k + 1, t => (go t).bind (path k)

end

/-- The sequence `g` of signs announces `y` and ends at the time `n`. -/
def Ends (g : ℕ → Sign) (n : ℕ) (y : Word) : Prop :=
  g n = .stop ∧ (∀ k < n, g k ≠ .stop) ∧ y = (List.range n).flatMap fun k => (g k).word

theorem ends_succ (g : ℕ → Sign) (n : ℕ) (y : Word) : Ends g (n + 1) y ↔
    g 0 ≠ .stop ∧ ∃ xs, y = (g 0).word ++ xs ∧ Ends (fun k => g (k + 1)) n xs := by
  have split : (List.range (n + 1)).flatMap (fun k => (g k).word) =
      (g 0).word ++ (List.range n).flatMap fun k => (g (k + 1)).word := by
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  constructor
  · rintro ⟨h, k, rfl⟩
    exact ⟨k 0 n.succ_pos, _, split, h, fun j hj => k _ (Nat.succ_lt_succ hj), rfl⟩
  · rintro ⟨h, xs, rfl, e, k, rfl⟩
    refine ⟨e, fun j hj => ?_, split.symm⟩
    cases j with
    | zero => exact h
    | succ j => exact k j (Nat.lt_of_succ_lt_succ hj)

theorem spells_ends {go : TwoScans.Term → Option TwoScans.Term} {f : TwoScans.Term → Sign}
    {t : TwoScans.Term} {g : ℕ → Sign} (agree : ∀ k u, path go k t = some u → f u = g k)
    (y : Word) : Spells go f t y ↔ ∃ n, (path go n t).isSome = true ∧ Ends g n y := by
  constructor
  · intro h
    induction h generalizing g with
    | stop h => exact ⟨0, rfl, by rw [← agree 0 _ rfl, h], by simp, rfl⟩
    | @dot t u y h e _ ih =>
      have z : g 0 = .dot := by rw [← agree 0 _ rfl, h]
      obtain ⟨n, v, k⟩ := ih (g := fun k => g (k + 1)) fun k v hv => agree (k + 1) v (by
        rw [path, e]; exact hv)
      exact ⟨n + 1, by rw [path, e]; exact v,
        (ends_succ _ _ _).mpr ⟨by simp [z], y, by simp [z, Sign.word], k⟩⟩
    | @letter t u b y h e _ ih =>
      have z : g 0 = .letter b := by rw [← agree 0 _ rfl, h]
      obtain ⟨n, v, k⟩ := ih (g := fun k => g (k + 1)) fun k v hv => agree (k + 1) v (by
        rw [path, e]; exact hv)
      exact ⟨n + 1, by rw [path, e]; exact v,
        (ends_succ _ _ _).mpr ⟨by simp [z], y, by simp [z, Sign.word], k⟩⟩
  · rintro ⟨n, v, k⟩
    induction n generalizing t g y with
    | zero =>
      obtain ⟨h, _, rfl⟩ := k
      exact .stop ((agree 0 _ rfl).trans h)
    | succ n ih =>
      obtain ⟨h, xs, rfl, r⟩ := (ends_succ _ _ _).mp k
      cases e : go t with
      | none => rw [path, e] at v; simp at v
      | some u =>
        have s := ih (t := u) (g := fun k => g (k + 1))
          (fun k v hv => agree (k + 1) v (by rw [path, e]; exact hv)) xs
          (by rw [path, e] at v; exact v) r
        have z := agree 0 _ rfl
        cases c : g 0 with
        | stop => exact absurd c h
        | dot => exact .dot (z.trans c) e s
        | letter b => exact .letter (z.trans c) e s

section
variable {Q Γ : Type} [Fintype Q] [Fintype Γ] [Inhabited Γ] [DecidableEq Q] [DecidableEq Γ]

theorem path_walk (n m k : ℕ) (t : TwoScans.Term) :
    path (Live.Branch.choose n m false) k t = walk n m (List.replicate k false) t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [path, List.replicate_succ, walk]
    exact congrArg (Option.bind _) (funext ih)

omit [Fintype Q] [Fintype Γ] [DecidableEq Q] [DecidableEq Γ] in
/-- A deterministic machine is a machine with two equal instructions. -/
theorem after_tree (δ : Q → Γ → Q × Γ × Turing.Dir) (y : Config Q Γ) (k : ℕ) :
    Machine.tree (fun _ => δ) y (List.replicate k false) = after δ y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ', Machine.tree, List.foldl_append]
    exact congrArg (Machine.move (fun _ => δ) false) ih

variable {δ : Q → Γ → Q × Γ × Turing.Dir} {q : Q} {x : List Γ} {t : Term}

theorem agree (z : Config Q Γ) (sign : Q → Sign)
    (r : Reach (fromT (start (fun _ => δ) q x)) t) (k : ℕ) (u : TwoScans.Term)
    (h : path (Live.Branch.choose (keys Q Γ).items.length (width (keys Q Γ)) false) k (toT t) =
      some u) : sign (label z u).1 = sign (after δ (q, Turing.Tape.mk₁ x) k).1 := by
  rw [path_walk] at h
  have v := V_label z r (w := List.replicate k false) (by
    change (walk _ _ _ _).isSome = true
    rw [h]; rfl)
  rw [V_get, h, Option.map_some, after_tree] at v
  rw [Option.some.inj v]

theorem through_reach {n : ℕ} {a b : Term} (h : Through n a b) : Reach a b := by
  induction h with
  | zero r => exact r
  | next _ r s ih => exact (ih.trans (Dynamic.reachable r)).trans s

end

end Branching

theorem addendum : Addendum := by
  classical
  intro Q Γ _ _ _ sign
  rcases isEmpty_or_nonempty Q with h | ⟨⟨q⟩⟩
  · exact ⟨1, 1, ⟨⟨0, fun _ _ => 0⟩, 0, fun _ _ => .fail⟩, fun _ q => h.elim q⟩
  let z : Config Q Γ := (q, default)
  obtain ⟨n, i, D, spec⟩ := Branching.compile _ _
    (Live.Branch.OneRoute.finite_choice (Branching.keys Q Γ).items.length
      (Live.width (Branching.keys Q Γ)))
    ((Branching.label_finitary z).map sign).toLocal
  refine ⟨n, i, D, fun δ q₀ => ?_⟩
  obtain ⟨a, b, d, h⟩ := Branching.start_code (fun _ => δ) q₀
  refine ⟨a, b, d, fun x => ⟨_, h x, ?_⟩⟩
  have reads {t : Term} (r : Reach (Bridge.fromT (Branching.start (fun _ => δ) q₀ x)) t)
      (y : Word) := (spec t y).trans (Branching.spells_ends (Branching.agree z sign r) y)
  have seen (t : Term) (k : ℕ) :
      (Branching.path (Live.Branch.OneRoute.nextPort (Branching.keys Q Γ).items.length
        (Live.width (Branching.keys Q Γ))) k (Bridge.toT t)).isSome = true ↔
      Live.Branch.Raw.view (Branching.keys Q Γ) (Bridge.toT t) (List.replicate k false) := by
    rw [Live.Branch.OneRoute.nextPort, Branching.path_walk]; rfl
  refine ⟨fun t y r e => ?_, fun y e => ?_, fun y e g g0 c => ?_⟩
  · obtain ⟨k, v, e⟩ := (reads r y).mp e
    exact ⟨⟨k, e⟩, fun u s => (reads (r.trans s) y).mpr
      ⟨k, (seen u k).mpr (Branching.V_mono r s ((seen t k).mp v)), e⟩⟩
  · obtain ⟨k, e⟩ := e
    obtain ⟨N, h⟩ := Branching.V_eventually (M := fun _ => δ) (q := q₀) (x := x)
      (List.replicate k false)
    exact ⟨N, fun n hn t r => (reads (Branching.through_reach r) y).mpr
      ⟨k, (seen t k).mpr (h n hn t r), e⟩⟩
  · obtain ⟨k, e⟩ := e
    obtain ⟨n, h⟩ := Branching.V_cofinal (M := fun _ => δ) (q := q₀) (x := x)
      (List.replicate k false) g0 c
    exact ⟨n, fun j hj => (reads (g0 ▸ reach_seq c.1 (Nat.zero_le j)) y).mpr
      ⟨k, (seen _ k).mpr (h j hj), e⟩⟩

/-! ## Theorem 4 -/

theorem latch_locked (y : Config (Fin 3) Unit) (h : y.1 ≠ 0) (w : Word) :
    (latch.tree y w).1 = y.1 := by
  induction w generalizing y with
  | nil => rfl
  | cons b w ih =>
    have e : (latch.move b y).1 = y.1 := by simp [Machine.move, latch, h]
    change (latch.tree (latch.move b y) w).1 = _
    rw [ih _ (by rwa [e]), e]

theorem theorem4 : Theorem4 := by
  rintro X R conf A D ⟨ha, hb, hc⟩
  obtain ⟨t, rt, et⟩ := ha false
  obtain ⟨u, ru, eu⟩ := ha true
  obtain ⟨v, tv, uv⟩ := conf _ _ _ rt ru
  obtain ⟨r, vr, dr⟩ := hb v (rt.trans tv)
  obtain ⟨z, ez⟩ := Option.isSome_iff_exists.mp dr
  obtain ⟨w, hw⟩ := hc t r _ z rt (tv.trans vr) et ez
  obtain ⟨w', hw'⟩ := hc u r _ z ru (uv.trans vr) eu ez
  have h := latch_locked (latch.move false latchStart) (by decide) w
  have h' := latch_locked (latch.move true latchStart) (by decide) w'
  rw [hw] at h
  rw [hw', h] at h'
  exact absurd h' (by decide)

/-! ## Proposition 5 -/

namespace CopyingRule
variable {q : ℕ} (R : CopyingRule q)

theorem quiet_root {t : Term} (h : R.quiet t = true) : R.active t = false := by
  cases t <;> simp_all [quiet]

theorem quiet_round {t : Term} (h : R.quiet t = true) : R.round t = t := by
  have still {t : Term} (h : R.active t = false) : R.replace t = t := by
    rw [active, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
    rw [replace, h]; rfl
  cases t with
  | s => exact still (R.quiet_root h)
  | app l r =>
    have := h
    simp only [quiet, Bool.and_eq_true] at this
    rw [round, this.1.2, this.2]
    exact still (R.quiet_root h)

theorem quiet_rounds {t : Term} (h : R.quiet t = true) (n : ℕ) : R.round^[n] t = t :=
  Function.iterate_fixed (R.quiet_round h) n

/-- A pattern with a hole keeps the copied term. A pattern without holes ignores it. -/
theorem fill_busy (P : Pattern) (h : P.HasHole) {t : Term} (b : R.quiet t = false) :
    R.quiet (P.fill t) = false := by
  induction P with
  | hole => exact b
  | s => exact h.elim
  | app l r ih jh =>
    rcases h with h | h
    · simp [Pattern.fill, quiet, ih h]
    · simp [Pattern.fill, quiet, jh h]

theorem fill_const (P : Pattern) (h : ¬ P.HasHole) (t u : Term) : P.fill t = P.fill u := by
  induction P with
  | hole => exact (h trivial).elim
  | s => rfl
  | app l r ih jh =>
    rw [Pattern.HasHole, not_or] at h
    rw [Pattern.fill, Pattern.fill, ih h.1, jh h.2]

theorem active_busy {t : Term} (h : R.active t = true) : R.quiet t = false := by
  cases t <;> simp [quiet, h]

theorem replace_active {t : Term} (h : R.active t = true) :
    ∃ P, R.tree (R.label.run t) = some P ∧ R.replace t = P.fill t := by
  obtain ⟨P, e⟩ := Option.isSome_iff_exists.mp h
  exact ⟨P, e, by rw [replace, e]; rfl⟩

/-- A term with an active subterm keeps one. -/
theorem busy_round {t : Term} (h : R.quiet t = false) : R.quiet (R.round t) = false := by
  have site {t : Term} (h : R.active t = true) : R.quiet (R.replace t) = false := by
    obtain ⟨P, e, k⟩ := R.replace_active h
    rw [k]; exact R.fill_busy P (R.copies _ _ e) (R.active_busy h)
  induction t with
  | s => exact site (by simpa [quiet] using h)
  | app l r ih jh =>
    rw [round]
    split
    · next k =>
      rw [Bool.and_eq_true] at k
      exact site (by simpa [quiet, k.1, k.2] using h)
    · next k =>
      rw [Bool.and_eq_true, not_and_or, Bool.not_eq_true, Bool.not_eq_true] at k
      rcases k with k | k
      · simp [quiet, ih k]
      · simp [quiet, jh k]

/-- Above an active subterm the rounds act on the two children separately. -/
theorem busy_rounds {l r : Term} (h : R.quiet l = false ∨ R.quiet r = false) (n : ℕ) :
    R.round^[n] (app l r) = app (R.round^[n] l) (R.round^[n] r) := by
  induction n generalizing l r with
  | zero => rfl
  | succ n ih =>
    have e : R.round (app l r) = app (R.round l) (R.round r) := by
      rw [round, ite_eq_right (by rcases h with h | h <;> simp [h])]
    rw [Function.iterate_succ_apply, e, ih (h.imp R.busy_round R.busy_round)]
    rfl

/-- `t` is active and no proper subterm is. -/
def Site (t : Term) : Prop := R.active t = true ∧
  ∀ l r, t = app l r → R.quiet l = true ∧ R.quiet r = true

theorem site_round {t : Term} (h : R.Site t) : R.round t = R.replace t := by
  cases t with
  | s => rfl
  | app l r => rw [round, (h.2 _ _ rfl).1, (h.2 _ _ rfl).2]; rfl

variable {k : ℕ} (a : Test k)

/-- The label of `t` in the product of the two automata. -/
def tag (t : Term) : Fin q × Fin k := (R.label.run t, a.run t)

/-- After `n` rounds the label of a site depends only on `n` and on its label now. -/
theorem site_label (n : ℕ) {t u : Term} (ht : R.Site t) (hu : R.Site u)
    (e : R.tag a t = R.tag a u) :
    R.tag a (R.round^[n] t) = R.tag a (R.round^[n] u) := by
  induction n with
  | zero => exact e
  | succ n ih =>
    obtain ⟨P, p, ep⟩ := R.replace_active ht.1
    obtain ⟨P', p', ep'⟩ := R.replace_active hu.1
    have same : P = P' := by
      have := congrArg Prod.fst e
      simp only [tag] at this
      rw [this, p'] at p
      exact (Option.some.inj p).symm
    subst same
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, R.site_round ht,
      R.site_round hu, ep, ep']
    clear p p' ep ep'
    induction P with
    | hole => exact ih
    | s => rfl
    | app l r il ir =>
      by_cases h : (Pattern.app l r).HasHole
      · have busy {t} (ht : R.Site t) : R.quiet (l.fill t) = false ∨ R.quiet (r.fill t) = false :=
          h.imp (fun h => R.fill_busy l h (R.active_busy ht.1))
            (fun h => R.fill_busy r h (R.active_busy ht.1))
        rw [Pattern.fill, Pattern.fill, R.busy_rounds (busy ht), R.busy_rounds (busy hu)]
        have x := Prod.ext_iff.mp il
        have y := Prod.ext_iff.mp ir
        simp only [tag] at x y
        simp only [tag, Test.run, x.1, x.2, y.1, y.2]
      · rw [fill_const _ h t u]

open Classical in
/-- The map from labels to labels that describes `n` rounds on sites. -/
noncomputable def effect (n : ℕ) (x : Fin q × Fin k) : Fin q × Fin k :=
  if h : ∃ t, R.Site t ∧ R.tag a t = x then R.tag a (R.round^[n] h.choose) else x

theorem effect_site (n : ℕ) {t : Term} (h : R.Site t) :
    R.effect a n (R.tag a t) = R.tag a (R.round^[n] t) := by
  have ex : ∃ u, R.Site u ∧ R.tag a u = R.tag a t := ⟨t, h, rfl⟩
  rw [effect, dite_eq_left ex]
  exact R.site_label a n ex.choose_spec.1 h ex.choose_spec.2

abbrev Label (q k : ℕ) := (Fin q × Fin k) × Bool × (Fin q × Fin k)

/-- For a fixed map `π`: the label now, whether an active subterm has occurred,
and the label that is computed with `π` at the sites. -/
def finish (π : Fin q × Fin k → Fin q × Fin k) (x : Fin q × Fin k) : Label q k :=
  if (R.tree x.1).isSome then (x, true, π x) else (x, false, x)

def join (π : Fin q × Fin k → Fin q × Fin k) (u v : Label q k) : Label q k :=
  let x := (R.label.fork u.1.1 v.1.1, a.fork u.1.2 v.1.2)
  if u.2.1 || v.2.1 then
    (x, true, (R.label.fork u.2.2.1 v.2.2.1, a.fork u.2.2.2 v.2.2.2))
  else R.finish π x

def scan (π : Fin q × Fin k → Fin q × Fin k) : Term → Label q k
  | .s => R.finish π (R.tag a .s)
  | .app l r => R.join a π (scan π l) (scan π r)

theorem scan_eq (n : ℕ) (t : Term) :
    R.scan a (R.effect a n) t = (R.tag a t, !R.quiet t, R.tag a (R.round^[n] t)) := by
  have done (t : Term) (inner : ∀ l r, t = app l r → R.quiet l = true ∧ R.quiet r = true)
      (qu : R.quiet t = !R.active t) :
      R.finish (R.effect a n) (R.tag a t) = (R.tag a t, !R.quiet t, R.tag a (R.round^[n] t)) := by
    by_cases h : R.active t = true
    · have h' : (R.tree (R.tag a t).1).isSome = true := h
      rw [finish, ite_eq_left h', R.effect_site a n ⟨h, inner⟩, qu, h]; rfl
    · have h' : ¬ (R.tree (R.tag a t).1).isSome = true := h
      rw [Bool.not_eq_true] at h
      have still : R.quiet t = true := by rw [qu, h]; rfl
      rw [finish, ite_eq_right h', R.quiet_rounds still, still]; rfl
  induction t with
  | s => exact done s (fun _ _ h => Term.noConfusion h) (by simp [quiet])
  | app l r ih jh =>
    rw [scan, ih, jh, join]
    by_cases h : R.quiet l = true ∧ R.quiet r = true
    · simp only [h.1, h.2, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      exact done (app l r) (fun _ _ e => by injection e with e₁ e₂; exact e₁ ▸ e₂ ▸ h)
        (by simp [quiet, h.1, h.2])
    · rw [not_and_or, Bool.not_eq_true, Bool.not_eq_true] at h
      have b : ((!R.quiet l) || (!R.quiet r)) = true := by rcases h with h | h <;> simp [h]
      have c : R.quiet (app l r) = false := by rcases h with h | h <;> simp [quiet, h]
      simp only [b, ↓reduceIte, c, R.busy_rounds h]
      rfl

theorem orbit_regular {𝒜 : Term → Prop} (h : Regular 𝒜) :
    Regular fun t => ∃ n, 𝒜 (R.round^[n] t) := by
  obtain ⟨k, a, accept, ok⟩ := h
  refine regular_of (K := (Fin q × Fin k → Fin q × Fin k) → Label q k)
    (fun t π => R.scan a π t) (fun u v π => R.join a π (u π) (v π))
    (fun u => ∃ n, accept (u (R.effect a n)).2.2.2 = true) (fun _ _ => rfl) fun t => ?_
  simp only [scan_eq, ← ok]
  rfl

end CopyingRule

/-- Membership in a regular set is decidable, given the code of the term. -/
theorem regular_decidable {P : Term → Prop} (h : Regular P) :
    ComputablePred fun w : Word => ∃ t, code t = w ∧ P t := by
  obtain ⟨q, a, accept, ok⟩ := h
  have reg : TwoScans.Automata.Regular fun t => P (Bridge.fromT t) := by
    refine ⟨Fin q, inferInstance, ⟨a.leaf, a.fork⟩, accept, fun t => ?_⟩
    refine Iff.trans ?_ (ok _)
    suffices e : TwoScans.Automata.Fold.run ⟨a.leaf, a.fork⟩ t = a.run (Bridge.fromT t) by rw [e]
    induction t with
    | s => rfl
    | app l r ih jh => simp only [TwoScans.Automata.Fold.run, Bridge.fromT, Test.run, ih, jh]
  refine ((Shield.Universal.Copier.coded_pr reg).computablePred).of_eq fun w => ?_
  constructor
  · rintro ⟨t, e, p⟩
    exact ⟨Bridge.fromT t, by rw [← Bridge.code_to, Bridge.to_from, e], p⟩
  · rintro ⟨t, e, p⟩
    refine ⟨Bridge.toT t, by rw [Bridge.code_to, e], ?_⟩
    change P (Bridge.fromT (Bridge.toT t))
    rwa [Bridge.from_to]

theorem proposition5 : Proposition5 := fun _ R _ h =>
  ⟨R.orbit_regular h, regular_decidable (R.orbit_regular h)⟩

end StandardS

#print axioms StandardS.theorem1
#print axioms StandardS.addendum
#print axioms StandardS.corollary2
#print axioms StandardS.theorem3
#print axioms StandardS.theorem4
#print axioms StandardS.confluence
#print axioms StandardS.proposition5
#print axioms StandardS.orders
#print axioms StandardS.reader_regular
