import StreamLamps

/-! Single-contraction, leftmost-outermost reduction starves the Live
construction. This concerns the specific seed and the specified port
readers. Parallel outermost is a different schedule. -/
namespace Live.HeadOrder
open TwoScans TwoScans.Term TwoScans.Frames
open DirectMemory MultiwayFork DirectS Shield
open MultiwayObstruction (Reach)
local infixl:70 " ⋄ " => Term.app

/-- Try the root, then the left subtree, and only then the right subtree.
Each successful call contracts exactly one ordinary S redex. -/
def contract : Term → Option Term
  | s => none
  | app l r =>
    match root l r with
    | some u => some u
    | none =>
      match contract l with
      | some v => some (v ⋄ r)
      | none => (contract r).map (app l)

theorem sound {t u : Term} (e : contract t = some u) : Step t u := by
  induction t generalizing u with
  | s => contradiction
  | app l r ih jh =>
    rw [contract] at e
    cases z : root l r with
    | some a =>
      rw [z] at e
      cases e
      exact root_sound z
    | none =>
      rw [z] at e
      cases i : contract l with
      | some a =>
        rw [i] at e
        cases e
        exact .left _ (ih i)
      | none =>
        rw [i] at e
        obtain ⟨_,j,rfl⟩ := Option.map_eq_some_iff.mp e
        exact .right _ (jh j)

theorem stop_iff (t : Term) : contract t = none ↔ Normal t := by
  rw [←nf_iff_normal]
  induction t with
  | s => simp [contract,nf]
  | app l r ih jh =>
    rw [contract,nf,Bool.and_eq_true,Bool.and_eq_true,←ih,←jh]
    cases root l r <;> cases contract l <;> simp

def run (t : Term) : Nat → Term
  | 0 => t
  | i+1 => (contract (run t i)).getD (run t i)

variable {t : Term}
theorem moving (dark : Dark t) : ∃ v, contract t = some v := by
  cases h : contract t with
  | some v => exact ⟨v,rfl⟩
  | none =>
    obtain ⟨v,r⟩ := dark.can_step
    exact False.elim ((stop_iff t).mp h _ r)

theorem forever (d : Dark t) (i : Nat) :
    Dark (run t i) ∧ contract (run t i) = some (run t (i+1)) := by
  have one (i : Nat) (k : Dark (run t i)) :
      contract (run t i) = some (run t (i+1)) := by
    obtain ⟨v,e⟩ := moving k
    rw [run,e]; rfl
  have k : Dark (run t i) := by
    induction i with
    | zero => exact d
    | succ i ih => exact ih.after (sound (one i ih))
  exact ⟨k,one _ k⟩

theorem frozen_right (d : Dark t) (r : Term) (i : Nat) :
    run (t ⋄ r) i = run t i ⋄ r := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨di,move⟩ := forever d i
    have skip : root (run t i) r = none := by
      generalize run t i = l at di ⊢
      cases eq : root l r with
      | none => rfl
      | some v =>
        unfold root at eq
        split at eq
        · exact False.elim (StarlingAlgebra.two_short _ _ di)
        · contradiction
    rw [run,ih,contract,skip,move]; rfl

theorem tail_run (t : Term) (n i : Nat) : run t (n+i) = run (run t n) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [←Nat.add_assoc,run,ih]; rfl

variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] (e : Store Q Γ) (h : Heap Q Γ)

/-- Exactly two contractions create the protected fork. Subsequently
the right subtree remains literally unchanged. -/
theorem split_run (i : Nat) :
    run (e.call h) (i+2) = run (cap ⋄ e.ctx h) i ⋄ e.next h := by
  rw [Nat.add_comm,tail_run]
  exact frozen_right (hot_cap (e.ctx h)) _ i

theorem active (i : Nat) :
    Step (run (e.call h) i) (run (e.call h) (i+1)) :=
  sound (forever (hot_cell _ _) i).2

private theorem quiet (i : Nat) :
    (R ⊙ₗ R) (run (e.call h) i) = none := by
  match i with
  | 0 =>
    change (R (cellG (e.enc h.focus) ⋄ cellG (e.enc h.opposite))).bind R = _
    rw [R,Live.step,cellG,ite_eq_right (pair_cold _ _)]
    rfl
  | 1 =>
    change (R (pair cap (cellG (e.enc h.opposite)) ⋄ e.ctx h)).bind R = _
    rw [R,Live.step,ite_eq_right (pair_cold _ _)]
    rfl
  | k+2 =>
    rw [split_run]
    have d := (forever (hot_cap (e.ctx h)) k).1
    rw [seqS,R,Live.step,ite_eq_left d]
    change R (cellG (e.enc h.opposite) ⋄ e.ctx h) = _
    exact ite_eq_right (pair_cold _ _)

theorem no_alarm (i j : Nat) :
    route (alarmPath j) (run (e.call h) i) = none := by
  let rest := [true,true,false,false,false] ++ hops segV j ++ [false,true,true]
  change ((R ⊙ₗ (R ⊙ₗ route rest)) (run (e.call h) i)) = _
  rw [←seq_assoc,seqS,quiet]
  rfl

theorem no_successor (i n m : Nat) :
    successor n m (run (e.call h) i) = none := by
  rw [successor,seek,seq_assoc R (R ⊙ₗ _),←seq_assoc,seqS,quiet]
  rfl

theorem no_detector (i n m : Nat) (ps : List Nat) :
    ¬ detect n m ps (run (e.call h) i) := by
  rw [detect,loop_stop (no_successor e h i n m),bell_iff]
  rintro ⟨j,_,hj⟩
  rw [no_alarm e h] at hj
  contradiction

open TwoScans.Automata Turing
open DirectTerminal DirectPost DirectOutput
open Live.Stream (lamp reports)
open DirectCertified (symbols)
open Live.Universal (seed test read outputs)
variable {P : Type} [FinStates P] [DecidableEq P] [Inhabited P]
  (M : Shield.Universal.TM P) (p x : List Bool)

private theorem all_off (i : Nat) :
    lamp P (run (seed M p x) i) = none := by
  let e := store (symbols P) (extend (instruction M)) default
  let h := Heap.initial (liftTape (start (P:=P) (BinaryInput.tape p x)))
  change lamp P (run (e.call h) i) = none
  unfold lamp
  rw [List.find?_eq_none.mpr]
  · rfl
  · intro j _
    simp [Stream.lit,no_alarm]

theorem no_stream (i : Nat) (y : List Bool) :
    ¬ reports P (run (seed M p x) i) y := by
  rintro ⟨(_|j),m⟩
  · have eq : lamp P (run (seed M p x) i) = some .start := m 0 .start rfl
    rw [all_off] at eq
    contradiction
  · rw [List.replicate_succ,List.cons_append] at m
    have eq : lamp P (run (seed M p x) i) = some .go := m 0 .go rfl
    rw [all_off] at eq
    contradiction

theorem no_read (i : Nat) : read P (run (seed M p x) i) = none := by
  let e := store (symbols P) (extend (instruction M)) default
  let x₀ := liftTape (start (P:=P) (BinaryInput.tape p x))
  let h := Heap.initial x₀
  let t := run (e.call h) i
  have r : Reach (seed M p x) t := Shield.along (p := run (e.call h)) (active e h) i
  have miss : ∀ y, y ∉ outputs P t := by
    intro y mem
    obtain ⟨j,c,q,hs,_⟩ := (Universal.outputs_iff _ _).mp mem
    cases j with
    | zero =>
      have eq : x₀ = c := query_sound (symbols P) (extend (instruction M)) default x₀ r q
      subst c
      contradiction
    | succ j =>
      obtain ⟨_,k,_⟩ := Option.bind_eq_some_iff.mp q
      change iter (successor _ _) (j+1) (run (e.call h) i) = _ at k
      rw [iter_first,no_successor] at k
      contradiction
  change (outputs P t).head? = none
  rw [List.head?_eq_none_iff]
  exact List.eq_nil_iff_forall_not_mem.mpr miss

/-- On every compiled input the leftmost-outermost computation continues
forever. Neither the original alarm and word reader nor the sequential
stream reader can return any result on this orbit. -/
theorem starvation (i : Nat) :
    let t := run (seed M p x) i
    Step t (run (seed M p x) (i+1)) ∧
    (∀ j, route (alarmPath j) t = none) ∧ (∀ n m, successor n m t = none) ∧
    ¬ test P t ∧ read P t = none ∧ (∀ y, ¬ reports P t y) := by
  let e := store (symbols P) (extend (instruction M)) default
  let h := Heap.initial (liftTape (start (P:=P) (BinaryInput.tape p x)))
  exact ⟨active e h i,no_alarm e h i,no_successor e h i,no_detector e h i _ _ _,
    no_read M p x i,no_stream M p x i⟩

/-- The fair-path hypothesis fails on this particular orbit, even on an
input where the simulated program never halts. A fair path already has
to expose the first successor. -/
theorem not_fair (tags : Tags Q Γ) (δ : Q → Γ → Instruction Q Γ)
    (blank : Γ) (x₀ : DirectMemory.Tape Q Γ) :
    ¬ DevelopmentFair (run (input tags δ blank x₀)) := by
  intro fair
  let e := store tags δ blank
  let h := Heap.initial x₀
  obtain ⟨n,k⟩ := fair_prefix tags δ blank x₀
    (p:=run (input tags δ blank x₀)) rfl (fun i => .single (active e h i)) fair 1
  obtain ⟨v,hv,_⟩ := Option.bind_eq_some_iff.mp (k n le_rfl 1 le_rfl)
  change iter (successor _ _) 1 (run (e.call h) n) = some v at hv
  rw [iter_first,no_successor] at hv
  contradiction

end Live.HeadOrder
