import DepthRawAll

/-!
For a deterministic source, all visible labels at a common depth agree.
Choose a deepest path by a bottom-up traversal, breaking ties to the left.
A single raw step may expose several times. The chosen path always contains
the entire earlier trace, even when the path itself changes.
-/
namespace Live.Branch.Raw.Uniform.Deterministic
open TwoScans TwoScans.Term DirectMemory Shield
open MultiwayObstruction (Reach)
open MultiwayChain (full develops full_cofinal)
open DepthS.Branch (Machine₂)
open DepthS.Branch.Machine₂ (point)
open DirectTerminal (clock)

variable {q k : Nat} {s₀ t u : Term} {w : History} {g : Nat → Term}

/-- Includes ordinary single steps as well as finite batches of them. -/
def Rounds (t : Term) (g : Nat → Term) :=
  g 0=t ∧ ∀ i, Reach (g i) (g (i+1))

theorem Rounds.segment (h : Rounds t g) {i j : Nat} (le : i≤j) : Reach (g i) (g j) := by
  induction le with
  | refl => exact .refl
  | step _ ih => exact ih.trans (h.2 _)

theorem Rounds.reached (h : Rounds t g) (j : Nat) : Reach t (g j) := by
  rw [← h.1]
  exact h.segment (Nat.zero_le _)

theorem raw (p : Path t g) : Rounds t g :=
  ⟨p.1,fun i => .single (p.2 i)⟩

theorem repeated (t : Term) : Rounds t (full t) ∧ DevelopmentFair (full t) :=
  ⟨⟨rfl,fun i => develops (Nat.le_succ i)⟩,fun i => ⟨i+1,Nat.le_succ i,.refl⟩⟩

/-- A fair continuation from any reduct eventually overtakes every
reachable term, including terms on other paths. -/
theorem overtake (r : Reach s₀ t) (p : Rounds t g) (f : DevelopmentFair g)
    (a : Reach s₀ u) : ∃ n, ∀ j≥n, Reach u (g j) := by
  obtain ⟨v,l,b⟩ := MultiwayObstruction.confluent r a
  obtain ⟨i,h⟩ := full_cofinal l
  obtain ⟨n,d⟩ := catch_up f i
  rw [p.1] at d
  exact ⟨n,fun _ e => b.trans (h.trans (d.trans (p.segment e)))⟩

abbrev Picture := Image (Option Label)
def nonempty (I : Picture) := (I.lookup []).isSome

/-- The selected word, with the empty word as fallback for an empty tree. -/
def deepest : Picture → History
  | .empty => []
  | .node _ l r =>
    let a := deepest l
    let b := deepest r
    if nonempty l then
      if nonempty r && a.length < b.length then true :: b else false :: a
    else if nonempty r then true :: b else []

theorem picked (I : Picture) (h : nonempty I=true) :
    (I.lookup (deepest I)).isSome=true := by
  induction I with
  | empty => contradiction
  | node y l r il ir =>
    rw [deepest]
    split
    · split
      · rename_i e; exact ir (Bool.and_eq_true _ _ |>.mp e).1
      · exact il (by assumption)
    · split
      · exact ir (by assumption)
      · rfl

theorem root_of_hit {I : Picture} (h : (I.lookup w).isSome=true) : nonempty I=true := by
  cases I
  · cases w <;> contradiction
  · rfl

theorem maximal (I : Picture) (h : (I.lookup w).isSome=true) :
    w.length ≤ (deepest I).length := by
  induction I generalizing w with
  | empty => cases w <;> contradiction
  | node y l r il ir =>
    cases w with
    | nil => exact Nat.zero_le _
    | cons b w =>
      cases b
      · have key : (l.lookup w).isSome=true := h
        rw [deepest,ite_eq_left (root_of_hit key)]
        split
        · rename_i e
          exact Nat.succ_le_succ ((il key).trans (le_of_lt (of_decide_eq_true
            (Bool.and_eq_true _ _ |>.mp e).2)))
        · exact Nat.succ_le_succ (il key)
      · have key : (r.lookup w).isSome=true := h
        simp only [deepest, root_of_hit key, Bool.true_and, decide_eq_true_eq]
        split
        · split
          · exact Nat.succ_le_succ (ir key)
          · exact Nat.succ_le_succ ((ir key).trans (le_of_not_gt (by assumption)))
        · exact Nat.succ_le_succ (ir key)

def time (t : Term) := (deepest (decode t)).length

/-- A total single-label projection. The fallback is unreachable on
every compiled input and every one of its reducts. -/
def now (t : Term) : Label :=
  (readAt t (deepest (decode t))).getD
    (.of 0 0 (point (⟨⟨default,true⟩,[],[]⟩ : Tape (Letters 0) (Letters 0))))

/-- Query any earlier time on the same path. -/
def earlier (t : Term) (i : Nat) :=
  if i ≤ time t then readAt t ((deepest (decode t)).take i) else none

variable (δ : Letters q → Letters k → Instruction (Letters q) (Letters k))
variable (x : Tape (Letters q) (Letters k))

def duplicate : Machine₂ (Letters q) (Letters k) where
  states := alphabet q
  symbols := alphabet k
  delta := fun _ => δ
  blank := default
  label := fun _ _ _ => .bad

def start := input (duplicate δ) x

def trace (i : Nat) : Label :=
  Label.of q k (clock (fun y => (duplicate δ).move y false) i (point x))

theorem depth_only (w : History) : state (duplicate δ) x w = trace δ x w.length := by
  unfold state trace
  generalize point x = y
  induction w generalizing y with
  | nil => rfl
  | cons b w ih => exact ih ((duplicate δ).move y b)

theorem all_labels (r : Reach (start δ x) t) (v : present t w) :
    readAt t w=some (trace δ x w.length) := by
  rw [sound_all (duplicate δ) rfl x r v, depth_only]

theorem selected (r : Reach (start δ x) t) : present t (deepest (decode t)) :=
  picked _ ((at_initial (duplicate δ) x _ r []).mpr rfl)

theorem current (r : Reach (start δ x) t) :
    now t=trace δ x (time t) ∧ readAt t (deepest (decode t))=some (now t) := by
  have h := all_labels δ x r (selected δ x r)
  simp only [now,h,Option.getD_some,time,and_self]

theorem prefix_exact (r : Reach (start δ x) t) (i : Nat) :
    earlier t i=if i ≤ time t then some (trace δ x i) else none := by
  unfold earlier
  split
  · rename_i h
    unfold time at h
    have a := selected δ x r
    have b := ancestor (duplicate δ) x r ((deepest (decode t)).take i)
      ((deepest (decode t)).drop i) (by rwa [List.take_append_drop])
    rw [all_labels δ x r b,List.length_take,min_eq_left h]
  · rfl

theorem monotone (r : Reach (start δ x) t) (a : Reach t u) : time t≤time u :=
  maximal _ (persistent (duplicate δ) x r a _ (selected δ x r))

theorem initial : time (start δ x)=0 := by
  have h := selected δ x (t:=start δ x) .refl
  have eq := (initial_only _ _ _ _ _).mp ((location ..).mp h)
  rw [time,eq]; rfl

theorem progress (r : Reach (start δ x) t) (p : Rounds t g) (f : DevelopmentFair g)
    (N : Nat) : ∃ n, ∀ j≥n, N≤time (g j) ∧
      ∀ i≤N, earlier (g j) i=some (trace δ x i) := by
  let w := List.replicate N false
  obtain ⟨u,a,b⟩ := cofinal (keys q k) (duplicate δ).delta default x .refl [w]
  have v := (location ..).mpr ((read_visible _ _ _ _ a w).mpr (b w (by simp)))
  obtain ⟨n,d⟩ := overtake r p f (wrap_reach (q:=q) (k:=k) a)
  refine ⟨n,fun j l => ?_⟩
  have le : N ≤ time (g j) := by
    have b := maximal _ (persistent (duplicate δ) x (wrap_reach a) (d j l) w v)
    simpa [time,w] using b
  exact ⟨le,fun i h => by rw [prefix_exact δ x (r.trans (p.reached j)),ite_eq_left (h.trans le)]⟩

/-- The same total reader is sound on every raw reduct. Every fair
continuation and, explicitly, repeated complete developments from any
such reduct expose every finite trace prefix permanently. -/
theorem all_orders :
    time (start δ x)=0 ∧
    ∀ t, Reach (start δ x) t →
      now t=trace δ x (time t) ∧
      readAt t (deepest (decode t))=some (now t) ∧
      (∀ w, present t w → w.length≤time t ∧ readAt t w=some (trace δ x w.length)) ∧
      (∀ i, earlier t i=if i≤time t then some (trace δ x i) else none) ∧
      (∀ u, Reach t u → time t≤time u) ∧
      (∀ g, Path t g → DevelopmentFair g → ∀ N, ∃ n, ∀ j≥n, N≤time (g j) ∧
        ∀ i≤N, earlier (g j) i=some (trace δ x i)) ∧
      (∀ N, ∃ n, ∀ j≥n, N≤time (full t j) ∧
        ∀ i≤N, earlier (full t j) i=some (trace δ x i)) :=
  ⟨initial δ x,fun _ r => ⟨(current δ x r).1,(current δ x r).2,
    fun _ h => ⟨maximal _ h,all_labels δ x r h⟩,prefix_exact δ x r,fun _ h => monotone δ x r h,
    fun _ p f => progress δ x r (raw p) f,progress δ x r (repeated _).1 (repeated _).2⟩⟩

end Live.Branch.Raw.Uniform.Deterministic
