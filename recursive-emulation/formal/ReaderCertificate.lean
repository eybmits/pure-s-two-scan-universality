import LinearUniversality
import TimeOrbit
import LiveRegularTarget
import HeadOrder

/-! The stream observer sees only the protected projection. Its word
appears by a deadline stated in physical source ticks. -/
namespace Live.Reader
open TwoScans TwoScans.Term TwoScans.Automata Turing
open DirectCertified (symbols)
open Live.Universal (seed)
open Live.Stream (traceAt reports frame lamp follow)
open DirectTerminal (extend)
open Live.Stream (source)
open DirectPost (instruction)
open Shield.Universal (TM code)
variable {P : Type} [FinStates P] [DecidableEq P]
variable {t u : Term}

theorem lamp_prune (P : Type) [FinStates P] [DecidableEq P] (e : prune t = prune u) :
    lamp P t = lamp P u := by
  have eq : Stream.lit P t = Stream.lit P u := by
    funext k
    unfold Stream.lit
    have r := Flow.Tracks.respects
      (Flow.Tracks.path (alarmPath ((symbols P).items.idxOf k))) e
    simpa using congrArg Option.isSome r
  rw [lamp,lamp,eq]

theorem trace_prune (P : Type) [FinStates P] [DecidableEq P] (e : prune t = prune u) :
    traceAt P t = traceAt P u := by
  funext i
  have h : (iter (follow P) i t).map prune = (iter (follow P) i u).map prune :=
    iter_prune _ _ _ e
  unfold traceAt
  cases a : iter (follow P) i t <;> cases b : iter (follow P) i u <;>
    simp [a,b] at h ⊢
  exact lamp_prune P h

variable [Inhabited P] (M : TM P) (p x y : Word)

/-- i is the time of the signal, followed by the leading one, the
reversed payload and the terminating blank. -/
theorem by_deadline (s : Shield.Sweep) (i t : Nat)
    (out : Stream.Matches (source M (Stream.origin P p x))
      (List.replicate i Stream.Token.go ++ frame y))
    (time : Timing.deadline P (i+y.length+2) ≤ t) :
    reports P (s.atTime t (seed M p x)) y := by
  refine ⟨i,fun j a hj => ?_⟩
  have bound : j < (List.replicate i Stream.Token.go ++ frame y).length := by
    by_contra! h
    rw [List.getElem?_eq_none h] at hj
    contradiction
  simp [frame] at bound
  exact (Timing.stream (extend (instruction M)) (Stream.origin P p x)
    s (i+y.length+2) t time j (by omega)).trans (out j a hj)

set_option linter.style.haveILetI false in
theorem certificate :
    ∃ (P : Type) (fp : FinStates P) (dp : DecidableEq P)
      (st : Inhabited P) (M : @TM0.Machine UniversalPost.Cell P st),
      letI := fp; letI := dp; letI := st
      ∃ (I Q : Type) (_ : FinStates I) (_ : FinStates Q) (m : Machine I Q),
        Solves m (seed M) ∧
        (∀ t u, prune t = prune u → (m.run t).1 = (m.run u).1) ∧
        (∃ (a : Word) (d : Bool → Word), ∀ p : Word, ∃ b : Word, ∀ x : Word,
          code (seed M p x) = a ++ x.reverse.flatMap d ++ b) ∧
        (∀ p x y i t (s : Shield.Sweep),
          Stream.Matches (source M (Stream.origin P p x))
            (List.replicate i Stream.Token.go ++ frame y) →
          Timing.deadline P (i+y.length+2) ≤ t →
          (m.run (s.atTime t (seed M p x))).1 = some y) ∧
        (∀ p x i, (m.run (HeadOrder.run (seed M p x) i)).1 = none) := by
  obtain ⟨P,fp,dp,st,M,I,Q,fi,fq,m,read,sol⟩ := main
  letI := fp
  letI := dp
  letI := st
  refine ⟨P,fp,dp,st,M,I,Q,fi,fq,m,sol,?_,LiveRegularTarget.layout M,?_,?_⟩
  · intro t u e
    have eq (w : Word) : (m.run t).1 = some w ↔ (m.run u).1 = some w := by
      simp only [read,reports,trace_prune P e]
    cases a : (m.run t).1 with
    | some w => exact ((eq w).mp a).symm
    | none =>
      cases b : (m.run u).1 with
      | none => rfl
      | some w => exact a.symm.trans ((eq w).mpr b)
  · intro p x y i t s out time
    exact (read _ _).mpr (by_deadline M p x y s i t out time)
  · intro p x i
    cases e : (m.run (HeadOrder.run (seed M p x) i)).1 with
    | none => rfl
    | some w => exact ((HeadOrder.no_stream M p x i w) ((read _ _).mp e)).elim
end Live.Reader
