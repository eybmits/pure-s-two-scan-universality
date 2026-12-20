import StandardSpec
import LinearUniversality
import LiveRegularTarget

namespace StandardS
open Term

theorem fixed {t} (h : normal t = true) : inner t = t := by
  cases t with
  | s => rfl
  | app l r =>
    simp only [normal,Bool.and_eq_true,Option.isNone_iff_eq_none] at h
    simp [inner,h.1.1,h.1.2,h.2]

theorem inner_maximal : Maximal inner := by
  refine ⟨rfl,fun l r => ?_⟩
  rw [inner]
  split
  · next both =>
    obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp both
    cases fire l r with
    | none => exact .inr ⟨by rw [fixed a,fixed b]; rfl,fun _ _ => rfl⟩
    | some => exact .inl rfl
  · next no =>
    exact .inr ⟨rfl,fun a b => (no (by simp [a,b])).elim⟩

theorem outer_maximal : Maximal outer := by
  refine ⟨rfl,fun l r => ?_⟩
  rw [outer]
  cases fire l r with
  | none => exact .inr ⟨rfl,fun _ _ => rfl⟩
  | some => exact .inl rfl

namespace Bridge
abbrev T := TwoScans.Term
abbrev R := MultiwayObstruction.Reach
open TwoScans.Frames (root nf)
open Shield (Only Dark Sweep)

def toT : Term → T
  | s => .s
  | app l r => .app (toT l) (toT r)

def fromT : T → Term
  | .s => s
  | .app l r => app (fromT l) (fromT r)

@[simp] theorem to_from (t : T) : toT (fromT t) = t := by
  induction t <;> simp [toT,fromT, *]

@[simp] theorem from_to (t : Term) : fromT (toT t) = t := by
  induction t <;> simp [toT,fromT, *]

theorem code_to (t) : Shield.Universal.code (toT t) = code t := by
  induction t <;> simp [toT,code,Shield.Universal.code, *]

theorem reach_to {t u} (h : Reach t u) : R (toT t) (toT u) := by
  refine h.lift toT ?_
  intro a b step
  induction step with
  | root => exact .root ..
  | left _ _ ih => exact .left _ ih
  | right _ _ ih => exact .right _ ih

theorem reach_from {t u} (h : R t u) : Reach (fromT t) (fromT u) := by
  refine h.lift fromT ?_
  intro a b step
  induction step with
  | root => exact .root ..
  | left _ _ ih => exact .left _ ih
  | right _ _ ih => exact .right _ ih

theorem root_to (l r) : (fire l r).map toT = root (toT l) (toT r) := by
  match l with
  | s | app s _ | app (app s _) _ | app (app (app _ _) _) _ => rfl

theorem normal_to (t) : normal t = nf (toT t) := by
  induction t with
  | s => rfl
  | app l r ih jh =>
    rw [normal,toT,nf,← root_to,ih,jh]
    cases fire l r <;> rfl

theorem develop_to (t) : toT (develop t) = MultiwayObstruction.develop (toT t) := by
  match t with
  | s => rfl
  | app (app (app s x) y) z =>
    rw [develop,toT,toT,toT,develop_to x,develop_to y,develop_to z]; rfl
  | app s r => rw [develop,toT,develop_to r]; rfl; simp
  | app (app s x) r =>
    rw [develop,toT,develop_to (app s x),develop_to r]; rfl; simp
  | app (app (app (app h x) y) z) r =>
    rw [develop,toT,develop_to (app (app (app h x) y) z),develop_to r]; rfl; simp

variable {f : Term → Term}

def lift (f : Term → Term) (t : T) := toT (f (fromT t))

theorem node (h : Maximal f) (l r : T) :
    root l r = some (lift f (.app l r)) ∨
    (lift f (.app l r) = .app (lift f l) (lift f r) ∧
      (nf l = true → nf r = true → root l r = none)) := by
  have move := root_to (fromT l) (fromT r)
  rw [to_from,to_from] at move
  rcases h.2 (fromT l) (fromT r) with e|⟨e,g⟩
  · rw [e] at move; exact .inl move.symm
  refine .inr ⟨congrArg toT e,fun nl nr => ?_⟩
  rw [g (by rwa [normal_to,to_from]) (by rwa [normal_to,to_from])] at move
  exact move.symm

theorem steps (h : Maximal f) (t) : R t (lift f t) := by
  induction t with
  | s =>
    change R .s (toT (f s))
    rw [h.1]; exact .refl
  | app l r ih jh =>
    rcases node h l r with root|⟨e,_⟩
    · exact .single (TwoScans.Frames.root_sound root)
    rw [e]; exact MultiwayCuts.pair_reach ih jh

theorem both (h : Maximal f) {l r : T} (d : Dark l) :
    lift f (.app l r) = .app (lift f l) (lift f r) := by
  rcases node h l r with fire|⟨e,_⟩
  · unfold root at fire
    split at fire
    · exact (Shield.pair_cold _ _ d).elim
    · contradiction
  exact e

theorem still {t : T} (h : Maximal f) (k : ∀ u, TwoScans.Step t u → u = t) :
    lift f t = t := by
  suffices ∀ u, R t u → u = t from this _ (steps h _)
  intro u e
  induction e with
  | refl => rfl
  | tail _ step ih => exact k _ (ih ▸ step)

theorem forced (h : Maximal f) {a b} (k : Only a b) : lift f a = b := by
  induction a generalizing b with
  | s => cases k.1
  | app l r ih jh =>
    rcases node h l r with fire|⟨e,skip⟩
    · exact k.2 _ (TwoScans.Frames.root_sound fire)
    rw [e]
    have active : (∃ u, TwoScans.Step l u) ∨ ∃ v, TwoScans.Step r v := by
      by_contra absent
      have nl := (TwoScans.Frames.nf_iff_normal l).mpr fun u st => absent (.inl ⟨u,st⟩)
      have nr := (TwoScans.Frames.nf_iff_normal r).mpr fun v st => absent (.inr ⟨v,st⟩)
      exact Shield.fixed_step (by simp [nf,skip nl nr,nl,nr]) k.1
    rcases active with ⟨u,st⟩|⟨v,st⟩
    · have eq := k.2 _ (.left r st)
      have hl := ih ⟨st,fun _ a => (TwoScans.Term.app.inj ((k.2 _ (.left r a)).trans eq.symm)).1⟩
      have hr : lift f r = r :=
        still h (fun _ a => (TwoScans.Term.app.inj ((k.2 _ (.right l a)).trans eq.symm)).2)
      rw [hl,hr,eq]
    · have eq := k.2 _ (.right l st)
      have hl : lift f l = l :=
        still h (fun _ a => (TwoScans.Term.app.inj ((k.2 _ (.left r a)).trans eq.symm)).1)
      have hr := jh ⟨st,fun _ a => (TwoScans.Term.app.inj ((k.2 _ (.right l a)).trans eq.symm)).2⟩
      rw [hl,hr,eq]

def sweep (h : Maximal f) : Sweep := ⟨lift f,steps h,forced h,both h⟩

theorem sweep_eq (h : Maximal f) (n) (t) :
    (sweep h).atTime n (toT t) = toT (f^[n] t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [Sweep.atTime,Function.iterate_succ_apply,←ih]
    simp [sweep,lift]

theorem legitimate (h : Maximal f ∨ f = develop) (t : Term) : Reach t (f t) := by
  suffices R (toT t) (toT (f t)) by simpa using reach_from this
  rcases h with hf | rfl
  · simpa only [lift,from_to] using steps hf (toT t)
  rw [develop_to]
  exact MultiwayObstruction.parallel_steps (MultiwayObstruction.Parallel.same _).triangle

end Bridge
end StandardS
