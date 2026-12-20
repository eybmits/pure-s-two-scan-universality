import StandardTheorem

/-! A slow comparison sweep changes only forced contractions below
protected forks. Every maximal disjoint round dominates this sweep,
including after arbitrary intervening contractions. -/
namespace StandardS
open Term Bridge
namespace Dynamic
open Shield (Only Dark Sweep)
variable {a b c d : Term}

theorem round_of_maximal {f} (h : Maximal f) (t : Term) : Round t (f t) := by
  induction t with
  | s => rw [h.1]; exact .leaf
  | app l r ih jh =>
    rcases h.2 l r with k|⟨k,g⟩
    · unfold fire at k
      split at k
      · rw [←Option.some.inj k]
        exact .contract ..
      · contradiction
    rw [k]
    exact .both g ih jh

theorem pair (l : Reach a b) (r : Reach c d) : Reach (app a c) (app b d) :=
  (l.lift (fun t => app t c) (fun _ _ h => .left c h)).trans
    (r.lift (app b) (fun _ _ h => .right b h))

theorem reachable (h : Round a b) : Reach a b := by
  induction h with
  | leaf => exact .refl
  | contract => exact .single (.root ..)
  | both _ _ _ l r => exact pair l r

theorem step_to (h : Step a b) : TwoScans.Step (toT a) (toT b) := by
  induction h with
  | root => exact .root ..
  | left _ _ ih => exact .left _ ih
  | right _ _ ih => exact .right _ ih

theorem step_from {t u : T} (h : TwoScans.Step t u) : Step (fromT t) (fromT u) := by
  induction h with
  | root => exact .root ..
  | left _ _ ih => exact .left _ ih
  | right _ _ ih => exact .right _ ih

theorem progress (h : Round a b) (busy : normal a ≠ true) :
    ∃ c, Step a c ∧ Reach c b := by
  induction h with
  | leaf => exact (busy rfl).elim
  | contract => exact ⟨_,.root ..,.refl⟩
  | @both l r l' r' skip left right ih jh =>
    by_cases nl : normal l = true
    · by_cases nr : normal r = true
      · exact (busy (by simp [normal,nl,nr,skip nl nr])).elim
      obtain ⟨v,p,q⟩ := jh nr
      exact ⟨_,.right _ p,pair (reachable left) q⟩
    obtain ⟨v,p,q⟩ := ih nl
    exact ⟨_,.left _ p,pair q (reachable right)⟩

theorem develop_round (t : Term) : Through 1 t (develop t) := by
  have triangle {x y} (h : Round x y) :
      MultiwayObstruction.Parallel (toT x) (toT y) := by
    induction h with
    | leaf => exact .leaf
    | contract => exact .fire (.same _) (.same _) (.same _)
    | both _ _ _ ih jh => exact .app ih jh
  have h := round_of_maximal outer_maximal t
  have k := MultiwayObstruction.parallel_steps (triangle h).triangle
  rw [←develop_to] at k
  exact .next (.zero .refl) h (by simpa using reach_from k)

noncomputable section
open Classical

def forced (t : T) : T := if h : ∃ u, Only t u then h.choose else t

def slow : T → T
  | .s => .s
  | .app l r => if Dark l then .app (slow l) (slow r) else forced (.app l r)

theorem slow_steps (t) : R t (slow t) := by
  induction t with
  | s => exact .refl
  | app l r ih jh =>
    rw [slow]
    split
    · exact MultiwayCuts.pair_reach ih jh
    unfold forced
    split
    · next h => exact .single h.choose_spec.1
    · exact .refl

theorem still {t : T} (k : ∀ u, TwoScans.Step t u → u = t) : slow t = t := by
  suffices ∀ u, R t u → u = t from this _ (slow_steps _)
  intro u e
  induction e with
  | refl => rfl
  | tail _ step ih => exact k _ (ih ▸ step)

theorem forced_eq {t u} (k : Only t u) : forced t = u := by
  have ex : ∃ v, Only t v := ⟨u,k⟩
  rw [forced,dite_eq_left ex]
  exact k.2 _ ex.choose_spec.1

theorem slow_only {t u} (k : Only t u) : slow t = u := by
  induction t generalizing u with
  | s => cases k.1
  | app l r ih jh =>
    rw [slow]
    split
    · next dl =>
      rcases dl.split k.1 with ⟨v,e,st⟩|⟨v,e,st⟩
      · have hl := ih ⟨st,fun _ a => (TwoScans.Term.app.inj ((k.2 _ (.left r a)).trans e)).1⟩
        have hr : slow r = r :=
          still (fun _ a => (TwoScans.Term.app.inj ((k.2 _ (.right l a)).trans e)).2)
        rw [hl,hr,e]
      · have hl : slow l = l :=
          still (fun _ a => (TwoScans.Term.app.inj ((k.2 _ (.left r a)).trans e)).1)
        have hr := jh ⟨st,fun _ a => (TwoScans.Term.app.inj ((k.2 _ (.right l a)).trans e)).2⟩
        rw [hl,hr,e]
    exact forced_eq k

def slowSweep : Sweep := ⟨slow,slow_steps,slow_only,fun h => by rw [slow,ite_eq_left h]⟩

theorem forced_caught {t : T} (path : R t (toT a)) (r : Round a b) :
    R (forced t) (toT b) := by
  by_cases ex : ∃ u, Only t u
  · have k := ex.choose_spec
    rw [forced_eq k]
    rcases k.cases' path with e|later
    · subst t
      have busy : normal a ≠ true := by
        rw [normal_to]
        exact fun h => Shield.fixed_step h k.1
      obtain ⟨_,st,later⟩ := progress r busy
      rw [←k.2 _ (step_to st)]
      exact reach_to later
    exact later.trans (reach_to (reachable r))
  rw [forced,dite_eq_right ex]
  exact path.trans (reach_to (reachable r))

theorem dominates {t : T} (path : R t (toT a)) (r : Round a b) :
    R (slow t) (toT b) := by
  induction t generalizing a b with
  | s => exact path.trans (reach_to (reachable r))
  | app l v ih jh =>
    rw [slow]
    split
    · next dark =>
      obtain ⟨x,y,eq,lx,vy⟩ := dark.cone path
      cases r with
      | leaf => contradiction
      | contract =>
        have bad := dark.future lx
        cases eq
        exact (Shield.pair_cold _ _ bad).elim
      | both _ left right =>
        cases eq
        exact MultiwayCuts.pair_reach (ih lx left) (jh vy right)
    exact forced_caught path r

theorem catches {n} (h : Through n a b) : R (slowSweep.atTime n (toT a)) (toT b) := by
  induction h with
  | zero q => exact reach_to q
  | @next n a b c d _ r q ih =>
    rw [Shield.Sweep.plus]
    exact (dominates ih r).trans (reach_to q)

open Live.Universal (seed)
open TwoScans.Automata (FinStates)
variable {I Q : Type} {q i : Nat} (e : Q ≃ Fin q) (j : I ≃ Fin i)

theorem uniform {P : Type} [FinStates P] [DecidableEq P] [Inhabited P]
    {M : Shield.Universal.TM P} {p x : Word} {m : Live.Reader.Machine I Q}
    (read : ∀ t y, (m.run t).1 = some y ↔ Live.Stream.reports P t y) {out}
    (h : Robust (convert e j m).read (fromT (seed M p x)) out) :
    Uniform (convert e j m).read (fromT (seed M p x)) out := by
  intro y hy
  obtain ⟨n,k⟩ := h.graph y |>.mpr hy
  rw [read_eq,←sweep_eq inner_maximal,to_from] at k
  obtain ⟨n,hits⟩ := (Live.Stream.via_sweep M p x y slowSweep).mp
    ⟨_,(sweep inner_maximal).later _ _,(read _ _).mp k⟩
  refine ⟨n,fun l le v path => ?_⟩
  have reached := catches path
  rw [to_from] at reached
  rw [read_eq,read]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  exact Live.Stream.stable M p x y (slowSweep.later _ _) reached (hits d)

end
end Dynamic

def DynamicClaim : Prop :=
  (∀ a b, Round a b → Reach a b) ∧
  (∀ r, Maximal r → ∀ t, Round t (r t)) ∧
  (∀ t, Through 1 t (develop t)) ∧
  ∃ (q i : Nat) (m : Reader q i) (a : Word) (d : Bool → Word),
    Regular (fun t => (m.read t).isSome = true) ∧
    (∀ n (δ : Fin n → Bool → Fin n) (b : Fin n) (A : Fin n → Bool),
      Regular (fun t => ∃ y, m.read t = some y ∧ A (y.foldl δ b) = true)) ∧
    ∀ f : Word →. Word, Partrec f ↔ ∃ b : Word, ∀ x : Word,
      ∃ t, code t = a ++ x.flatMap d ++ b ∧ Graph m.read t (f x) ∧
        Robust m.read t (f x) ∧ Uniform m.read t (f x)

theorem dynamic : DynamicClaim := by
  obtain ⟨P,fp,dp,st,M,I,Q,fi,fq,m,read,ok⟩ := Live.Reader.main
  let _ := fp
  let _ := dp
  let _ := st
  obtain ⟨a,d,lay⟩ := LiveRegularTarget.layout M
  obtain ⟨q,⟨e⟩⟩ := finite fq
  obtain ⟨i,⟨j⟩⟩ := finite fi
  refine ⟨fun _ _ => Dynamic.reachable,fun _ => Dynamic.round_of_maximal,Dynamic.develop_round,
    q,i,convert e j m,a,d,?_,?_,fun f => ⟨?_,?_⟩⟩
  · exact regular_read e j m (A:=fun u => u.isSome = true) ok.2.2.1
  · intro n δ b A
    exact regular_read e j m (A:=fun u => ∃ y, u = some y ∧ A (y.foldl δ b) = true)
      (ok.2.2.2.1 (Fin n) δ b A)
  · intro hf
    obtain ⟨p,hp⟩ := robust e j ok f hf
    obtain ⟨b,hb⟩ := lay p
    refine ⟨b,fun x => ⟨_,?_,(hp x).graph,hp x,Dynamic.uniform e j read (hp x)⟩⟩
    rw [← code_to,to_from,hb,List.reverse_reverse]
  · rintro ⟨b,hb⟩
    refine Executable.converse (convert e j m) (Executable.blocks a b d) (fun x => ?_)
    obtain ⟨t,c,g,_⟩ := hb x
    exact ⟨t,c,g⟩

end StandardS
