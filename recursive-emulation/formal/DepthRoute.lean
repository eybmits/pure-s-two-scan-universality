import DepthRace

/-! A route records real contractions and descents into one subtree.
At a descent the other subtree remains precisely at its current value.
All times in the realization theorem count individual contractions. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app

inductive Route (N : Nat) : Nat → Term → List Event → Nat → Term → Nat → Prop
  | done {p : Nat} {t : Term} : Route N p t [] p t 0
  | hop {p q : Nat} {t v u : Term} {w : List Event} {c : Nat} :
      Forced N p t v → scan t = [] → Route N p v w q u c → Route N p t w q u (c+1)
  | left {p q : Nat} {l r u : Term} {w : List Event} {c : Nat} :
      (strictL N p ∨ nf r = true) → scan r = [] →
      Route N (p+1) l w q u c → Route N p (l ⋄ r) w q u c
  | right {p q : Nat} {l r u : Term} {w : List Event} {c : Nat} :
      (priority N p = true ∨ nf l = true) → eye l = none → scan l = [] →
      Route N (p+1) r w q u c → Route N p (l ⋄ r) w q u c
  | commit {p q : Nat} {z k x u : Term} {w : List Event} {c : Nat} :
      priority N p = true → nf z=true → nf k=true → nf x=true →
      Route N (p+1) (k ⋄ x) w q u c → Route N p (entry z k ⋄ x) ((z,x)::w) q u (c+1)
  | reset {p a q : Nat} {t u : Term} {w : List Event} {c : Nat} :
      p % period N = a % period N → Route N a t w q u c → Route N p t w q u c

variable {p a b q d N n c m : Nat} {l r t u v x y : Term} {w z : List Event}

theorem Route.comp (h : Route N p t w a u c) (k : Route N a u z q v m) :
    Route N p t (w ++ z) q v (m+c) := by
  induction h with
  | done => exact k
  | hop m e _ ih => exact .hop m e (ih k)
  | left j g _ ih => exact .left j g (ih k)
  | right j g e _ ih => exact .right j g e (ih k)
  | commit j n s0 t0 _ ih => exact .commit j n s0 t0 (ih k)
  | reset j _ ih => exact .reset j (ih k)

abbrev Via (N p : Nat) (t : Term) (q : Nat) (u : Term) := Route N p t [] q u

theorem Route.thenVia (h : Route N p t w a u c) (k : Via N a u q v m) :
    Route N p t w q v (m+c) := by simpa using h.comp k

theorem Route.rebase (h : Route N p t w a u c) (e : a = b + period N) :
    Route N p t w b u c := by
  simpa using h.thenVia (m:=0) (.reset (e ▸ Nat.add_mod_right b (period N)) .done)

theorem Route.silent (h : Forced N p t v) (e : scan t = [])
    (j : Route N p v w q u c) : Route N p t w q u (c+1) :=
  .hop h e j

theorem Via.left {l r} (j : strictL N p ∨ nf r = true)
    (e : scan r = []) : Via N p (l ⋄ r) (p+1) l 0 := Route.left j e .done

theorem Via.right {l r} (j : priority N p = true ∨ nf l = true)
    (g : eye l = none) (e : scan l = []) : Via N p (l ⋄ r) (p+1) r 0 :=
  Route.right j g e .done

theorem always_step (h : nf t = false) (N p : Nat) (i : Nat)
    (a : run N p i x = t) : contract N p t = some (run N p (i+1) x) := by
  rw [run_succ,a]
  have e := (stopping N p t).trans h
  cases v : contract N p t with
  | none => rw [v] at e; contradiction
  | some => rfl

theorem run_left (p0 : priority N p = false ∨ nf r = true)
    (e : ∀ i < n, nf (run N (p+1) i l) = false) :
    run N p n (l ⋄ r) = run N (p+1) n l ⋄ r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_succ, ih (fun i j => e i (by omega))]
    rw [leftStep p0 (always_step (e n (by omega)) N (p+1) n rfl)]
    rfl

theorem run_right (p0 : priority N p = true ∨ nf l = true)
    (e : ∀ i < n, nf (run N (p+1) i r) = false) :
    run N p n (l ⋄ r) = l ⋄ run N (p+1) n r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_succ, ih (fun i j => e i (by omega))]
    rw [rightStep p0 (always_step (e n (by omega)) N (p+1) n rfl)]
    rfl

theorem run_period (h : p % period N = q % period N) (n) (t) :
    run N p n t = run N q n t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => rw [run,run,period_step h,ih]

theorem Route.emptyReceipts (h : Route N p t w q u c) (last : receipts u=[]) (endActive : nf u=false) :
    nf t=false ∧ receipts t=[] := by
  induction h with
  | done => exact ⟨endActive,last⟩
  | hop m g _ _ => exact ⟨active m.1,(clean g).1⟩
  | left _ g _ ih =>
    obtain ⟨a,b⟩ := ih last endActive
    exact ⟨by simp [nf,a], by rw [(split_views (eye_off a) _).2.1,(clean g).1,b]; rfl⟩
  | right _ a g _ ih =>
    obtain ⟨b,c⟩ := ih last endActive
    exact ⟨by simp [nf,b],by rw [(split_views a _).2.1,(clean g).1,c]; rfl⟩
  | commit _ a b c _ ih => exact ⟨nf_redex ..,(entry_views a b c).1⟩
  | reset _ _ ih => exact ih last endActive


/-- Every intervening snapshot has only an initial segment of the actual
events. The endpoint contains the literal continuation in one subtree. -/
theorem Route.timed (h : Route N p t w q u c) (hu : nf u = false) (last : receipts u=[]) :
    ∃ n, n=c ∧ (∀ i ≤ n, nf (run N p i t) = false) ∧
      (∀ i < n, Honest N p (run N p i t) (run N p (i+1) t)) ∧
      Occ u (run N p n t) ∧ scan (run N p n t) = w ++ scan u := by
  induction h with
  | done => exact ⟨0,rfl,fun _ e => by cases Nat.eq_zero_of_le_zero e; exact hu,
      fun i hi => by omega,.here,rfl⟩
  | @hop p q t v u w _ m g path ih =>
    obtain ⟨n,nc,ev,mono,occ,endw⟩ := ih hu last
    refine ⟨n+1,congrArg Nat.succ nc,?_,?_,?_,?_⟩
    · rintro (_|i) le
      · exact active m.1
      · simpa only [run,m.1,Option.getD_some] using ev i (by omega)
    · rintro (_|i) le
      · simp only [run,m.1,Option.getD_some]
        exact .idle g (path.emptyReceipts last hu).2
      · simpa only [run,m.1,Option.getD_some] using mono i (by omega)
    · simpa only [run,m.1,Option.getD_some] using occ
    · simpa only [run,m.1,Option.getD_some] using endw
  | @left p q l r u w _ j g _ ih =>
    obtain ⟨n,nc,ev,mono,occ,endw⟩ := ih hu last
    have eq (i) (le : i ≤ n) := run_left (relax j) (l:=l) (n:=i) (fun k a => ev k (by omega))
    refine ⟨n,nc,fun i le => ?_,fun i h => ?_,?_,?_⟩
    · rw [eq i le]; simp [nf,ev i le]
    · rw [eq i (by omega),eq (i+1) h]
      exact (mono i h).left (relax j) (ev i (by omega)) (ev (i+1) h) g
    · rw [eq n (Nat.le_refl _)]; exact .left occ
    · rw [eq n (Nat.le_refl _),scan_flat (ev _ (Nat.le_refl _)),g,List.append_nil,endw]
  | @right p q l r u w _ j g s0 _ ih =>
    obtain ⟨n,nc,ev,mono,occ,endw⟩ := ih hu last
    have eq (i) (le : i ≤ n) := run_right j (r:=r) (n:=i) (fun k a => ev k (by omega))
    obtain ⟨a,b⟩ := clean s0
    refine ⟨n,nc,fun i le => ?_,fun i h => ?_,?_,?_⟩
    · rw [eq i le]; simp [nf,ev i le]
    · rw [eq i (by omega),eq (i+1) h]
      exact (mono i h).right j g (a.trans s0.symm) b
    · rw [eq n (Nat.le_refl _)]; exact .right occ
    · rw [eq n (Nat.le_refl _),(split_views g _).1,s0,List.nil_append,endw]
  | @commit p q z k x u w _ pr nz nk nx path ih =>
    obtain ⟨n,nc,ev,mono,occ,endw⟩ := ih hu last
    have mv : contract N p (entry z k ⋄ x) = some ((badge z ⋄ x) ⋄ (k ⋄ x)) :=
      rootStep N p (by simp [nz,nk]) nx
    have g := eye_off (by simp [badge,pair] : nf (badge z ⋄ x)=false)
    obtain ⟨a,b,c⟩ := badge_views nz nx
    have eq (i) (le : i ≤ n) : run N p (i+1) (entry z k ⋄ x) =
        (badge z ⋄ x) ⋄ run N (p+1) i (k ⋄ x) := by
      rw [run,mv]
      exact run_right (.inl pr) (fun j lt => ev j (by omega))
    refine ⟨n+1,congrArg Nat.succ nc,?_,?_,?_,?_⟩
    · rintro (_|i) le
      · exact active mv
      · rw [eq i (by omega)]; simp [nf,ev i (by omega)]
    · rintro (_|i) le
      · rw [eq 0 (by omega)]
        exact .commit nz nk nx (path.emptyReceipts last hu).2
      · rw [eq i (by omega),eq (i+1) (by omega)]
        exact (mono i (by omega)).right (.inl pr) g (a.trans c.symm) b
    · rw [eq n (Nat.le_refl _)]; exact .right occ
    · rw [eq n (Nat.le_refl _),(split_views g _).1,c,endw]; rfl
  | reset j _ ih =>
    obtain ⟨n,nc,ev,mono,occ,endw⟩ := ih hu last
    simp only [run_period j]
    exact ⟨n,nc,ev,fun i h => (mono i h).phase j,occ,endw⟩

theorem Route.real (h : Route N p t w q u c) (hu : nf u=false) (last : receipts u=[]) :
    ∃ n, (∀ i ≤ n, nf (run N p i t) = false) ∧
      (∀ i < n, Honest N p (run N p i t) (run N p (i+1) t)) ∧
      Occ u (run N p n t) ∧ scan (run N p n t) = w ++ scan u := by
  obtain ⟨n,_,rest⟩ := h.timed hu last
  exact ⟨n,rest⟩

theorem Route.cost (h : Route N p t w q u c) (e : c=m) : Route N p t w q u m := e ▸ h

end DepthS
