import StreamTape
import PaperTheorem

/-! Exact partial-function universality for consecutive physical output ports.
Reporting may wait longer than the original first-signal detector. -/
namespace Live.Stream
open TwoScans TwoScans.Automata TwoScans.UniversalPost Turing
open DirectMemory DirectTerminal DirectPost DirectOutput
open MultiwayObstruction (Reach)
open DirectCertified (symbols)
open Shield.Universal (TM)
open Live.Universal (seed)
open Paper (Word)

variable {P : Type} [Inhabited P] (M : TM P) (p x y : Word)

def complete (y : Word) (g : Nat → Option Token) : Prop :=
  ∃ i : Nat, Matches g (List.replicate i Token.go ++ frame y)

abbrev origin (P : Type) [Inhabited P] (p x : Word) : SourceTape P :=
  liftTape (start (BinaryInput.tape p x))

theorem source_exact
    (dom : ∀ (c : Code) (n : Nat), (TM0.eval M (tapeInput c n)).Dom ↔ (c.eval n).Dom)
    (out : ∀ (c : Code) (n m : Nat) t,
      m ∈ c.eval n → t ∈ TM0.eval M (tapeInput c n) → Outputs t m)
    {f : Word →. Word} (c : Code)
    (pg : ∀ w, c.eval (StringCoding.pack w) = (f w).map StringCoding.pack) :
    complete y (source M (origin P (BinaryInput.program c) x)) ↔ y ∈ f x := by
  let n := StringCoding.pack x
  let t := DirectPost.start (P:=P) (tapeInput c n)
  let δ := instruction M
  unfold origin
  rw [BinaryInput.source_tape]
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨hs,matchAt⟩ := (wait_iff M _ i _).mp h
    let snap := clock (DirectTerminal.step δ) i (liftTape t)
    obtain ⟨v,hv,eq⟩ := (signal_exact δ t snap).mp ⟨i,rfl,hs⟩
    have result := (eval_tape M (tapeInput c n) (view v).right₀).mpr ⟨v,hv,rfl⟩
    obtain ⟨m,hm⟩ := Part.dom_iff_mem.mp ((dom c n).mp result.1)
    have recd := out c n m _ hm result
    change m ∈ c.eval (StringCoding.pack x) at hm
    rw [pg] at hm
    obtain ⟨z,hz,rfl⟩ := (Part.mem_map_iff _).mp hm
    change Matches (source M snap) (frame y) at matchAt
    rw [eq] at matchAt
    rwa [frame_unique M matchAt (signal_matches M v z recd)]
  · intro hy
    have src : StringCoding.pack y ∈ c.eval n := by
      rw [show n = StringCoding.pack x from rfl,pg]
      exact (Part.mem_map_iff _).mpr ⟨y,hy,rfl⟩
    obtain ⟨r,hr⟩ := Part.dom_iff_mem.mp ((dom c n).mpr src.1)
    obtain ⟨v,hv,eq⟩ := (eval_tape M (tapeInput c n) _).mp hr
    obtain ⟨i,atTime,hs⟩ := (signal_exact δ t (signalTape v)).mpr ⟨v,hv,rfl⟩
    refine ⟨i,(wait_iff M _ i _).mpr ?_⟩
    change (clock (DirectTerminal.step δ) i (liftTape t)).control.state = _ ∧ _
    rw [atTime]
    refine ⟨hs,signal_matches M v y ?_⟩
    rw [eq]
    exact out c n _ _ src hr

variable [FinStates P] [DecidableEq P]

theorem stable {t u : Term} (r : Reach (seed M p x) t) (ru : Reach t u) :
    reports P t y → reports P u y := by
  rintro ⟨i,h⟩
  exact ⟨i,(matches_sound (extend (instruction M)) (origin P p x) r h).2 u ru⟩

theorem reach_iff :
    (∃ t, Reach (seed M p x) t ∧ reports P t y) ↔
      complete y (source M (origin P p x)) := by
  constructor
  · rintro ⟨t,r,i,h⟩
    exact ⟨i,(matches_sound (extend (instruction M)) (origin P p x) r h).1⟩
  · rintro ⟨i,h⟩
    obtain ⟨n,k⟩ := matches_sweep (extend (instruction M)) (origin P p x) Shield.inner h
    exact ⟨_,Shield.inner.later _ _,i,k 0⟩

theorem via_sweep (s : Shield.Sweep) :
    (∃ t, Reach (seed M p x) t ∧ reports P t y) ↔
      ∃ n, ∀ k, reports P (s.atTime (n+k) (seed M p x)) y := by
  constructor
  · intro h
    obtain ⟨i,m⟩ := (reach_iff M p x y).mp h
    obtain ⟨n,k⟩ := matches_sweep (extend (instruction M)) (origin P p x) s m
    exact ⟨n,fun j => ⟨i,k j⟩⟩
  · rintro ⟨n,k⟩
    exact ⟨_,s.later _ _,k 0⟩

theorem via_fair (g : Nat → Term) (z : g 0 = seed M p x)
    (advance : ∀ i, Reach (g i) (g (i+1))) (fair : Shield.DevelopmentFair g) :
    (∃ t, Reach (seed M p x) t ∧ reports P t y) ↔
      ∃ n, ∀ j ≥ n, reports P (g j) y := by
  constructor
  · rintro ⟨t,r,h⟩
    have from0 : Reach (g 0) t := by rw [z]; exact r
    obtain ⟨m,reach⟩ := MultiwayChain.full_cofinal from0
    obtain ⟨n,k⟩ := Shield.catch_up fair m
    refine ⟨n,fun j le => stable M p x y r ((reach.trans k).trans ?_) h⟩
    induction le with
    | refl => exact .refl
    | step _ ih => exact ih.trans (advance _)
  · rintro ⟨n,k⟩
    refine ⟨g n,?_,k n le_rfl⟩
    rw [←z]
    clear k
    induction n with
    | zero => exact .refl
    | succ i ih => exact ih.trans (advance i)

set_option linter.style.haveILetI false
theorem universality :
    ∃ (P : Type) (fp : FinStates P) (dp : DecidableEq P)
      (st : Inhabited P) (M : @TM0.Machine UniversalPost.Cell P st),
      letI := fp; letI := dp; letI := st
      (∃ a b, ∀ p x, size (seed M p x) ≤ a + b * (p.length+x.length)) ∧
      ∀ f : Word →. Word, Partrec f → ∃ p : Word, ∀ x y,
        ((∃ t, Reach (seed M p x) t ∧ reports P t y) ↔ y ∈ f x) ∧
        (∀ t u, Reach (seed M p x) t → Reach t u → reports P t y → reports P u y) ∧
        (∀ s : Shield.Sweep, (∃ n, ∀ k,
          reports P (s.atTime (n+k) (seed M p x)) y) ↔ y ∈ f x) ∧
        (∀ g : Nat → Term, g 0 = seed M p x →
          (∀ i, Reach (g i) (g (i+1))) → Shield.DevelopmentFair g →
          ((∃ n, ∀ j ≥ n, reports P (g j) y) ↔ y ∈ f x)) := by
  obtain ⟨P,fp,dp,q,M,dom,out⟩ := FiniteUniversalPost.finite_universal
  letI := fp
  letI := dp
  letI : Inhabited P := ⟨q⟩
  refine ⟨P,fp,dp,⟨q⟩,M,Universal.linear M,?_⟩
  intro f hf
  obtain ⟨c,pg⟩ := StringCoding.program hf
  let p := BinaryInput.program c
  refine ⟨p,fun x y => ?_⟩
  have eq := (reach_iff M p x y).trans (source_exact M x y dom out c pg)
  exact ⟨eq,fun _ _ => stable M p x y,
    fun s => (via_sweep M p x y s).symm.trans eq,
    fun g z a h => (via_fair M p x y g z a h).symm.trans eq⟩

end Live.Stream
