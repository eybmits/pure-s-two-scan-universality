import LiveRegular
namespace Live
open TwoScans TwoScans.Term TwoScans.Frames
open DirectMemory MultiwayFork DirectS Shield
open MultiwayObstruction (Reach)
local infixl:70 " ⋄ " => Term.app
variable {a b c d t u v w l r x y : Term}
open DirectMemory.Compiled (marker)
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

variable (tags : Tags Q Γ) (pred : Q → Bool) (δ : Q → Γ → Instruction Q Γ)
  (blank : Γ) (x₀ : Tape Q Γ)
theorem accepts_record (rt : Reach (input tags δ blank x₀) t) (h : accepts tags pred t) :
    ∃ i c, query tags t i = some c ∧ pred c.control.state = true ∧
      ∀ u, Reach t u → accepts tags pred u := by
  obtain ⟨i,v,hv,j,mem,hit⟩ := (detect_iff _ _ _ _).mp h
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
  have link := LateLink.iter_link (configs := fun j => node tags δ blank (flow δ blank x₀ j))
    (recursive_step tags δ blank x₀) i
  have r := link.sound rt hv
  have e : k = (flow δ blank x₀ i).opposite.tag := by
    by_contra miss
    have d := alarm_off (store tags δ blank) (flow δ blank x₀ i) miss r
    change route (alarmPath (tags.items.idxOf k)) v = none at d
    rw [d] at hit
    contradiction
  subst k
  have k := (List.mem_filter.mp hk).2
  let e := store tags δ blank
  have rep := flow_rep δ blank x₀ i
  have record := readCall_reach e rep r
  refine ⟨i,_,Option.bind_eq_some_iff.mpr ⟨v,hv,record⟩,?_,?_⟩
  · simpa [Desc.tag,rep.1] using k
  · intro u ru
    obtain ⟨w,hw,rw⟩ := link.stable rt ru hv
    obtain ⟨_,openGate⟩ := Option.isSome_iff_exists.mp hit
    obtain ⟨y,hy,_⟩ := (alarm_on e (flow δ blank x₀ i)).stable r rw openGate
    apply (detect_iff _ _ _ _).mpr
    exact ⟨i,w,hw,_,mem,Option.isSome_iff_exists.mpr ⟨y,hy⟩⟩

end Live
namespace Live.Universal
open TwoScans TwoScans.Term TwoScans.Automata Turing
open DirectMemory DirectTerminal DirectPost DirectOutput MultiwayFork
open MultiwayObstruction (Reach)
open DirectCertified (symbols)
open Shield.Universal (TM)
variable {P : Type} [FinStates P] [DecidableEq P] [Inhabited P]

theorem test_record (M : TM P) (p x : List Bool) {t : Term}
    (rt : Reach (seed M p x) t) (h : test P t) :
    (∃ y, returned P t y) ∧ (∀ u, Reach t u → test P u) := by
  obtain ⟨i,c,q,f,k⟩ := accepts_record (symbols P) (fun q => decide (q = .signal))
    (extend (instruction M)) default (liftTape (start (BinaryInput.tape p x))) rt h
  exact ⟨⟨_,i,c,q,of_decide_eq_true f,rfl⟩,k⟩

theorem test_sweep (M : TM P) (p x : List Bool) (s : Shield.Sweep) :
    (∃ t, Reach (seed M p x) t ∧ test P t) ↔
      ∃ n, ∀ k, test P (s.atTime (n+k) (seed M p x)) := by
  constructor
  · rintro ⟨t,r,h⟩
    obtain ⟨i,q⟩ := accepts_sound (symbols P) (fun q => decide (q = .signal))
      (extend (instruction M)) default (liftTape (start (BinaryInput.tape p x))) r h
    exact accepts_after _ _ _ _ _ s q
  · rintro ⟨n,k⟩
    exact ⟨_,s.later _ _,k 0⟩

theorem test_fair (M : TM P) (p x : List Bool) (g : Nat → Term)
    (z : g 0 = seed M p x) (advance : ∀ i, Reach (g i) (g (i+1)))
    (fair : Shield.DevelopmentFair g) (r : ∃ t, Reach (seed M p x) t ∧ test P t) :
    ∃ n, ∀ j ≥ n, test P (g j) := by
  obtain ⟨t,rt,h⟩ := r
  have from0 : Reach (g 0) t := by rw [z]; exact rt
  obtain ⟨m,reach⟩ := MultiwayChain.full_cofinal from0
  obtain ⟨n,k⟩ := Shield.catch_up fair m
  refine ⟨n,fun j le => (test_record M p x rt h).2 _ ((reach.trans k).trans ?_)⟩
  induction le with
  | refl => exact .refl
  | step _ ih => exact ih.trans (advance _)

set_option linter.style.haveILetI false
/-- Fixed regular target and linear seeds. The observation of the alarm and
the emission of the value are required on the same physical tree. -/
theorem regular_universality :
    ∃ (P : Type) (fp : FinStates P) (dp : DecidableEq P) (st : Inhabited P)
      (M : @TM0.Machine UniversalPost.Cell P st), letI := fp; letI := dp; letI := st
      Regular (test P) ∧ (∀ t u, prune t = prune u → (test P t ↔ test P u)) ∧
      (∃ a b, ∀ p x, size (seed M p x) ≤ a + b*(p.length+x.length)) ∧
      ∀ f : List Bool →. List Bool, Partrec f → ∃ p : List Bool, ∀ x,
        ((∃ t, Reach (seed M p x) t ∧ test P t) ↔ ∃ y, y ∈ f x) ∧
        (∀ y, (∃ t, Reach (seed M p x) t ∧ test P t ∧ read P t = some y) ↔ y ∈ f x) ∧
        (∀ s : Shield.Sweep, ∀ y, (∃ n, ∀ k,
          let t := s.atTime (n+k) (seed M p x)
          test P t ∧ read P t = some y) ↔ y ∈ f x) := by
  obtain ⟨P,fp,dp,st,M,univ⟩ := all_functions
  letI := fp
  letI := dp
  letI := st
  refine ⟨P,fp,dp,st,M,test_regular _,fun _ _ h => detect_prune _ _ _ h,linear M,?_⟩
  intro f hf
  obtain ⟨p,hp⟩ := univ f hf
  refine ⟨p,fun x => ?_⟩
  have domain : (∃ t, Reach (seed M p x) t ∧ test P t) ↔ ∃ y, y ∈ f x := by
    rw [test_iff M p x]
    exact exists_congr (hp x)
  have readAt {t} (rt : Reach (seed M p x) t) (h : test P t) (y) :
      read P t = some y ↔ y ∈ f x := by
    have sound {a} (aok : returned P t a) := (hp x a).mp ⟨t,rt,aok⟩
    rw [read_iff (fun a b ha hb => Part.mem_unique (sound ha) (sound hb))]
    constructor
    · exact sound
    · intro hy
      obtain ⟨a,ha⟩ := (test_record M p x rt h).1
      rwa [← Part.mem_unique (sound ha) hy]
  refine ⟨domain,fun y => ⟨?_,?_⟩,fun s y => ⟨?_,?_⟩⟩
  · rintro ⟨t,rt,h,q⟩; exact (readAt rt h y).mp q
  · intro hy
    obtain ⟨t,rt,h⟩ := domain.mpr ⟨y,hy⟩
    exact ⟨t,rt,h,(readAt rt h y).mpr hy⟩
  · rintro ⟨n,k⟩; exact (readAt (s.later _ _) (k 0).1 y).mp (k 0).2
  · intro hy
    obtain ⟨n,k⟩ := (test_sweep M p x s).mp (domain.mpr ⟨y,hy⟩)
    exact ⟨n,fun j => ⟨k j,(readAt (s.later _ _) (k j) y).mpr hy⟩⟩
end Live.Universal
