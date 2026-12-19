import ShieldAudit

/-! Schedules that distribute over a protected split and take forced steps
see every legal history, even if they need not be cofinal on arbitrary S terms. -/
namespace Shield.Sweep
open TwoScans TwoScans.Term TwoScans.Frames
open DirectMemory MultiwayFork DirectS
open MultiwayObstruction (Reach)
open MultiwayProduct (History)
open MultiwayPermissions (rootAnd empty_node left_node right_node)
local infixl:70 " ⋄ " => Term.app

variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
variable (f : Sweep) (tags : Tags Q Γ) (δ : Choices Q Γ) (blank : Γ)
variable {x y : Tape Q Γ} {h : Heap Q Γ}

theorem opening (h : Heap Q Γ) (lib : h.opposite.hasLibrary = true) :
    ∃ n, ∀ k, report tags (f.atTime (n+k) (node tags δ blank h)) =
      rootAnd ((look tags h (f.atTime k (arm tags δ blank h false))).words)
        ((look tags h (f.atTime k (arm tags δ blank h true))).words) := by
  let e := book tags δ blank
  obtain ⟨i,ii⟩ := f.executes (e.launch h)
  obtain ⟨j,jj⟩ := (e.seek h lib).transfer f
  change ∀ k, read tags (goKey (Book.key h)) (f.atTime (j+k) (e.next h)) =
    read tags ([],.fork (Book.key h)) (f.atTime k (e.tab ⋄ e.arg h)) at jj
  have fire : f.run (e.tab ⋄ e.arg h) =
      arm tags δ blank h false ⋄ arm tags δ blank h true :=
    f.only (unique_root (dir_nf tags δ blank false) (dir_nf tags δ blank true) (e.na h))
  have dl : Dark (arm tags δ blank h false) := dir_hot tags δ blank false _
  refine ⟨i+(j+1),?_⟩
  intro k
  change (read tags cp (f.atTime _ (e.call h))).words = _
  rw [Nat.add_assoc i,Nat.add_assoc j,Nat.add_comm 1 k, f.plus i,ii,
    f.on_dark _ (hot_cap _),seeKey tags ((hot_cap _).future (f.later _ _))
      (e.key_read h (f.later _ _)),jj,atTime,fire,f.on_dark _ dl,
    seeFork tags _ (dl.future (f.later _ _))]
  rfl

theorem eventual {w : History} (rep : h.Represents x) (q : Run δ blank x w y) :
    ∃ n, ∀ k, w ∈ report tags (f.atTime (n+k) (node tags δ blank h)) := by
  induction q generalizing h with
  | nil =>
    obtain ⟨n,t⟩ := f.opening tags δ blank h rep.2.1
    exact ⟨n,fun k => by rw [t]; exact empty_node⟩
  | cons b first rest ih =>
    obtain ⟨n,t⟩ := f.opening tags δ blank h rep.2.1
    have sim := Heap.machine_step_correct (δ b) blank rep
    rw [first] at sim
    cases mv : Heap.machineStep (δ b) blank h <;> rw [mv] at sim
    · contradiction
    · obtain ⟨j,Q⟩ := (enabled tags δ blank h _ b rep.2.1 mv).transfer f
      obtain ⟨i,R⟩ := ih sim
      refine ⟨n+(j+i),?_⟩
      intro k
      rw [Nat.add_assoc n,Nat.add_assoc j,t]
      cases b
      · apply left_node.mpr; rw [Q]; exact R k
      · apply right_node.mpr; rw [Q]; exact R k

theorem recover {w : History} :
    Run δ blank x w y ↔
      ∃ n, ∀ k, query tags (f.atTime (n+k) (input tags δ blank x)) w = some y := by
  constructor
  · intro h
    obtain ⟨n,r⟩ := f.eventual tags δ blank (Heap.represents_initial x) h
    exact ⟨n,fun k => (query_iff (f.later _ _) _ _).mpr ⟨r k,h⟩⟩
  · rintro ⟨n,r⟩
    exact ((query_iff (f.later _ _) _ _).mp (r 0)).2
end Shield.Sweep
namespace Shield.Universal
open TwoScans TwoScans.Term TwoScans.Automata Turing
open DirectMemory DirectTerminal DirectPost DirectOutput MultiwayFork
open MultiwayObstruction (Reach)
open MultiwayProduct (History)
open DirectCertified (symbols)

variable {P : Type} [FinStates P] [DecidableEq P] [Inhabited P]

theorem via_sweep (M : TM P) (p x y : List Bool) (f : Sweep) :
    (∃ t, Reach (seed M p x) t ∧ returned P t y) ↔
      ∃ n, ∀ k, returned P (f.atTime (n+k) (seed M p x)) y := by
  constructor
  · rintro ⟨t,rt,w,c,h,hs,hb⟩
    unfold seed at rt
    obtain ⟨n,k⟩ := (f.recover _ _ _).mp ((query_iff rt w c).mp h).2
    exact ⟨n,fun j => ⟨w,c,k j,hs,hb⟩⟩
  · rintro ⟨n,k⟩
    exact ⟨_,f.later _ _,k 0⟩
end Shield.Universal
