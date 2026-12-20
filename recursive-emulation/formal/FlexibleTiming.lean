import FlexibleUniversal

/-! Synchrony of the deterministic two-arm construction. Distinct trajectories
have identical sizes, complete receipt lists, windows and answers at each
individual contraction time. Even an arbitrary address oracle cannot affect
the time of the first marker. -/
namespace DepthS.Flexible
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory Branch
open Shield.Universal (code)
local infixl:70 " ⋄ " => Term.app

variable {N p q n : Nat} {ρ σ : Policy} {X : Type} {M : Protocol N X}
  {t u v l r x : Term} {h : X}

def along (ρ : Policy) := below ρ (ρ [])
def forked (ρ : Policy) (x t : Term) := if ρ [] then x ⋄ t else t ⋄ x

theorem fork_pick (x : Term) (a : pick N 2 (along ρ) t=some u) :
    pick N 1 ρ (forked ρ x t)=some (forked ρ x u) := by
  unfold along at a
  unfold forked
  cases e : ρ []
  · rw [e] at a
    exact left_pick (.inl ((at_one _ _).trans e)) a
  · rw [e] at a
    exact right_pick (.inl ((at_one _ _).trans e)) a

theorem fork_records (ρ : Policy) (b : nf x=false) (e : receipts x=[]) (a : nf t=false) :
    receipts (forked ρ x t)=receipts t := by
  unfold forked
  split
  · rw [(split_views (eye_off b) _).2.1,e,List.nil_append]
  · rw [(split_views (eye_off a) _).2.1,e,List.append_nil]

theorem fork_size (ρ : Policy) (x t : Term) :
    size (forked ρ x t)=size x+size t := by
  unfold forked
  split
  · rfl
  · exact Nat.add_comm _ _

inductive Sync (M : Protocol N X) : Nat → Policy → Term → Policy → Term → Prop
  | fork (h : X) (ρ σ : Policy) : Sync M 1 ρ (M.fork h) σ (M.fork h)
  | hop {p : Nat} {ρ σ : Policy} {t u : Term} : Forced N p t u →
      Sync M p ρ u σ u → Sync M p ρ t σ t
  | left {p : Nat} {ρ σ : Policy} {t u r : Term} : (strictL N p ∨ nf r=true) →
      Sync M (p+1) (below ρ false) t (below σ false) u → Sync M p ρ (t ⋄ r) σ (u ⋄ r)
  | right {p : Nat} {ρ σ : Policy} {t u l : Term} : (priority N p=true ∨ nf l=true) →
      eye l=none → Sync M (p+1) (below ρ true) t (below σ true) u →
      Sync M p ρ (l ⋄ t) σ (l ⋄ u)
  | turn {ρ σ : Policy} {t u x : Term} : nf x=false → receipts x=[] →
      Sync M 2 (along ρ) t (along σ) u → Sync M 1 ρ (forked ρ x t) σ (forked σ x u)
  | shift {p q : Nat} {ρ σ : Policy} {t u : Term} : p % period N=q % period N →
      Sync M q ρ t σ u → Sync M p ρ t σ u

theorem Sync.info (a : Sync M p ρ t σ u) :
    nf t=false ∧ nf u=false ∧ size t=size u ∧ receipts t=receipts u := by
  induction a with
  | fork =>
    simp [Protocol.fork,Protocol.fresh,nf,Protocol.cmd,entry,pair,root]
  | hop f _ _ => exact ⟨f.2.1.busy,f.2.1.busy,rfl,rfl⟩
  | left _ _ ih =>
    obtain ⟨a,b,c,d⟩ := ih
    rw [(split_views (eye_off a) _).2.1,(split_views (eye_off b) _).2.1]
    simp [nf,a,b,size,c,d]
  | right _ e _ ih =>
    obtain ⟨a,b,c,d⟩ := ih
    simp [nf,a,b,size,c,d,(split_views e _).2.1]
  | turn b e _ ih =>
    obtain ⟨i,j,k,f⟩ := ih
    rw [fork_size,fork_size,k,fork_records _ b e i,fork_records _ b e j,f]
    simp only [forked]
    split <;> split <;> simp [nf,b]
  | shift _ _ ih => exact ih

theorem sync_via (path : Via N p t q u n) (fin : ∀ ρ σ, Sync M q ρ u σ u)
    (ρ σ : Policy) : Sync M p ρ t σ t := by
  unfold Via at path
  generalize hw : ([] : List Event) = w at path
  induction path generalizing ρ σ with
  | done => exact fin _ _
  | hop f _ _ ih => exact .hop f (ih fin _ _ hw)
  | left j _ _ ih => exact .left j (ih fin _ _ hw)
  | right j g _ _ ih => exact .right j g (ih fin _ _ hw)
  | commit => contradiction
  | reset eq _ ih => exact .shift eq (ih fin _ _ hw)

theorem sync_enter (path : Via N p t 1 (M.fork h) n) (ρ σ : Policy) : Sync M p ρ t σ t :=
  sync_via path (fun _ _ => .fork h _ _) _ _

theorem Sync.step (ok : M.Simulates) (same : ∀ h, M.fresh h true=M.fresh h false)
    (a : Sync M p ρ t σ u) :
    ∃ t' u', pick N p ρ t=some t' ∧ pick N p σ u=some u' ∧ Sync M p ρ t' σ u' := by
  induction a with
  | fork h ρ σ =>
    have eq (μ : Policy) : M.fork h = forked μ (M.fresh h false) (M.fresh h false) := by
      rw [Protocol.fork,same,forked]; split <;> rfl
    have first (μ : Policy) := fork_pick (M.fresh h false) (ρ:=μ) (fixed (commitMove M h false) _)
    have off : nf (M.fresh h false)=false := nf_redex ..
    have clean : receipts (M.fresh h false)=[] :=
      (entry_views (M.labNF h false) (M.bodyNF h false) (M.argNF h)).1
    have left : nf (M.stamp h false)=false := nf_redex ..
    obtain ⟨_,path⟩ := ok h false
    exact ⟨_,_,(congrArg (pick _ _ ρ) (eq ρ)).trans (first ρ),
      (congrArg (pick _ _ σ) (eq σ)).trans (first σ),
      .turn off clean (.right (.inl (at_two _)) (eye_off left) (sync_enter path _ _))⟩
  | hop f b _ => exact ⟨_,_,fixed f _,fixed f _,b⟩
  | left j _ ih =>
    obtain ⟨_,_,a,b,c⟩ := ih
    exact ⟨_,_,left_pick (sideL _ j) a,left_pick (sideL _ j) b,.left j c⟩
  | right j g _ ih =>
    obtain ⟨_,_,a,b,c⟩ := ih
    exact ⟨_,_,right_pick (sideR _ j) a,right_pick (sideR _ j) b,.right j g c⟩
  | turn b e _ ih =>
    obtain ⟨_,_,i,j,k⟩ := ih
    exact ⟨_,_,fork_pick _ i,fork_pick _ j,.turn b e k⟩
  | shift eq _ ih =>
    obtain ⟨_,_,a,b,c⟩ := ih
    exact ⟨_,_,(phase eq _ _).trans a,(phase eq _ _).trans b,.shift eq c⟩

theorem Sync.all (ok : M.Simulates) (same : ∀ h, M.fresh h true=M.fresh h false)
    (a : Sync M p ρ t σ t) (i : Nat) :
    Sync M p ρ (orbit N p ρ t i) σ (orbit N p σ t i) := by
  induction i with
  | zero => exact a
  | succ i ih =>
    obtain ⟨_,_,e,f,c⟩ := ih.step ok same
    unfold orbit at *
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',e,f]
    exact c

theorem lockstep {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] (m : Machine Q Γ)
    (x : Tape Q Γ) (ρ σ : Policy) (i : Nat) :
    let r := fun ν => orbit (twin m).slots 0 ν ((twin m).seed x) i
    size (r ρ)=size (r σ) ∧ receipts (r ρ)=receipts (r σ) := by
  obtain ⟨_,e⟩ := (twin m).compiler.fork_call (Branch.initial x)
  have a := sync_enter (((twin m).compiler.board.start x).comp e) ρ σ
  exact (a.all (twin m).compiler.simulates (fun _ => rfl) i).info.2.2

theorem timing (p x : Word) (ρ σ : Policy) (i : Nat) :
    let r := fun ν => orbit 162 0 ν (seed p x) i
    size (r ρ)=size (r σ) ∧ receipts (r ρ)=receipts (r σ) ∧
    slide (code (r ρ))=slide (code (r σ)) ∧
    (beacon <:+: code (r ρ) ↔ beacon <:+: code (r σ)) ∧
    SerialIO.reader.run (code (r ρ))=SerialIO.reader.run (code (r σ)) := by
  rw [←slots]
  obtain ⟨a,b⟩ := lockstep Interpreter.machine (Interpreter.Explicit.initial p x) ρ σ i
  let r := fun ν => orbit (twin Interpreter.machine).slots 0 ν (seed p x) i
  change receipts (r ρ)=receipts (r σ) at b
  have eq : slide (code (r ρ))=slide (code (r σ)) := by
    rw [slide_code,slide_code,text_eq,text_eq,b]
  refine ⟨a,b,eq,?_,?_⟩
  · change mark .stop <:+: code (r ρ) ↔ mark .stop <:+: code (r σ)
    rw [←slide_iff,←slide_iff,eq]
  · change SerialIO.reader.run (code (r ρ))=SerialIO.reader.run (code (r σ))
    rw [SerialIO.read_all,SerialIO.read_all,decode,decode,eq]

end DepthS.Flexible
