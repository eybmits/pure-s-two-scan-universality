import DepthRawReplay

/-! All nonempty prefix-closed sets of histories are realized
by infinite paths of ordinary S contractions. No scheduler is specified. -/
namespace Live.Branch.Raw
open TwoScans TwoScans.Term
open DirectMemory MultiwayFork DirectS Shield
open MultiwayObstruction (Reach)
open DepthS.Branch (Machine₂)
open DepthS.Branch.Machine₂ (point)
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
variable {s₀ t u v : Term} {w : History} {d : Bool}
open DepthS.Branch (Above stem)

def Closed (P : History → Prop) := ∀ w v, P (w++v) → P w

open scoped Classical in
noncomputable def trunc (P : History → Prop) : Nat → Front
  | 0 => if P [] then .node .empty .empty else .empty
  | n+1 => if P [] then
    .node (trunc (fun w => P (false::w)) n) (trunc (fun w => P (true::w)) n)
    else .empty

theorem trunc_iff {P : History → Prop} (k : Closed P) (n : Nat) (w : History) :
    (trunc P n).contains w=true ↔ w.length≤n ∧ P w := by
  induction n generalizing P w with
  | zero =>
    cases w with
    | nil => by_cases h : P [] <;> simp [trunc,h,DepthS.Branch.Cut.contains]
    | cons b w => by_cases h : P [] <;> simp [trunc,h,DepthS.Branch.Cut.contains]
  | succ n ih =>
    by_cases h : P []
    · cases w with
      | nil => simp [trunc,h,DepthS.Branch.Cut.contains]
      | cons b w =>
        have c : Closed (fun v => P (b::v)) := fun u r => k (b::u) r
        have g := ih c w
        cases b <;> simpa [trunc,h,DepthS.Branch.Cut.contains] using g
    · have off : ¬P w := fun f => h (k [] w f)
      simp [trunc,h,off,DepthS.Branch.Cut.contains]

variable (a : Tags Q Γ) (δ : Rules Q Γ) (blank : Γ) (x : Tape Q Γ)
variable {g : Nat → Term}

theorem closed (g : Nat → Term) : Closed (union a g) := by
  rintro w v ⟨i,k⟩
  obtain ⟨c,_,e⟩ := represent a (g i)
  exact ⟨i,(e w).mpr (c.prefix w v ((e _).mp k))⟩

theorem schedule_of {P : History → Prop} (root : P []) (k : Closed P) : Schedule (trunc P) := by
  refine ⟨fun i => (trunc_iff k i []).mpr ⟨Nat.zero_le _,root⟩,?_⟩
  intro i v h
  obtain ⟨l,r⟩ := (trunc_iff k i v).mp h
  exact (trunc_iff k _ v).mpr ⟨Nat.le_succ_of_le l,r⟩

theorem all_trees (P : History → Prop) :
    (∃ g, Path (seed a δ blank x) g ∧ (∀ w, union a g w ↔ P w)) ↔ P [] ∧ Closed P := by
  constructor
  · rintro ⟨g,_,e⟩
    have eq := funext (fun w => propext (e w))
    rw [← eq]
    exact ⟨⟨0,rfl⟩,closed a g⟩
  · rintro ⟨root,k⟩
    obtain ⟨g,f,r⟩ := schedule a δ blank x (schedule_of root k)
    have cover := limit a δ blank x r
    refine ⟨g,r.path,fun w => ?_⟩
    rw [← cover w]
    exact ⟨fun ⟨i,l⟩ => ((trunc_iff k i w).mp l).2,
      fun h => ⟨w.length,(trunc_iff k _ _).mpr ⟨le_rfl,h⟩⟩⟩

theorem has_branch (p : Productive a g) :
    ∃ β, ∀ n, union a g (stem β n) :=
  Above.branch (P:=union a g) (fun n => p n) (closed a g)

end Live.Branch.Raw
