import DepthQuotient

/-! No divergent silent paths in the configuration quotient. Every infinite
line run traverses precisely one source run and every source run is realized.
All states, including repeated ones along cycles, are observed. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
namespace Branch
open Physical Cut
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
variable {N p q : Nat} {t u v : Term}
namespace Machine₂
variable (m : Machine₂ Q Γ)
local notation "Key" => Desc.Tag Q Γ
variable (x : Tape Q Γ) {r : Nat → Term} {w : List Bool} {β : Nat → Bool}

def follows (x : Tape Q Γ) (r : Nat → Term) (β : Nat → Bool) :=
  (∀ i, ∃ n, choices (r i)=stem β n ∧ display m.layout (r i)=some (m.path x (stem β n)) ∧
    outputs (r i)=m.transcript x (stem β n)) ∧
  (∀ n, ∃ i, choices (r i)=stem β n ∧ display m.layout (r i)=some (m.path x (stem β n)) ∧
    outputs (r i)=m.transcript x (stem β n))

theorem prefixes (g : LineRun m.slots (m.framedSeed x) r) (i : Nat)
    (q : w <+: choices (r i)) : ∃ j, choices (r j)=w := by
  induction i with
  | zero =>
    rw [g.1,(m.initial_display x).2.1] at q
    have q0 : w = [] := by simpa using q
    exact ⟨0,by rw [g.1,(m.initial_display x).2.1,q0]⟩
  | succ i ih =>
    by_cases h : w.length=(choices (r (i+1))).length
    · exact ⟨_,(q.eq_of_length h).symm⟩
    have le := q.length_le
    obtain ⟨a,b,_⟩ := m.screen x (t:=r i) (g.to_at i)
    rcases m.forward x (t:=r i) (g.to_at i) b (g.2 i) with k|⟨d,k,_⟩
    · rw [k.1] at q; exact ih q
    · rw [k] at q le h
      have l := List.prefix_append (choices (r i)) [d]
      apply ih
      rw [List.prefix_iff_eq_take.mp l]
      apply List.prefix_take_iff.mpr
      simp only [List.length_append,List.length_cons,List.length_nil] at h le
      exact ⟨q,by omega⟩

theorem follows_of (g : LineRun m.slots (m.framedSeed x) r)
    (a : ∀ w, seen m.slots r w ↔ w=stem β w.length) : m.follows x r β := by
  have v (i : Nat) (w : List Bool) :
      visible m.slots (r i) w=true ↔ w <+: choices (r i) := by
    have j := (m.screen x (t:=r i) (g.to_at i)).1.visible_iff w
    change visible m.twin.N₀ (r i) w=true ↔ _
    rw [j,chain_iff]
  have at_eq (i n : Nat) (e : choices (r i)=stem β n) :
      display m.layout (r i)=some (m.path x (stem β n)) ∧
      outputs (r i)=m.transcript x (stem β n) := by
    rw [←e]; exact (m.screen x (t:=r i) (g.to_at i)).2
  constructor
  · intro i
    have e := (a _).mp ⟨i,(v i _).mpr (List.prefix_refl _)⟩
    exact ⟨_,e,at_eq _ _ e⟩
  · intro n
    obtain ⟨i,q⟩ := (a (stem β n)).mpr (by rw [stem_length])
    obtain ⟨j,e⟩ := m.prefixes x g i ((v i _).mp q)
    exact ⟨j,e,at_eq _ _ e⟩

theorem all_paths (β : Nat → Bool) :
    ∃ r, LineRun m.slots (m.framedSeed x) r ∧ m.follows x r β := by
  obtain ⟨r,k,g⟩ := (m.beginning x).stream m.twin.simulates β
  have a := ((m.beginning x).exact_stream m.twin.simulates k).mpr ⟨β,g⟩
  exact ⟨r,a,m.follows_of x a g⟩

theorem only_paths (g : LineRun m.slots (m.framedSeed x) r) :
    ∃! β : Nat → Bool, m.follows x r β := by
  obtain ⟨β,h⟩ := ((m.beginning x).exact_stream m.twin.simulates g.run).mp g
  have b := m.follows_of x g h
  refine ⟨β,b,fun γ c => ?_⟩
  funext n
  have eq (l : Nat) : stem γ l=stem β l := by
    obtain ⟨i,a,_⟩ := c.2 l
    obtain ⟨k,d,_⟩ := b.1 i
    have e := a.symm.trans d
    have t := congrArg List.length e
    rw [stem_length,stem_length] at t
    rw [←t] at e; exact e
  have u := eq (n+1)
  rw [stem,stem,eq n,List.append_cancel_left_eq] at u
  exact (List.cons.inj u).1

end Machine₂
end Branch
end DepthS
