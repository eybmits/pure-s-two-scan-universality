import DepthEquivalence

/-! No lost or spurious infinite paths under the local depth preference.
Every reduction run determines one sequence of source actions, and
any such sequence can be realized. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
namespace Branch
variable {X : Type} {N p q n : Nat} {t u v l r a b : Term}
variable {h : X} {d : Bool} {C D : Cut} {s₀ : Sector X} {M : Protocol N X}
open Sector Cut

def LineRun (N : Nat) (t : Term) (r : Nat → Term) :=
  r 0=t ∧ ∀ i, Line N 0 (r i) (r (i+1))

variable {r₀ : Nat → Term}

theorem LineRun.run (a : LineRun N t r₀) : Run N t r₀ :=
  ⟨a.1,fun i => (a.2 i).race⟩

theorem LineRun.to_at (a : LineRun N t r₀) (i) : Travel N 0 t (r₀ i) := by
  induction i with
  | zero => rw [a.1]
  | succ i ih => exact ih.tail (a.2 i)

def Single (C : Cut) : Prop := ∀ w v, C.contains w=true → C.contains v=true →
    w.length=v.length → w=v

theorem Single.thin (g : Single C) : Thin C := by
  induction C with
  | empty => trivial
  | node l r ih jh =>
    refine ⟨ih ?_,jh ?_,?_⟩
    · exact fun w v x y a => (List.cons.inj (g (false::w) (false::v) x y (by simp [a]))).2
    · exact fun w v x y a => (List.cons.inj (g (true::w) (true::v) x y (by simp [a]))).2
    by_cases q : l=empty
    · exact .inl q
    right
    cases l with
    | empty => contradiction
    | node =>
      cases r with
      | empty => rfl
      | node => have := g [false] [true] rfl rfl rfl; contradiction

theorem Single.chain (w) : Single (Branch.chain w) := by
  intro u v a b len
  rw [chain_iff] at a b
  rw [List.prefix_iff_eq_take.mp a,List.prefix_iff_eq_take.mp b,len]

theorem Align.exact_stream (ok : M.Simulates) (z : Align M (.root h) bud 0 t)
    (a : Run N t r₀) :
    LineRun N t r₀ ↔ ∃ β, ∀ w, seen N r₀ w ↔ w=stem β w.length := by
  have monotone {w i j} (le : i ≤ j) (hit : visible N (r₀ i) w=true) :
      visible N (r₀ j) w=true := by
    obtain ⟨_,k,_⟩ := z.path ok (a.prefix i)
    have path : Reach N 0 (r₀ i) (r₀ j) := by
      induction le with
      | refl => exact .refl
      | step _ ih => exact ih.tail (a.2 _)
    exact k.permanent ok path _ hit
  constructor
  · intro l
    obtain ⟨β,k⟩ := z.infinite ok a
    refine ⟨β,fun w => ⟨?_,?_⟩⟩
    · rintro ⟨i,g⟩
      obtain ⟨j,f⟩ := k w.length
      obtain ⟨C,x,y⟩ := z.travel ok thinBud (l.to_at (max i j))
      obtain ⟨v,rfl⟩ := y.maximal x.nonempty
      exact Single.chain v w _ ((x.visible_iff _).symm.trans (monotone (le_max_left i j) g))
        ((x.visible_iff _).symm.trans (monotone (le_max_right i j) f)) (by simp)
    · intro e; exact e.symm ▸ (k w.length)
  · rintro ⟨β,k⟩
    have th (i) : ∃ C, Align M (.root h) C 0 (r₀ i) ∧ Thin C := by
      obtain ⟨C,g,_⟩ := z.path ok (a.prefix i)
      refine ⟨C,g,Single.thin ?_⟩
      intro w v x y eq
      have l := (k w).mp ⟨i,(g.visible_iff w).trans x⟩
      have r := (k v).mp ⟨i,(g.visible_iff v).trans y⟩
      exact l.trans ((congrArg (stem β) eq).trans r.symm)
    refine ⟨a.1,fun i => ?_⟩
    obtain ⟨_,x,m⟩ := th i
    obtain ⟨_,y,n⟩ := th (i+1)
    exact (x.compare ok m (a.2 i) y).mpr n

variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

namespace Machine₂
variable (m : Machine₂ Q Γ) (x : Tape Q Γ)

theorem line_total (β : Nat → Bool) :
    ∃ r, LineRun m.slots (m.seed x) r ∧ ∀ w, seen m.slots r w ↔ w=stem β w.length := by
  obtain ⟨r,k,g⟩ := m.single_branch x β
  exact ⟨r,((m.compiler.start x).exact_stream m.compiler.simulates k).mpr ⟨β,g⟩,g⟩

theorem line_exact (k : LineRun m.slots (m.seed x) r₀) :
    ∃! β : Nat → Bool, ∀ w, seen m.slots r₀ w ↔ w=stem β w.length := by
  obtain ⟨β,a⟩ := ((m.compiler.start x).exact_stream m.compiler.simulates k.run).mp k
  refine ⟨β,a,fun γ b => ?_⟩
  funext n
  have eq (i) : stem γ i=stem β i := by
    have y := (a _).mp ((b (stem γ i)).mpr (by rw [stem_length]))
    rwa [stem_length] at y
  have u := eq (n+1)
  rw [stem,stem,eq n,List.append_cancel_left_eq] at u
  exact (List.cons.inj u).1

end Machine₂
end Branch
end DepthS
