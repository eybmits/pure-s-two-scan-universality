import ConventionalGraph

/-!
Report only complete source instruction words. A projection lemma lifts
accuracy and exact finite extension from binary words to these words, even
at S reducts that have already begun an incomplete binary block.
-/

namespace Shield.FiniteBranching
open DirectMemory MultiwayFork
open MultiwayProduct (History)
open TwoScans
open MultiwayObstruction (Reach)

variable {Q Γ : Type} [Inhabited Γ] {N : Nat}


theorem encode_prefix (x y : List Act) : encode x <+: encode y ↔ x <+: y := by
  constructor
  · intro h
    induction x generalizing y with
    | nil => exact ⟨_,rfl⟩
    | cons a xs ih =>
      cases y with
      | nil =>
        have m := h.length_le
        have := (code_size a.1 a.2).1
        change (code a ++ encode xs).length ≤ 0 at m
        rw [List.length_append] at m
        unfold code at m
        omega
      | cons b ys =>
        obtain ⟨v,e⟩ := h
        change (code a ++ encode xs) ++ v = code b ++ encode ys at e
        rw [List.append_assoc] at e
        obtain ⟨rfl,k⟩ := code_unique e
        obtain ⟨u,h'⟩ := ih ys ⟨v,k⟩
        exact ⟨u,by rw [List.cons_append,h']⟩
  · rintro ⟨v,rfl⟩
    exact ⟨encode v,by simp [encode]⟩

theorem path_legal (M : Table Q Γ N) (x : Tape Q Γ) (w : List Act) :
    Legal (binary M) default (prepare N x) (encode w) ↔
      ∃ y, path M (lift x) w = some y := by
  constructor
  · rintro ⟨z,r⟩
    have e := (walk_iff _ _ _ _).mpr ⟨z,r,rfl⟩
    rw [prepared,path_exact] at e
    obtain ⟨u,p,_⟩ := Option.map_eq_some_iff.mp e
    exact ⟨_,p⟩
  · rintro ⟨y,p⟩
    obtain ⟨z,r,_⟩ := (source_iff _ _ _ _).mp p
    exact ⟨_,r⟩

abbrev Words := Finset (List Act)

def Good (M : Table Q Γ N) (x : Tape Q Γ) (J : Words) : Prop :=
  (∀ a b, a <+: b → b ∈ J → a ∈ J) ∧
  ∀ w ∈ J, ∃ y, path M (lift x) w = some y

def bits (J : Words) : MultiwayProduct.SetOfWords :=
  J.biUnion (fun w => (encode w).inits.toFinset)

theorem mem_bits {h : History} {J : Words} :
    h ∈ bits J ↔ ∃ w ∈ J, h <+: encode w := by simp [bits]

variable {M : Table Q Γ N} {x : Tape Q Γ} {J : Words}

theorem good_bits [DecidableEq Q] [DecidableEq Γ] (g : Good M x J) :
    Ideal (binary M) default (prepare N x) (bits J) := by
  constructor
  · intro a b m
    obtain ⟨w,j,l⟩ := mem_bits.mp m
    exact mem_bits.mpr ⟨w,j,List.IsPrefix.trans ⟨b,rfl⟩ l⟩
  · intro a m
    obtain ⟨w,j,b,e⟩ := mem_bits.mp m
    obtain ⟨y,r⟩ := (path_legal _ _ w).mpr (g.2 w j)
    rw [←e] at r
    exact MultiwayReport.prefix_run _ _ a b r

variable [DecidableEq Q] [DecidableEq Γ] {tags : Interface Q Γ N} {t u : Term}

def actions (tags : Interface Q Γ N) (t : Term) : Words :=
  (candidates tags t).filter fun a => encode a ∈ report tags t

omit [Inhabited Γ] in
theorem mem_actions (w : List Act) : w ∈ actions tags t ↔ encode w ∈ report tags t := by
  simp only [actions,Finset.mem_filter]
  exact ⟨And.right,fun p => ⟨candidate p,p⟩⟩

theorem action_exact (rt : Reach (origin tags M x) t) (w : List Act)
    (abs : Bool) (y : Site Q Γ) :
    visible tags abs t w y ↔ w ∈ actions tags t ∧ arrives M abs x w y := by
  rw [mem_actions]
  exact visible_exact rt

theorem good_actions (rt : Reach (origin tags M x) t) : Good M x (actions tags t) := by
  change Reach (input tags (binary M) default (prepare N x)) t at rt
  constructor
  · intro a b pre hb
    obtain ⟨v,e⟩ := (encode_prefix a b).mpr pre
    exact (mem_actions _).mpr (closed rt _ v (by rw [e]; exact (mem_actions _).mp hb))
  · intro w hw
    exact (path_legal _ _ w).mp (sound rt ((mem_actions _).mp hw))

theorem actions_persist (rt : Reach (origin tags M x) t) (tu : Reach t u) :
    actions tags t ⊆ actions tags u := by
  change Reach (input tags (binary M) default (prepare N x)) t at rt
  intro w m
  exact (mem_actions _).mpr (persist rt tu ((mem_actions _).mp m))

/-- The complete set of future observations of any reduct, on the full
alphabet of source instructions. No scheduling fairness is assumed. -/
theorem futures (rt : Reach (origin tags M x) t) (J : Words) :
    (∃ u, Reach t u ∧ actions tags u = J) ↔ Good M x J ∧ actions tags t ⊆ J := by
  constructor
  · rintro ⟨u,tu,rfl⟩
    exact ⟨good_actions (rt.trans tu),actions_persist rt tu⟩
  · rintro ⟨g,sub⟩
    change Reach (input tags (binary M) default (prepare N x)) t at rt
    have g1 := Shield.ideal rt
    have g2 := good_bits g
    have all : Ideal (binary M) default (prepare N x) (report tags t ∪ bits J) := by
      constructor
      · intro a b m
        exact Finset.mem_union.mpr ((Finset.mem_union.mp m).imp (g1.1 a b) (g2.1 a b))
      · intro w m
        exact (Finset.mem_union.mp m).elim (g1.2 w) (g2.2 w)
    obtain ⟨u,tu,e⟩ := Shield.extension rt all Finset.subset_union_left
    refine ⟨u,tu,?_⟩
    ext w
    rw [mem_actions,e,Finset.mem_union,mem_bits]
    constructor
    · rintro (m | ⟨v,j,pre⟩)
      · exact sub ((mem_actions _).mpr m)
      · exact g.1 w v ((encode_prefix w v).mp pre) j
    · intro m
      exact .inr ⟨w,m,⟨[],by simp⟩⟩

/-- A single action-history extension can be realized without extra histories
on any intermediate reduct between the chosen endpoints. -/
theorem one_action (rt : Reach (origin tags M x) t) (w : List Act)
    (g : Good M x (insert w (actions tags t))) :
    ∃ u, Reach t u ∧ actions tags u = insert w (actions tags t) ∧
      ∀ v, Reach t v → Reach v u → actions tags v = actions tags t ∨
        actions tags v = actions tags u := by
  obtain ⟨u,tu,e⟩ := (futures rt _).mpr ⟨g,Finset.subset_insert _ _⟩
  refine ⟨u,tu,e,?_⟩
  intro v tv vu
  have a := actions_persist rt tv
  have b := actions_persist (rt.trans tv) vu
  by_cases m : w ∈ actions tags v
  · exact .inr (Finset.Subset.antisymm b (by rw [e]; exact Finset.insert_subset_iff.mpr ⟨m,a⟩))
  · apply Or.inl
    refine Finset.Subset.antisymm ?_ a
    intro q h
    have mem := b h
    rw [e] at mem
    exact (Finset.mem_insert.mp mem).resolve_left (by rintro rfl; exact m h)

end Shield.FiniteBranching
