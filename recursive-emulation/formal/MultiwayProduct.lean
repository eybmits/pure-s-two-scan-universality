import MultiwayRetrospective

/-! A normal pair of slots permits the independent reduction of a native
machine term and a protected word-trie term. Intersection supplies exact
finite range, while all-reduct persistence is preserved by pairing. -/
namespace MultiwayProduct
open TwoScans TwoScans.Term TwoScans.Frames DirectMemory DirectS MultiwayFork
open MultiwayCuts MultiwayReport MultiwayRetrospective
abbrev History := List Bool
abbrev SetOfWords := Finset History

def PrefixClosed (I : SetOfWords) := ∀ a b : History, a++b ∈ I → a ∈ I

private theorem pair_step {t r z : Term} (s : Step (pair t r) z) :
    (∃ t', z = pair t' r ∧ Step t t') ∨ (∃ r', z = pair t r' ∧ Step r r') := by
  cases s with
  | left r child =>
    cases child with
    | left _ atom => cases atom
    | right _ edge => exact Or.inl ⟨_,rfl,edge⟩
  | right _ edge => exact Or.inr ⟨_,rfl,edge⟩

theorem pair_cone {t r z : Term} (reached : Reach (pair t r) z) :
    ∃ u v, z = pair u v ∧ Reach t u ∧ Reach r v := by
  induction reached with
  | refl => exact ⟨_,_,rfl,.refl,.refl⟩
  | tail _ edge ih =>
    obtain ⟨a,b,rfl,ra,rb⟩ := ih
    rcases pair_step edge with ⟨u,rfl,step⟩ | ⟨v,rfl,step⟩
    · exact ⟨_,_,rfl,ra.tail step,rb⟩
    · exact ⟨_,_,rfl,ra,rb.tail step⟩

theorem pair_lift {a b c d : Term} (ab : Reach a b) (cd : Reach c d) :
    Reach (pair a c) (pair b d) :=
  pair_reach ((Context.right .s .hole).lift ab) cd

def masked (D allowed : Term → SetOfWords) : Term → SetOfWords
  | .app (.app .s body) trie => D body ∩ allowed trie
  | _ => ∅

def Exact (e : Term) (D : Term → SetOfWords) (valid : History → Prop) :=
  ∀ I, PrefixClosed I → (∀ w ∈ I, valid w) → ∃ t, Reach e t ∧ D t = I

structure Permission (g : Term) (allowed : Term → SetOfWords) : Prop where
  persist {a b : Term} : Reach a b → allowed a ⊆ allowed b
  closed (t : Term) : PrefixClosed (allowed t)
  exactRange (I : SetOfWords) : PrefixClosed I → ∃ t, Reach g t ∧ allowed t = I

/-- A chosen finite ideal is exhibited exactly, including the empty ideal.
At joins of arbitrary raw branches additional valid histories may accumulate. -/
theorem product {e g : Term} {D A : Term → SetOfWords} {valid : History → Prop}
    (hist : Guarantees e D valid) (perm : Permission g A)
    (prefixValid : ∀ {a b}, valid (a++b) → valid a) :
    Guarantees (pair e g) (masked D A) valid ∧ Exact (pair e g) (masked D A) valid := by
  obtain ⟨sound,_,persist,pre,cofinal⟩ := hist
  have exactR : Exact (pair e g) (masked D A) valid := by
    intro I closed legal
    obtain ⟨t,rt,native⟩ := cofinal e .refl I legal
    obtain ⟨u,ru,mask⟩ := perm.exactRange I closed
    refine ⟨_,pair_lift rt ru,?_⟩
    change D t ∩ A u = I
    rw [mask,Finset.inter_eq_right.mpr native]
  have safe t w (rt : Reach (pair e g) t) (s : w ∈ masked D A t) : valid w := by
    obtain ⟨a,b,rfl,ha,hb⟩ := pair_cone rt
    exact sound _ _ ha (Finset.mem_inter.mp s).1
  have grows t u (rt : Reach (pair e g) t) (tu : Reach t u) : masked D A t ⊆ masked D A u := by
    obtain ⟨a,b,rfl,ha,hb⟩ := pair_cone rt
    obtain ⟨c,d,rfl,hc,hd⟩ := pair_cone tu
    exact Finset.inter_subset_inter (persist _ _ ha hc) (perm.persist hd)
  have occurs w (vw : valid w) : ∃ t, Reach (pair e g) t ∧ w ∈ masked D A t := by
    let I := w.inits.toFinset
    have mem (u : History) : u ∈ I ↔ u <+: w := by simp [I]
    have closed : PrefixClosed I := by
      intro a b h
      obtain ⟨k,hk⟩ := (mem _).mp h
      apply (mem _).mpr
      exact ⟨b++k,by simpa [List.append_assoc] using hk⟩
    have legal u (hu : u ∈ I) : valid u := by
      obtain ⟨k,hk⟩ := (mem _).mp hu
      exact prefixValid (hk ▸ vw : valid (u++k))
    obtain ⟨t,rt,eq⟩ := exactR I closed legal
    exact ⟨t,rt,eq ▸ ((mem _).mpr ⟨[],by simp⟩)⟩
  refine ⟨⟨safe,fun w => ⟨occurs w,fun ⟨t,p,m⟩ => safe t w p m⟩,grows,?_,?_⟩,exactR⟩
  · intro t a b rt s
    obtain ⟨x,y,rfl,hx,hy⟩ := pair_cone rt
    obtain ⟨v,f⟩ := Finset.mem_inter.mp s
    exact Finset.mem_inter.mpr ⟨pre _ _ _ hx v,perm.closed y _ _ f⟩
  · intro u ru I legal
    exact MultiwayObstruction.finite_reports_coexist (pair e g) (masked D A) grows I
      (fun w hw => occurs w (legal w hw)) ru

end MultiwayProduct
#print axioms MultiwayProduct.product
