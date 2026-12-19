import DepthBounds

/-! Space for one snapshot with maximal sharing. A private application
node costs one unit. Arbitrarily many references to a stored normal form
are allowed once all its distinct subterms have been accounted for. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app

def nodes : Term → Finset Term
  | s => {s}
  | app l r => insert (l ⋄ r) (nodes l ∪ nodes r)

variable {l r t u a b : Term} {L K : Finset Term} {i j : Nat}

theorem mem_nodes : u ∈ nodes t ↔ Occ u t := by
  induction t with
  | s =>
    simp only [nodes,Finset.mem_singleton]
    exact ⟨fun h => h ▸ .here,fun h => by cases h; rfl⟩
  | app l r ih jh =>
    simp only [nodes,Finset.mem_insert,Finset.mem_union,ih,jh]
    constructor
    · rintro (rfl|h|h)
      · exact .here
      · exact .left h
      · exact .right h
    · intro h
      cases h with
      | here => exact .inl rfl
      | left h => exact .inr (.inl h)
      | right h => exact .inr (.inr h)

theorem sub_nodes (h : Occ u t) : nodes u ⊆ nodes t :=
  fun _ m => mem_nodes.mpr ((mem_nodes.mp m).trans h)

theorem size_occ (h : Occ u t) : size u ≤ size t := by
  induction h with
  | here => exact Nat.le_refl _
  | left _ ih => simp only [size]; omega
  | right _ ih => simp only [size]; omega

inductive Packed (L : Finset Term) : Term → Nat → Prop
  | share {t : Term} : nf t=true → nodes t ⊆ L → Packed L t 0
  | fork {l r : Term} {i j : Nat} : Packed L l i → Packed L r j → Packed L (l ⋄ r) (i+j+1)

theorem Packed.mono (h : Packed L t i) (le : L ⊆ K) : Packed K t i := by
  induction h with
  | share a b => exact .share a (b.trans le)
  | fork _ _ ih jh => exact .fork ih jh

theorem Packed.collect (h : Packed L t i) (le : L ⊆ K) :
    ∃ B, K ⊆ B ∧ nodes t ⊆ B ∧ B.card ≤ K.card+i := by
  induction h generalizing K with
  | share _ sub => exact ⟨K,Finset.Subset.refl _,sub.trans le,le_rfl⟩
  | @fork l r i j _ _ ih jh =>
    obtain ⟨D,kd,ld,cd⟩ := ih le
    obtain ⟨E,de,re,ce⟩ := jh (le.trans kd)
    refine ⟨insert (l ⋄ r) E,(kd.trans de).trans (Finset.subset_insert _ _),?_,?_⟩
    · exact Finset.insert_subset_insert _ (Finset.union_subset (ld.trans de) re)
    · have := Finset.card_insert_le (l ⋄ r) E
      omega

theorem Packed.bound (h : Packed L t i) : (nodes t).card ≤ L.card+i := by
  obtain ⟨_,_,sub,c⟩ := h.collect (Finset.Subset.refl _)
  exact (Finset.card_le_card sub).trans c

theorem Packed.expose (h : Packed L (l ⋄ r) i) (active : nf (l ⋄ r)=false) :
    ∃ j k, i=j+k+1 ∧ Packed L l j ∧ Packed L r k := by
  cases h with
  | share a _ => simp [a] at active
  | fork a b => exact ⟨_,_,rfl,a,b⟩

theorem Inner.repack (step : Inner t u) (store : Packed L t i) :
    ∃ K j, L ⊆ K ∧ Packed K u j ∧ K.card+j ≤ L.card+i+2 := by
  induction step generalizing i L with
  | @root a b x h k =>
    obtain ⟨i,j,rfl,p,q⟩ := store.expose (nf_redex ..)
    obtain ⟨D,ld,fd,cd⟩ := p.collect (Finset.Subset.refl _)
    obtain ⟨E,de,xe,ce⟩ := q.collect ld
    have na : nf a=true := by simp at h; exact h.1
    have nb : nf b=true := by simp at h; exact h.2
    have aa : Packed E a 0 :=
      .share na ((sub_nodes (.left (.right .here))).trans (fd.trans de))
    have bb : Packed E b 0 :=
      .share nb ((sub_nodes (.right .here)).trans (fd.trans de))
    have xx : Packed E x 0 := .share k xe
    exact ⟨E,_,ld.trans de,.fork (.fork aa xx) (.fork bb xx),by omega⟩
  | @left a b r m ih =>
    have off : nf a=false := by
      cases z : nf a with
      | false => rfl
      | true => exact False.elim ((nf_iff_normal a).mp z b m.step)
    obtain ⟨j,k,rfl,p,q⟩ := store.expose (by simp [nf,off])
    obtain ⟨D,n,ld,g,c⟩ := ih p
    exact ⟨D,_,ld,.fork g (q.mono ld),by omega⟩
  | @right a b l m ih =>
    have off : nf a=false := by
      cases z : nf a with
      | false => rfl
      | true => exact False.elim ((nf_iff_normal a).mp z b m.step)
    obtain ⟨j,k,rfl,p,q⟩ := store.expose (by simp [nf,off])
    obtain ⟨D,n,ld,g,c⟩ := ih q
    exact ⟨D,_,ld,.fork (p.mono ld) g,by omega⟩

theorem packed_cost {v : Nat → Term} (h : ∀ i, Inner (v i) (v (i+1)))
    (start : Packed L (v 0) i) (n : Nat) :
    ∃ K j, Packed K (v n) j ∧ L ⊆ K ∧ K.card+j ≤ L.card+i+2*n := by
  induction n with
  | zero => exact ⟨L,i,start,Finset.Subset.refl _,by omega⟩
  | succ n ih =>
    obtain ⟨D,a,p,ld,q⟩ := ih
    obtain ⟨E,b,de,g,c⟩ := (h n).repack p
    exact ⟨E,b,g,ld.trans de,by omega⟩

theorem shared_cost {v : Nat → Term} (h : ∀ i, Inner (v i) (v (i+1))) (start : v 0=l ⋄ r)
    (nl : nf l=true) (nr : nf r=true) (n : Nat) :
    (nodes (v n)).card ≤ (nodes (v 0)).card + 2*n := by
  let L := nodes l ∪ nodes r
  have p : Packed L (v 0) 1 := by
    rw [start]
    exact Packed.fork (.share nl Finset.subset_union_left) (.share nr Finset.subset_union_right)
  have no : l ⋄ r ∉ L := by
    intro m
    have hl := sizePos l
    have hr := sizePos r
    rcases Finset.mem_union.mp m with a|a <;>
      have b := size_occ (mem_nodes.mp a) <;> simp only [size] at b <;> omega
  obtain ⟨_,_,a,_,b⟩ := packed_cost h p n
  rw [start,nodes,Finset.card_insert_of_notMem no]
  exact a.bound.trans b

end DepthS
