import ShieldRead
namespace Shield
open TwoScans TwoScans.Term TwoScans.Frames DirectS
open MultiwayObstruction (Reach)
open DirectMemory MultiwayFork
local infixl:70 " ⋄ " => Term.app
open MultiwayProduct (SetOfWords History)
open DirectMemory.Compiled (Key marker resultTag directory address)
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

variable {a b k h x u v : Term}

theorem cool {a} (ha : nf a=true) : ¬Dark a := by
  have n := (nf_iff_normal _).mp ha
  cases a with
  | s => exact fun p => absurd (show (0 : StarlingAlgebra.State) = 34 from p) (by decide)
  | app f z =>
    cases f with
    | s => exact StarlingAlgebra.one_short _
    | app g y =>
      cases g with
      | s => exact pair_cold _ _
      | app i j =>
        have classify : ∀ t, Normal t → (∃ l r, t = pair l r) ∨ (∃ w, t = s ⋄ w) ∨ t = s := by
          intro t nt
          induction t with
          | s => exact .inr (.inr rfl)
          | app l r ih _ =>
            rcases ih (nt.sub (.left .here)) with ⟨_,_,rfl⟩ | ⟨_,rfl⟩ | rfl
            · exact (nt _ (.root ..)).elim
            · exact .inl ⟨_,_,rfl⟩
            · exact .inr (.inl ⟨_,rfl⟩)
        rcases classify _ n with ⟨_,_,e⟩ | ⟨_,e⟩ | e <;> cases e

theorem goPair (tags : Tags Q Γ) (ha : nf a=true) (hb : nf b=true)
    (hx : nf x=true) (hot : Hot a) (bit : Bool) (p : List Bool) (op : Op Q Γ) :
    Route (pair a b ⋄ x) (read tags (bit::p,op))
      (pick bit (a ⋄ x) (b ⋄ x)) (read tags (p,op)) := by
  apply project bit (force_pair ha hb hx) (cold_pair _ _ _) (hot x) (quiet tags _)
  · apply quiet
    cases bit
    · exact cold_left (cool ha) _
    · exact cold_left (cool hb) _
  · intro l r rl _
    exact guide _ _ _ _ ((hot x).future rl)

theorem goCell (tags : Tags Q Γ) (hu : nf u=true) (hx : nf x=true)
    (p : List Bool) (op : Op Q Γ) :
    Route (cellG u ⋄ x) (read tags (true::p,op))
      (x ⋄ pair u x) (read tags (p,op)) :=
  project true (force_cell hu hx) (cold_pair _ _ _) (hot_cap _) (quiet tags _)
    (quiet tags _ _ (cold_left (cool hx) _))
    (fun _ _ h _ => guide _ _ _ _ ((hot_cap _).future h))

theorem goFeed (tags : Tags Q Γ) {g z} (hg : nf g=true) (hk : nf k=true) (hz : nf z=true)
    (ng : nf (g ⋄ z)=true) (hot : Hot k) (p : List Bool) (op : Op Q Γ) :
    Route (feed g k ⋄ z) (read tags (false::p,op))
      (k ⋄ (g ⋄ z)) (read tags (p,op)) :=
  project false (force_feed hg hk hz ng) (cold_pair _ _ _) (hot _) (quiet tags _)
    (quiet tags _ _ (cold_left (cool hk) _))
    (fun _ _ h _ => guide _ _ _ _ ((hot _).future h))

theorem goMaker (tags : Tags Q Γ) (hu : nf u=true) (p : List Bool) (op : Op Q Γ) :
    let n := cellG u
    Route (maker ⋄ (s ⋄ u)) (read tags (true::p,op))
      ((s ⋄ u ⋄ n) ⋄ n) (read tags (p,op)) :=
  project true (force_maker hu) (cold_pair _ _ _) (hot_cell _ _) (quiet tags _)
    (quiet tags _ _ (cold_pair _ _ _))
    (fun _ _ h _ => guide _ _ _ _ ((hot_cell _ _).future h))

theorem goTag (tags : Tags Q Γ) (op : Op Q Γ) (ok : Uses op)
    (k : Desc.Tag Q Γ) (hh : nf h=true) (hx : nf x=true) :
    Route (descG (marker tags k) h ⋄ x) (read tags ([],op))
      (h ⋄ x) (read tags (afterTag op k)) := by
  have nfL : nf (label (marker tags k))=true := by simp [Compiled.marker]
  exact project true (force_pair nfL hh hx) (cold_pair _ _ _) (hot_label _ _) (quiet tags _)
    (quiet tags _ _ (cold_left (cool hh) _))
    (fun _ _ h _ => seeTag tags op ok ((hot_label _ _).future h) (tag_stable tags k hx h))

theorem installRoute (tags : Tags Q Γ) (k : Desc.Tag Q Γ) (empty : Bool) (hh : nf h=true) :
    Route (put (marker tags k) ⋄ h) (read tags ([false,false,true,false],.built empty))
      (h ⋄ cellG (descG (marker tags k) h)) (read tags (afterTag (.built empty) k)) := by
  let t := marker tags k
  let d := descG t h
  let n := cellG d
  have ht : nf t=true := by simp [t,Compiled.marker]
  have hd : nf d=true := by simp [d,ht,hh]
  have hn : nf n=true := by simp [n,hd]
  let op : Op Q Γ := .built empty
  have f1 := goFeed tags (show nf (s ⋄ label t)=true by simp [ht])
    (show nf (feed s maker)=true by simp) hh hd (hot_feed hot_maker _) [false,true,false] op
  have f2 := goFeed tags nf_s nf_maker hd (by simp [hd]) hot_maker [true,false] op
  have f3 := goMaker tags hd [false] op
  have f4 := goPair tags hd hn hn (hot_desc _ _) false [] op
  have f5 := goTag tags op (by trivial) k hh hn
  exact (((f1.comp f2).comp f3).comp f4).comp f5
end Shield
