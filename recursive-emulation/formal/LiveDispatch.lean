import LiveRouter
namespace Live
open TwoScans TwoScans.Term TwoScans.Frames
open DirectMemory MultiwayFork DirectS Shield
open MultiwayObstruction (Reach)
local infixl:70 " ⋄ " => Term.app
variable {a b c d t u v w l r x y : Term}
open DirectMemory.Compiled (marker)
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

namespace Store
variable (e : Store Q Γ)

theorem enc_parts (i : Desc Q Γ) :
    ∃ z t, nf t=true ∧ e.enc i = pair (head e.tags i.tag z) t := by
  cases i
  · exact ⟨false,s,rfl,rfl⟩
  · refine ⟨false,_,?_,rfl⟩; simp
  · refine ⟨false,_,?_,rfl⟩; simp
  · refine ⟨_,_,?_,rfl⟩; simp

theorem toStripV (i : Desc Q Γ) (hx : nf x=true) :
    Link (e.enc i ⋄ x) (route [false,false]) (strip segV (mask e.tags i.tag) ⋄ x) := by
  obtain ⟨z,t,ht,j⟩ := e.enc_parts i
  rw [j]
  have h := head_nf e.tags i.tag z
  have n : nf (pair (strip segU (mask e.tags i.tag))
      (pair (strip [] (lamps i.tag z)) (s ⋄ marker e.tags i.tag)))=true := by
    simp [Compiled.marker]
  exact (lft h ht hx (head_hot _ _ _)).comp
    ((lft (strip_nf _ _) n hx (strip_hot _ _)).comp (Link.id _))

theorem toStripU (i : Desc Q Γ) (hx : nf x=true) :
    Link (e.enc i ⋄ x) (route [false,true,false]) (strip segU (mask e.tags i.tag) ⋄ x) := by
  obtain ⟨z,t,ht,j⟩ := e.enc_parts i
  rw [j]
  have h := head_nf e.tags i.tag z
  have n : nf (pair (strip [] (lamps i.tag z)) (s ⋄ marker e.tags i.tag))=true := by
    simp [Compiled.marker]
  exact (lft h ht hx (head_hot _ _ _)).comp
    ((rgt (strip_nf _ _) (by simp [n]) hx (strip_hot _ _)).comp
      ((lft (strip_nf _ _) n hx (strip_hot _ _)).comp (Link.id _)))

theorem presentV (u v : Desc Q Γ) : Present segV e.tags v.tag (envG (e.enc u) (e.enc v)) := by
  intro cmd nc
  have ne : nf (envG (e.enc u) (e.enc v))=true := by simp
  have hx : nf (pair cmd (envG (e.enc u) (e.enc v)))=true := by simp [nc]
  exact (cell nc ne).comp ((lft (e.ne v) (by simp) hx (e.he v)).comp (e.toStripV v hx))

theorem presentU (u v : Desc Q Γ) :
    Present segU e.tags u.tag (pack (e.second v.tag) (envG (e.enc u) (e.enc v))) := by
  intro cmd nc
  let a := envG (e.enc u) (e.enc v)
  let b := pack (e.second v.tag) a
  have na : nf a=true := by simp [a]
  have nb : nf b=true := by simp [b,na]
  have hx : nf (pair cmd b)=true := by simp [nc,nb]
  have f1 := rgt nf_cap (show nf (pair (e.second v.tag) a)=true by simp [na]) hx hot_cap
  have f2 := rgt (e.ns v.tag) na hx (e.hs _)
  have f3 := rgt (e.ne v) (show nf (pair (e.enc v) (pair (e.enc u) (cellG (e.enc v))))=true by simp) hx (e.he _)
  have f4 := rgt (e.ne v) (show nf (pair (e.enc u) (cellG (e.enc v)))=true by simp) hx (e.he _)
  have f5 := lft (e.ne u) (show nf (cellG (e.enc v))=true by simp) hx (e.he _)
  exact (cell nc nb).comp (f1.comp (f2.comp (f3.comp (f4.comp (f5.comp (e.toStripU u hx))))))
end Store

def putHead (k : Term) := feed (s ⋄ k) (feed s maker)
def installPath := L ⊙ₗ L ⊙ₗ R ⊙ₗ L

theorem sendFeed {g k z} (hg : nf g=true) (hk : nf k=true) (hz : nf z=true)
    (ng : nf (g ⋄ z)=true) (hot : Hot k) :
    Link (feed g k ⋄ z) L (k ⋄ (g ⋄ z)) :=
  project false (force_feed hg hk hz ng) (hot _)
theorem install (hk : nf a=true) (hot : Hot a) (hh : nf b=true) :
    Link (putHead a ⋄ b) installPath (pair a b ⋄ cellG (pair a b)) := by
  have hd : nf (pair a b)=true := by simp [hh,hk]
  have hn : nf (cellG (pair a b))=true := by simp [hd]
  have f1 := sendFeed (show nf (s ⋄ a)=true by simp [hk])
    (show nf (feed s maker)=true by simp) hh hd (hot_feed hot_maker _)
  have f2 := sendFeed nf_s nf_maker hd (by simp [hd]) hot_maker
  have f3 := Live.project true (force_maker hd) (hot_cell _ _)
  exact f1.comp (f2.comp (f3.comp (lft hd hn hn (hot_pair hot _))))
end Live
