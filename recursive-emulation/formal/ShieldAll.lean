import ShieldExact
import Mathlib.Data.Finset.Max
namespace Shield
open TwoScans TwoScans.Term TwoScans.Frames DirectS
open MultiwayObstruction (Reach)
open DirectMemory MultiwayFork
local infixl:70 " ⋄ " => Term.app
open MultiwayProduct (SetOfWords History)
open DirectMemory.Compiled (Key marker resultTag directory address)
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
open MultiwayPermissions (rootAnd empty_node left_node right_node)
variable {tags : Tags Q Γ} {δ : Choices Q Γ} {blank : Γ} {x y : Tape Q Γ} {t u : Term}
open MultiwayProduct (PrefixClosed)


def Ideal (δ : Choices Q Γ) (blank : Γ) (x : Tape Q Γ) (J : SetOfWords) :=
  PrefixClosed J ∧ ∀ w ∈ J, Legal δ blank x w

theorem ideal (rt : Reach (input tags δ blank x) t) :
    Ideal δ blank x (report tags t) := ⟨closed rt,fun _ h => sound rt h⟩

private theorem need {I J : SetOfWords} (sub : I ⊆ J) (ne : I ≠ J) (cl : PrefixClosed J) :
    ∃ w ∈ J, w ∉ I ∧ Ready I w := by
  have someW : (J \ I).Nonempty := by
    by_contra z
    apply ne
    exact Finset.Subset.antisymm sub (fun w h => by
      by_contra g
      exact z ⟨w,Finset.mem_sdiff.mpr ⟨h,g⟩⟩)
  obtain ⟨w,mem,mi⟩ := Finset.exists_min_image (J \ I) List.length someW
  obtain ⟨hit,miss⟩ := Finset.mem_sdiff.mp mem
  refine ⟨w,hit,miss,?_⟩
  rintro a b rfl nz
  by_contra h
  have k := mi a (Finset.mem_sdiff.mpr ⟨cl a b hit,h⟩)
  have := List.length_pos_iff.mpr nz
  rw [List.length_append] at k
  omega

theorem extension {t : Term} (rt : Reach (input tags δ blank x) t) {J : SetOfWords}
    (good : Ideal δ blank x J) (sub : report tags t ⊆ J) :
    ∃ u, Reach t u ∧ report tags u = J := by
  by_cases eq : report tags t = J
  · exact ⟨_,.refl,eq⟩
  obtain ⟨w,hw,missing,ready⟩ := need sub eq good.1
  obtain ⟨v,tv,upd⟩ := one_choice rt (good.2 w hw) ready
  have next : report tags v ⊆ J := upd.symm ▸ (Finset.insert_subset_iff.mpr ⟨hw,sub⟩)
  obtain ⟨z,vz,hit⟩ := extension (rt.trans tv) good next
  exact ⟨_,tv.trans vz,hit⟩
termination_by J.card - (report tags t).card
decreasing_by
  have en := Finset.card_le_card next
  rw [upd,Finset.card_insert_of_notMem missing] at en ⊢
  omega

/-- All future observations of every raw reduct, with no designated representatives. -/
theorem futures (rt : Reach (input tags δ blank x) t) (J : SetOfWords) :
    (∃ u, Reach t u ∧ report tags u = J) ↔
      Ideal δ blank x J ∧ report tags t ⊆ J := by
  constructor
  · rintro ⟨u,tu,rfl⟩
    exact ⟨ideal (rt.trans tu),persist rt tu⟩
  · exact fun h => extension rt h.1 h.2

theorem interval (rt : Reach (input tags δ blank x) t) {w}
    (leg : Legal δ blank x w) (ready : Ready (report tags t) w) :
    ∃ u, Reach t u ∧ report tags u = insert w (report tags t) ∧
      ∀ v, Reach t v → Reach v u → report tags v = report tags t ∨ report tags v = report tags u := by
  obtain ⟨u,tu,hu⟩ := one_choice rt leg ready
  exact ⟨u,tu,hu,fun _ tv vu => MultiwayChain.single_addition
    (out:=report tags) (fun _ _ h h' => persist h h') rt tv vu w hu⟩

theorem occurs (tags : Tags Q Γ) {w} (leg : Legal δ blank x w) :
    ∃ z, Reach (input tags δ blank x) z ∧ w ∈ report tags z := by
  let I := w.inits.toFinset
  have spec (a) : a ∈ I ↔ a <+: w := by simp [I]
  have hi : Ideal δ blank x I := by
    constructor
    · intro a b h
      obtain ⟨c,rfl⟩ := (spec _).mp h
      exact (spec _).mpr ⟨b++c,by simp⟩
    · intro a h
      obtain ⟨b,eq⟩ := (spec _).mp h
      obtain ⟨y,r⟩ := leg
      rw [←eq] at r
      obtain ⟨u,p⟩ := MultiwayReport.prefix_run δ blank a b r
      exact ⟨u,p⟩
  have ini : report tags (input tags δ blank x) = ∅ := node_blank .. 
  obtain ⟨z,r,eq⟩ := extension (tags:=tags) .refl hi (by rw [ini]; exact Finset.empty_subset _)
  exact ⟨_,r,by rw [eq]; exact (spec w).mpr ⟨[],by simp⟩⟩
end Shield
