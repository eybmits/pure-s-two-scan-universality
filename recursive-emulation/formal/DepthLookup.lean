import DepthCompile

/-! Enter the right row without any consultation of a transition table
by the reduction order. Unselected rows remain behind a single delay. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
def libraryDepth {Q Γ} : Desc Q Γ → Nat
  | .grown _ _ _ _ v => libraryDepth v + 1
  | _ => 0

def dispatchCost {Q Γ} (N : Nat) (h : Heap Q Γ) :=
  period N * libraryDepth h.opposite + 2*N + 240

namespace Device
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
variable (e : Device Q Γ)
variable {x y t a b : Term}
local notation "Key" => Desc.Tag Q Γ

private theorem parts (u : Desc Q Γ) : ∃ a b, Plain a ∧ Plain b ∧
    e.enc u = pair (pair a (e.ports u.tag)) b := by
  have h := (plainCell e.pZero.normal).padAll 19
  cases u with
  | zero => exact ⟨_,_,plain_s,plain_s,rfl⟩
  | baseEmpty => exact ⟨_,_,h,e.pLibrary.pairing ((plainCell e.pZero.normal).padAll 7).normal,rfl⟩
  | base _ _ t =>
    exact ⟨_,_,h,e.pLibrary.pairing ((plainCell (e.plain t).normal).padAll 7).normal,rfl⟩
  | grown b _ _ u v =>
    exact ⟨_,_,h,(e.pSaved v.tag (e.plain u) (e.plain v)).stored _ (copies b),rfl⟩

theorem read (op : Bool) (u : Desc Q Γ) (nx : nf x=true) :
    Via e.slots (readPhase op) (e.enc u ⋄ x) (readPhase op+3)
      (pulse e.slots op (e.rank op u.tag) ⋄ x) 3 := by
  obtain ⟨a,b,pa,pb,k⟩ := e.parts u
  rw [k]
  have c := e.pPorts u.tag
  have f := preferL (N:=e.slots) (d:=readPhase op) (by cases op <;> depth_choice)
    (pa.pairing c.normal) pb nx
  have g := preferR (N:=e.slots) (d:=readPhase op+1) (by cases op <;> depth_choice) pa c nx
  have h := pulse_plain e.slots false (e.rank false u.tag)
  have i := pulse_plain e.slots true (e.rank true u.tag)
  cases op
  · exact f.comp (g.comp (preferL (by depth_choice) h i nx))
  · exact f.comp (g.comp (preferR (by depth_choice) h i nx))

theorem lookup (op : Bool) (u : Desc Q Γ) (px : Plain x)
    {row : Key → Term} (hn : ∀ i, nf (row i)=true) :
    let k := rows row (e.index op).items
    Via e.slots (readPhase op) (e.enc u ⋄ pair k x) 2
      (row ((e.index op).key u.tag) ⋄ pack k x) (e.slots+(131-readPhase op)) := by
  have k := rows_plain hn (e.index op).items
  have r := e.read op u (k.pairing px.normal).normal
  exact (r.comp ((transmit op (e.lt op u.tag) k px).comp
    (selectRow hn (pack_plain k.normal px.normal).normal _ _
      ((e.index op).covers u.tag) (e.fits op)))).cost (by
        have := e.lt op u.tag
        have rb : readPhase op ≤ 61 := by cases op <;> decide
        unfold pulseLength Codebook.rank at *
        omega)

theorem libraryFrom (u : Desc Q Γ) (lib : u.hasLibrary=true) (nx : nf x=true) :
    Via e.slots 30 (e.enc u ⋄ x) 32 (library e.outer ⋄ x) (period e.slots * libraryDepth u + 2) := by
  have baseCase (i : Key) {t : Term} (pt : Plain t) :
      Via e.slots 30 (e.base i t ⋄ x) 32 (library e.outer ⋄ x) 2 := by
    have g := (plainCell pt.normal).padAll 7
    have t0 := preferR (N:=e.slots) (d:=30) (by depth_choice) (e.pFront i)
      (e.pLibrary.pairing g.normal) nx
    exact t0.comp (preferL (by depth_choice) e.pLibrary g nx)
  induction u with
  | zero => contradiction
  | baseEmpty => exact baseCase _ e.pZero
  | base => exact baseCase _ (e.plain _)
  | grown b m c u v _ ih =>
    let w := Desc.grown b m c u v
    have pos : 0 < copies b := by cases b <;> decide
    have a := libraryMode (N:=e.slots) _ pos (e.pFront w.tag)
      (e.pSaved v.tag (e.plain u) (e.plain v)) nx
    have f := oldLibrary (N:=e.slots) e.pOuter (e.pInner v.tag) (e.plain u) (e.plain v) nx
    exact (a.comp (f.comp (ih lib))).cost (by
      rw [libraryDepth,Nat.mul_succ]; unfold period; omega)

theorem dispatch (h : Heap Q Γ) (lib : h.opposite.hasLibrary=true) :
    Via e.slots 25 (e.call h) 2 (e.row h.focus.tag h.opposite.tag ⋄ e.argument h) (dispatchCost e.slots h) := by
  have pu := e.plain h.focus
  have pv := e.plain h.opposite
  have pe := plainEnv pu pv
  have a := launch e.slots pu pv
  have b := e.libraryFrom h.opposite lib pe.normal
  have c := outerStart (N:=e.slots) e.pOuter pu pv
  have d := e.lookup true h.opposite pe (fun i => (e.pBooth i).normal)
  simp only [show readPhase true=61 from rfl] at d
  rw [e.opposite_inner] at d
  have f := innerStart (N:=e.slots) e.pOuter (e.pInner h.opposite.tag) pu pv
  have g := e.lookup false h.focus (pack_plain e.pOuter.normal pe.normal)
    (fun i => e.rowNF i h.opposite.tag)
  simp only [show readPhase false=52 from rfl] at g
  rw [e.rowFocus] at g
  exact (a.comp (b.comp (c.comp (d.comp (f.comp g))))).cost (by unfold dispatchCost; omega)

end Device

namespace Codebook
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
variable (e : Codebook Q Γ)

theorem dispatch (h : Heap Q Γ) (lib : h.opposite.hasLibrary=true) :
    Via e.slots 25 (e.call h) 2 (e.command h.focus.tag h.opposite.tag ⋄ e.argument h) (dispatchCost e.slots h) := e.device.dispatch h lib

end Codebook
end DepthS
