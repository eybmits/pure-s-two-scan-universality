import DepthPhysical

/-! Read either stack along one descending path. No directory is
traversed. A turn sets a one-bit flag to drop the next cell. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app
namespace Physical
variable {Q Γ : Type} {x y t a b u v : Term} {N : Nat}
local notation "Key" => Desc.Tag Q Γ

def omitFirst (d : Bool) (w : List Γ) := if d then w.tail else w

def KeyList.walk (a : KeyList Q Γ) : Nat → Term → Bool → List Γ
  | 0,_,_ => []
  | k+1,t,drop =>
    match a.head t with
    | none => []
    | some c =>
      let next := link a.slots t
      let tail := a.walk k next.1 next.2
      if drop then tail else c::tail

def KeyList.stack (a : KeyList Q Γ) (t : Term) := a.walk (size t) t false

def KeyList.extract (a : KeyList Q Γ) (x : Term) :=
  let u := leftStack x
  let v := rightStack x
  (a.control v).map fun m => Tape.mk m (a.stack u) (a.stack v)

variable [DecidableEq Q] [DecidableEq Γ] (e : Device Q Γ)

theorem base_smaller (m : Mark Q) (c : Γ) (u : Desc Q Γ) :
    size (e.enc u) < size (e.enc (.base m c u)) := by
  have b := size_pad 7 (cell (e.enc u))
  rw [Device.enc]
  simp only [Device.base,pair,cell,size] at b ⊢
  omega

theorem grown_smaller (d : Bool) (m : Mark Q) (c : Γ) (u v : Desc Q Γ) :
    size (e.enc u) + size (e.enc v) < size (e.enc (.grown d m c u v)) := by
  let t := e.saved v.tag (e.enc u) (e.enc v)
  have both : size (e.enc u)+size (e.enc v) ≤ size t := by
    simp only [t,Device.saved,box,pack,env,cell,pair,size]
    omega
  have w := size_stored e.slots (copies d) (by cases d <;> decide) t
  rw [Device.enc,record,pair,size]
  have z := sizePos t
  unfold t at *
  omega

theorem walk_enc (u : Desc Q Γ) (n : Nat) (drop : Bool) (le : size (e.enc u) ≤ n) :
    (keys e.toCodebook).walk n (e.enc u) drop = omitFirst drop u.contents := by
  induction n generalizing u drop with
  | zero => have := sizePos (e.enc u); omega
  | succ n ih =>
    rw [KeyList.walk,head_enc]
    cases u with
    | zero => cases drop <;> rfl
    | baseEmpty => cases drop <;> rfl
    | base m c u =>
      have lt := base_smaller e m c u
      rw [Desc.top]
      have k := ih u false (by omega)
      change (if drop then _ else _) = _
      simp only [keys,link_base] at *
      cases drop <;> exact (by simp only [k]; rfl)
    | grown d m c u v =>
      have lt := grown_smaller e d m c u v
      have m0 := ih v false (by omega)
      have m1 := ih u true (by omega)
      cases d <;> cases drop <;>
        simp only [Desc.top,keys,link_grown,Bool.false_eq_true,↓reduceIte] at * <;>
        simp only [m0,m1] <;> rfl

theorem stack_enc (u : Desc Q Γ) :
    (keys e.toCodebook).stack (e.enc u)=u.contents :=
  walk_enc e u _ false le_rfl

theorem tape {h : Heap Q Γ} {v : Tape Q Γ} (z : h.Represents v) :
    (keys e.toCodebook).extract (e.argument h)=some v := by
  obtain ⟨mark,_,l,r⟩ := z
  simp only [KeyList.extract,Device.argument,Device.saved,unbox_left,unbox_right,
    control_enc,stack_enc,mark,l,r]
  rfl

end Physical
end DepthS
