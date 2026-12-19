import DepthModes

/-! Communication with the two old descriptors. The same saved box is
read in three phases. The table itself is supplied by the initial term. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app

variable {a b k l r t u v x y z g f : Term} {d N n m : Nat}

def box (a b u v : Term) := pack b (pack a (env u v))
def booth (b : Term) := pad 44 (cell b)
def library (a : Term) := pad 27 (cell a)

theorem plainEnv (pu : Plain u) (pv : Plain v) : Plain (env u v) :=
  pv.pairing (pv.pairing (pu.pairing (plainCell pv.normal).normal).normal).normal

theorem plainBox (pa : Plain a) (pb : Plain b) (pu : Plain u) (pv : Plain v) :
    Plain (box a b u v) :=
  pack_plain pb.normal (pack_plain pa.normal (plainEnv pu pv).normal).normal

theorem launch (N : Nat) (pu : Plain u) (pv : Plain v) :
    Via N 25 (cell u ⋄ cell v) 30 (v ⋄ env u v) 8 := by
  have pm := plainCell pv.normal
  have h := pu.pairing pm.normal
  have g := pv.pairing h.normal
  have a := send N 25 pu.normal pm.normal
  have b := send N 26 pv.normal h.normal
  have c := preferR (N:=N) (d:=27) (by depth_choice) pu pm g.normal
  have i := send N 28 pv.normal g.normal
  have j := preferL (N:=N) (d:=29) (by depth_choice) pv h (plainEnv pu pv).normal
  exact a.comp (b.comp (c.comp (i.comp j)))

theorem unbox (p : priority N (d+1)=true) (pt : Plain t) (px : Plain x)
    (ny : nf y=true) : Via N d (pack t x ⋄ y) (d+2) (x ⋄ y) 2 :=
  (delay N d 1 (pt.pairing px.normal).normal ny).comp (preferR p pt px ny)

theorem oldLibrary (pa : Plain a) (pb : Plain b) (pu : Plain u) (pv : Plain v)
    (ny : nf y=true) : Via N 25 (box a b u v ⋄ y) 30 (v ⋄ y) 5 := by
  have h := plainEnv pu pv
  have i := unbox (N:=N) (d:=25) (by depth_choice) pb (pack_plain pa.normal h.normal) ny
  have j := unbox (N:=N) (d:=27) (by depth_choice) pa h ny
  have c := pv.pairing (pu.pairing (plainCell pv.normal).normal).normal
  exact i.comp (j.comp (preferL (by depth_choice) pv c ny))

private theorem firstTwo (p : priority N d=true) (q : priority N (d+1)=true)
    (pu : Plain u) (pv : Plain v) (ny : nf y=true) :
    Via N d (env u v ⋄ y) (d+2) (pair u (cell v) ⋄ y) 2 := by
  have c := pu.pairing (plainCell pv.normal).normal
  exact (preferR p pv (pv.pairing c.normal) ny).comp (preferR q pv c ny)

theorem oldFocus (pa : Plain a) (pb : Plain b) (pu : Plain u) (pv : Plain v)
    (ny : nf y=true) : Via N 9 (box a b u v ⋄ y) 16 (u ⋄ y) 7 := by
  have h := plainEnv pu pv
  have i := unbox (N:=N) (d:=9) (by depth_choice) pb (pack_plain pa.normal h.normal) ny
  have j := unbox (N:=N) (d:=11) (by depth_choice) pa h ny
  have k := firstTwo (N:=N) (d:=13) (by depth_choice) (by depth_choice) pu pv ny
  exact i.comp (j.comp (k.comp (preferL (by depth_choice) pu (plainCell pv.normal) ny)))

theorem oldCell (pa : Plain a) (pb : Plain b) (pu : Plain u) (pv : Plain v)
    (ny : nf y=true) : Via N 18 (box a b u v ⋄ y) 25 (cell v ⋄ y) 7 := by
  have h := plainEnv pu pv
  have i := unbox (N:=N) (d:=18) (by depth_choice) pb (pack_plain pa.normal h.normal) ny
  have j := unbox (N:=N) (d:=20) (by depth_choice) pa h ny
  have k := firstTwo (N:=N) (d:=22) (by depth_choice) (by depth_choice) pu pv ny
  exact i.comp (j.comp (k.comp (preferR (by depth_choice) pu (plainCell pv.normal) ny)))

theorem outerStart (pa : Plain a) (pu : Plain u) (pv : Plain v) :
    Via N 32 (library a ⋄ env u v) 61 (v ⋄ pair a (env u v)) 30 := by
  have h := plainEnv pu pv
  have k := pv.pairing (pu.pairing (plainCell pv.normal).normal).normal
  have i := delay N 32 27 (plainCell pa.normal).normal h.normal
  have j := send N 59 pa.normal h.normal
  exact i.comp (j.comp (preferL (by depth_choice) pv k (pa.pairing h.normal).normal))

theorem innerStart (pa : Plain a) (pb : Plain b) (pu : Plain u) (pv : Plain v) :
    Via N 2 (booth b ⋄ pack a (env u v)) 52 (u ⋄ pair b (pack a (env u v))) 51 := by
  have h := plainEnv pu pv
  have k := pack_plain pa.normal h.normal
  have nz := (pb.pairing k.normal).normal
  have i := delay N 2 44 (plainCell pb.normal).normal k.normal
  have j := send N 46 pb.normal k.normal
  have m := unbox (N:=N) (d:=47) (by depth_choice) pa h nz
  have n₀ := firstTwo (N:=N) (d:=49) (by depth_choice) (by depth_choice) pu pv nz
  exact i.comp (j.comp (m.comp (n₀.comp (preferL (by depth_choice) pu (plainCell pv.normal) nz))))

end DepthS
