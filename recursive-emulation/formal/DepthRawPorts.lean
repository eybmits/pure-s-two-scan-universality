import DepthRawQuery

/-! Compile both child locators to bounded navigation programs on
all inputs. Neither program is given an instruction table. -/
namespace Live.Branch.Raw.Query
open TwoScans TwoScans.Term
open DirectMemory MultiwayFork DirectS Shield
open Live.Flow
variable {B a b n m : Nat} {t u : Term} {p q : Sel}

def routeFits (ds : List Bool) : Fits B (route ds) (2*ds.length+1) := by
  induction ds with
  | nil => exact ⟨.stay,le_rfl,fun _ _ => rfl⟩
  | cons d ds ih =>
    rw [route,List.length_cons]
    exact ((Fits.go d).seq ih).relax (by omega)

theorem hopsLen (seg : List Bool) (n : Nat) :
    (hops seg n).length=(seg.length+1)*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hops,List.length_append,ih,Nat.mul_succ,List.length_cons]; omega

def jackFits : Fits B jack 3 := (Fits.go _).seq (Fits.go _)

def portFits (n : Nat) (seg : List Bool) :
    Fits B (port n seg) (2*((seg.length+1)*(n+1))+9) := by
  have r := routeFits (B:=B) (hops seg (n+1))
  rw [hopsLen] at r
  exact ((r.seq jackFits).seq ((Fits.go _).seq (Fits.go _))).relax (by omega)

def selectFits (h : Fits B p a) (m : Nat) :
    Fits B (select m p) ((a+5)*m+1) := by
  induction m with
  | zero => exact ⟨.fail,le_rfl,fun _ _ => rfl⟩
  | succ m ih =>
    rw [Nat.mul_succ]
    exact (((Fits.go false).seq h).alt ((Fits.go true).seq ih)).relax (by omega)

def takeFits (i : Nat) : Fits B (Flow.take i) (2*i+17) := by
  have r := routeFits (B:=B) (hops [] i)
  simp only [hopsLen,List.length_nil,Nat.zero_add,one_mul] at r
  have j : Fits B (L ⊙ₗ headPath) 7 :=
    (Fits.go _).seq ((Fits.go _).seq ((Fits.go _).seq (Fits.go _)))
  exact ((j.seq ((r.seq jackFits).seq (Fits.go _))).test (Fits.go _)).relax (by omega)

def unpackFits : Fits B unpack 7 :=
  ((Fits.go _).seq (Fits.go _)).seq ((Fits.go _).seq (Fits.go _))
def vFits : Fits B toV 9 := unpackFits.seq (Fits.go _)
def uFits : Fits B toU 13 :=
  unpackFits.seq ((Fits.go _).seq ((Fits.go _).seq (Fits.go _)))
def cellFits : Fits B toCell 13 :=
  unpackFits.seq ((Fits.go _).seq ((Fits.go _).seq (Fits.go _)))

def libraryFits : Fits B library (50*B+1) :=
  ((takeFits 0).seq (Fits.go _)).loop ((takeFits 1).seq vFits)
    (Shrink.thenS (small _) shrink_v)

def popFits : Fits B popS (102*B+1) :=
  (((takeFits 2).seq (Fits.go _)).alt ((takeFits 3).seq cellFits)).loop
    ((takeFits 4).seq uFits) (Shrink.thenS (small _) shrink_u)

def continueFits : Fits B continueS (152*B+150) := by
  have h := ((takeFits (B:=B) 5).seq cellFits).alt
    (((takeFits 6).seq (vFits.seq (libraryFits.seq (Fits.go true)))).alt
     ((takeFits 7).seq (uFits.seq popFits)))
  exact h.relax (by omega)

def seekFits : Fits B seek (50*B+11) :=
  ((Fits.go _).seq ((Fits.go _).seq ((Fits.go _).seq
    ((Fits.go _).seq (libraryFits.seq (Fits.go _)))))).relax (by omega)

def installFits : Fits B installPath 7 :=
  (Fits.go _).seq ((Fits.go _).seq ((Fits.go _).seq (Fits.go _)))

def bound (B n m : Nat) := 202*B+180+(26*n+54)*m

def chooseFits (B n m : Nat) (d : Bool) : Fits B (choose n m d) (bound B n m) := by
  have f := (Fits.go (B:=B) true).seq (seekFits.seq
    ((selectFits (portFits n segV) m).seq (selectFits (portFits n segU) m)))
  have g := (Fits.go (B:=B) d).seq (installFits.seq continueFits)
  apply (f.seq g).relax
  rw [show segV.length=3 by rfl,show segU.length=8 by rfl]
  simp only [bound,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
  omega

end Live.Branch.Raw.Query
