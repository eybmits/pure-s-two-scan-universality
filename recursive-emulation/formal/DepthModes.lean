import DepthInstall

/-! The three uses of saved data. Numbers below are depths modulo the
period. In particular every use of a saved box starts with a fresh argument. -/
namespace DepthS
open TwoScans TwoScans.Term TwoScans.Frames
open DirectS DirectMemory
local infixl:70 " ⋄ " => Term.app

macro "depth_choice" : tactic => `(tactic| (first | (rw [pref_small _ (by decide)]; decide) | (rw [sl_small _ (by decide)]; decide)))

variable {a b k l r t u x y z g f : Term} {d N n m : Nat}

theorem Rband (i : Nat) (lo : 32 ≤ i) (hi : i ≤ 50) : priority N i=true := by
  rw [pref_small _ (by omega)]
  simp [rightFirst,lo,hi]

theorem libraryMode (n : Nat) (p : 0 < n) (ph : Plain t) (px : Plain x) (ny : nf y=true) :
    Via N 30 (record N n t x ⋄ y) 25 (x ⋄ y) (N+123) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le p
  rw [Nat.add_comm]
  have z := px.padAll (N+94)
  have f := (z.fanAll (i+1)).padAll 20
  have a := preferR (N:=N) (d:=30) (by depth_choice) ph (px.stored N (i+1)) ny
  have b := delay N 31 2 (f.fanAll 4).normal ny
  have c := fanLast (N:=N) (d:=33) 4 (fun j lt => Rband _ (by omega) (by omega)) f ny
  have d0 := delay N 38 20 (z.fanAll (i+1)).normal ny
  have e := fanFirst (N:=N) (d:=58) (by depth_choice) i z ny
  have last := (delay N 59 (N+94) px.normal ny).rebase (b:=25) (by unfold period; omega)
  exact a.comp (b.comp (c.comp (d0.comp (e.comp last))))

private theorem popStart (N n : Nat) (ph : Plain t) (px : Plain x) (ny : nf y=true) :
    Via N 16 (record N n t x ⋄ y) 41 (fan n (pad (N+94) x) ⋄ y) 25 := by
  have z := px.padAll (N+94)
  have f := (z.fanAll n).padAll 20
  have a := preferR (N:=N) (d:=16) (by depth_choice) ph (px.stored N n) ny
  have b := delay N 17 2 (f.fanAll 4).normal ny
  have c := preferR (N:=N) (d:=19) (by depth_choice) f (f.fanAll 3) ny
  have e := fanFirst (N:=N) (d:=20) (by depth_choice) 2 f ny
  have last := delay N 21 20 (z.fanAll n).normal ny
  exact a.comp (b.comp (c.comp (e.comp last)))

private theorem lastLeg (N d n : Nat) (h : 32 ≤ d) (hi : d+n ≤ 51)
    (px : Plain x) (ny : nf y=true) :
    Via N d (fan n (pad (N+94) x) ⋄ y) (d+n+1+(N+94)) (x ⋄ y) (N+94+(n+1)) :=
  (fanLast n (fun i le => Rband _ (by omega) (by omega)) (px.padAll (N+94)) ny).comp
    (delay N _ _ px.normal ny)

theorem popTurn (ph : Plain t) (px : Plain x) (ny : nf y=true) :
    Via N 16 (record N 1 t x ⋄ y) 9 (x ⋄ y) (N+121) :=
  (popStart N 1 ph px ny).comp ((lastLeg N 41 1 (by decide) (by decide) px ny).rebase
    (by unfold period; omega))

theorem popStraight (ph : Plain t) (px : Plain x) (ny : nf y=true) :
    Via N 16 (record N 10 t x ⋄ y) 18 (x ⋄ y) (N+130) :=
  (popStart N 10 ph px ny).comp ((lastLeg N 41 10 (by decide) (by decide) px ny).rebase
    (by unfold period; omega))

private theorem contStart (n : Nat) (r0 : priority N d=true) (l0 : strictL N (d+3))
    (ph : Plain t) (px : Plain x) (ny : nf y=true) :
    Via N d (record N n t x ⋄ y) (d+24) (fan n (pad (N+94) x) ⋄ y) 24 := by
  have z := px.padAll (N+94)
  have f := (z.fanAll n).padAll 20
  have a := preferR r0 ph (px.stored N n) ny
  have b := delay N (d+1) 2 (f.fanAll 4).normal ny
  have c := fanFirst l0 3 f ny
  have e := delay N (d+4) 20 (z.fanAll n).normal ny
  exact a.comp (b.comp (c.comp e))

theorem continueTurn (ph : Plain t) (px : Plain x) (ny : nf y=true) :
    Via N 26 (record N 1 t x ⋄ y) 18 (x ⋄ y) (N+120) :=
  (contStart (N:=N) (d:=26) 1 (by depth_choice) (by depth_choice) ph px ny).comp
    ((lastLeg N 50 1 (by decide) (by decide) px ny).rebase (by unfold period; omega))

theorem continueStraight (ph : Plain t) (px : Plain x) (ny : nf y=true) :
    Via N 8 (record N 10 t x ⋄ y) 9 (x ⋄ y) (N+129) :=
  (contStart (N:=N) (d:=8) 10 (by depth_choice) (by depth_choice) ph px ny).comp
    ((lastLeg N 32 10 (by decide) (by decide) px ny).rebase (by unfold period; omega))

end DepthS
