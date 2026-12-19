import LiveNext

/-! A successful successor observation strictly decreases the size of the
selected tree. Thus a scan of all visible steps has a finite bound from
the current term itself, without any information about the source run. -/
namespace Live
open TwoScans TwoScans.Term

private theorem after_route (path : List Bool) {p : Sel} (h : Shrink p) :
    Shrink (route path ⊙ₗ p) := by
  induction path with
  | nil => exact h
  | cons i path ih =>
    rw [route,seq_assoc]
    exact Shrink.thenS (shrink_step i) ih

theorem port_shrink (n : Nat) (seg : List Bool) : Shrink (port n seg) :=
  Shrink.thenS (after_route _ (Shrink.thenS (shrink_step false) (shrink_step true)))
    (Shrink.thenS (shrink_step true) (shrink_step false))

theorem drive_shrink (n m : Nat) : Shrink (drive n m) :=
  Shrink.thenS (select_shrink m _ (port_shrink n segV))
    (Shrink.thenS (select_shrink m _ (port_shrink n segU))
      (Shrink.thenS (shrink_step false) (Shrink.thenS (shrink_step false)
        (Shrink.thenS (shrink_step true) (shrink_step false)))))

theorem seek_shrink : Shrink seek :=
  Shrink.thenS (shrink_step true) (Shrink.thenS (shrink_step true)
    (Shrink.thenS (shrink_step true) (Shrink.thenS (shrink_step false)
      (Shrink.thenS shrink_library (shrink_step false)))))

theorem successor_shrink (n m : Nat) : Shrink (successor n m) :=
  Shrink.thenS (shrink_step true) (Shrink.thenS seek_shrink
    (Shrink.thenS (drive_shrink n m) shrink_continueS))

theorem iter_bound (sel : Sel) (sh : Shrink sel) {n : Nat} {t u : Term}
    (hit : iter sel n t = some u) : n < size t := by
  have := iter_size sh hit
  have := sizePos u
  omega

end Live
