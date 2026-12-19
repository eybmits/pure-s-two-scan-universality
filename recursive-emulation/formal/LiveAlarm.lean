import LiveFair

/-! A selected lamp on the opposite descriptor. For a fixed slot the
address never depends on a runtime configuration. Opening that lamp
uses only the guarded path steps of route. -/
namespace Live
open TwoScans TwoScans.Term TwoScans.Frames
open DirectMemory MultiwayFork DirectS Shield
local infixl:70 " ⋄ " => Term.app
variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

def alarmPath (j : Nat) : List Bool :=
  [true,true,true,true,false,false,false] ++ hops segV j ++ [false,true,true]

private theorem alarm_strip (e : Store Q Γ) (h : Heap Q Γ) :
    Link (e.call h) (route [true,true,true,true,false,false,false])
      (strip segV (mask e.tags h.opposite.tag) ⋄ e.arg h) := by
  let m := cellG (e.enc h.opposite)
  let j := pair (e.enc h.opposite) (e.ctx h)
  have hm : nf m = true := by simp [m]
  have hj : nf j = true := by simp [j]
  have start : Link (e.call h) R (e.next h) :=
    Live.project true (e.launch h) (hot_cap _)
  have r1 := cell (e.ne h.opposite) (e.nc h)
  have r2 := rgt (e.ne h.focus) hm hj (e.he _)
  have r3 := cell (e.ne h.opposite) hj
  have r4 := lft (e.ne h.opposite) (e.nc h) (e.na h) (e.he _)
  exact start.comp (r1.comp (r2.comp (r3.comp (r4.comp (e.toStripV h.opposite (e.na h))))))

private theorem alarm_route (j : Nat) :
    route (alarmPath j) =
      route [true,true,true,true,false,false,false] ⊙ₗ
        (route (hops segV j) ⊙ₗ jack) ⊙ₗ (R ⊙ₗ some) := by
  rw [alarmPath,List.append_assoc,route_append,route_append,seq_assoc _ jack,jack,seq_assoc L R]
  rfl

theorem alarm_on (e : Store Q Γ) (h : Heap Q Γ) :
    Link (e.call h) (route (alarmPath (e.tags.items.idxOf h.opposite.tag)))
      (e.arg h ⋄ pair cap (e.arg h)) := by
  rw [alarm_route]
  have k := strip_at (mask_at e.tags h.opposite.tag h.opposite.tag) segV (e.na h)
  rw [decide_eq_true rfl] at k
  exact (alarm_strip e h).comp (k.comp ((gate_on (e.na h)).comp (Link.id _)))

theorem alarm_off (e : Store Q Γ) (h : Heap Q Γ) {k : Desc.Tag Q Γ}
    (miss : k ≠ h.opposite.tag) :
    Block (e.call h) (route (alarmPath (e.tags.items.idxOf k))) := by
  rw [alarm_route]
  have q := strip_at (mask_at e.tags h.opposite.tag k) segV (e.na h)
  rw [decide_eq_false miss] at q
  intro t rt
  exact (alarm_strip e h).block (q.block (Block.comp (gate_off (e.na h)) some)) rt

end Live
