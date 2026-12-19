import LiveSignal
import LiveMachine

namespace Live
open TwoScans TwoScans.Term TwoScans.Automata
open Flow
variable {p q : Sel}

private theorem along (path : List Bool) (h : Simple p) : Simple (route path ⊙ₗ p) := by
  induction path with
  | nil => exact h
  | cons i path ih =>
    rw [route,seq_assoc]
    exact Simple.seq (Simple.step _) ih

private theorem path_ok (i : Bool) (is : List Bool) : Simple (route (i::is)) := by
  induction is generalizing i with
  | nil =>
    have e : route [i] = step i := by
      funext t
      simp [route,seqS]
    rw [e]
    exact Simple.step _
  | cons j js ih => exact Simple.seq (Simple.step _) (ih j)

private theorem gate_ok (i : Nat) : Simple (take i) :=
  Simple.guard
    (Simple.seq (Simple.seq (Simple.step _) (Simple.seq (Simple.step _)
      (Simple.seq (Simple.step _) (Simple.step _))))
      (Simple.seq (along _ (Simple.seq (Simple.step _) (Simple.step _))) (Simple.step _)))
    (Simple.step _)

theorem bank_ok (n : Nat) (h : Simple p) : Simple (select n p) := by
  induction n with
  | zero => exact Simple.fail
  | succ _ ih => exact Simple.alt (Simple.seq (Simple.step _) h) (Simple.seq (Simple.step _) ih)

theorem router_ok (n m : Nat) (seg : List Bool) : Simple (switchOut n m seg) :=
  bank_ok m (Simple.seq
    (along _ (Simple.seq (Simple.step _) (Simple.step _)))
    (Simple.seq (Simple.step _) (Simple.step _)))

theorem simple_drive (n m : Nat) : Simple (drive n m) :=
  Simple.seq (router_ok _ _ _) (Simple.seq (router_ok _ _ _)
    (Simple.seq (Simple.step _) (Simple.seq (Simple.step _)
      (Simple.seq (Simple.step _) (Simple.step _)))))

theorem simple_unpack : Simple unpack :=
  Simple.seq (Simple.seq (Simple.step _) (Simple.step _))
    (Simple.seq (Simple.step _) (Simple.step _))
theorem simple_v : Simple toV := Simple.seq simple_unpack (Simple.step _)
theorem simple_u : Simple toU :=
  Simple.seq simple_unpack (Simple.seq (Simple.step _) (Simple.seq (Simple.step _) (Simple.step _)))
theorem simple_cell : Simple toCell :=
  Simple.seq simple_unpack (Simple.seq (Simple.step _) (Simple.seq (Simple.step _) (Simple.step _)))

theorem simple_library : Simple library :=
  Simple.loop (Simple.seq (gate_ok _) (Simple.step _))
    (Simple.seq (gate_ok _) simple_v) (Shrink.thenS (small _) shrink_v)

theorem simple_pop : Simple popS :=
  Simple.loop (Simple.alt (Simple.seq (gate_ok _) (Simple.step _))
    (Simple.seq (gate_ok _) simple_cell)) (Simple.seq (gate_ok _) simple_u)
      (Shrink.thenS (small _) shrink_u)

theorem simple_continue : Simple continueS :=
  Simple.alt (Simple.seq (gate_ok _) simple_cell)
    (Simple.alt (Simple.seq (gate_ok _) (Simple.seq simple_v
      (Simple.seq simple_library (Simple.step _))))
      (Simple.seq (gate_ok _) (Simple.seq simple_u simple_pop)))

theorem simple_seek : Simple seek :=
  Simple.seq (Simple.step _) (Simple.seq (Simple.step _) (Simple.seq (Simple.step _)
    (Simple.seq (Simple.step _) (Simple.seq simple_library (Simple.step _)))))

theorem simple_successor (n m : Nat) : Simple (successor n m) :=
  Simple.seq (Simple.step _) (Simple.seq simple_seek (Simple.seq (simple_drive n m) simple_continue))

theorem simple_bell (ports : List Nat) : Simple (bell ports) := by
  induction ports with
  | nil => exact Simple.fail
  | cons i is ih =>
    have h : Simple (route (alarmPath i)) := path_ok true
      ([true,true,true,false,false,false] ++ hops segV i ++ [false,true,true])
    exact Simple.alt h ih

theorem detect_regular (n m : Nat) (ports : List Nat) : Regular (detect n m ports) :=
  Simple.«until» (simple_bell ports) (simple_successor _ _) (successor_shrink _ _)

theorem test_regular (P : Type) [FinStates P] [DecidableEq P] : Regular (Universal.test P) :=
  detect_regular _ _ _

end Live
