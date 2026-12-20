import StandardOrders

namespace StandardS.Bridge
open TwoScans.Automata (Fold FinStates)
variable {I Q : Type} {q i : Nat} (e : Q ≃ Fin q) (j : I ≃ Fin i)

def rename (a : Fold Q) : Test q :=
  ⟨e a.leaf,fun l r => e (a.fork (e.symm l) (e.symm r))⟩

theorem rename_run (a : Fold Q) (t : Term) :
    (rename e a).run t = e (a.run (toT t)) := by
  induction t with
  | s => rfl
  | app l r ih jh =>
    rw [Test.run,ih,jh,toT,Fold.run]
    simp [rename]

theorem finite (f : FinStates Q) : ∃ n, Nonempty (Q ≃ Fin n) := by
  classical
  let _ : Fintype Q := Fintype.ofList f.enum f.covers
  exact ⟨_,⟨Fintype.equivFin Q⟩⟩

theorem regular {P : T → Prop} (h : TwoScans.Automata.Regular P) :
    Regular (fun t => P (toT t)) := by
  obtain ⟨Q,fi,a,g,h⟩ := h
  obtain ⟨n,⟨e⟩⟩ := finite fi
  refine ⟨n,rename e a,fun k => g (e.symm k),fun t => ?_⟩
  simp only [rename_run,Equiv.symm_apply_apply,h]

def cmd : Live.Reader.Cmd I → Cmd i
  | .fail => .fail
  | .stop => .stop
  | .move d k b => .move d (j k) b

variable (m : Live.Reader.Machine I Q)
def convert : Reader q i :=
  ⟨rename e m.label, j m.initial, fun k v => cmd j (m.table (j.symm k) (e.symm v))⟩

open Live.Reader (scan mark marked issue push)

theorem visit_eq (t : Term) (k : I) :
    (convert e j m).visit t (j k) = (scan m.table (mark m.label (toT t)).1 k).1 := by
  induction t generalizing k with
  | s =>
    simp only [Reader.visit,convert,rename,toT,mark,scan,Equiv.symm_apply_apply]
    cases m.table k m.label.leaf <;> rfl
  | app l r ih jh =>
    rw [Reader.visit]
    have lab : (convert e j m).label = rename e m.label := rfl
    have tab (v : Q) : (convert e j m).table (j k) (e v) = cmd j (m.table k v) := by
      simp [convert]
    simp only [lab,rename_run,tab,toT,Fold.run,mark,scan,
      (marked m.label (toT l)).1,(marked m.label (toT r)).1]
    generalize m.table k _ = a
    cases a with
    | move d k b =>
      cases d <;> cases b <;> simp only [cmd,issue,ih,jh] <;> rfl
    | _ => rfl

theorem read_eq (t : Term) :
    (convert e j m).read t = (m.run (toT t)).1 := by
  rw [Reader.read,show (convert e j m).start = j m.initial from rfl,visit_eq]; rfl

theorem regular_read {A : Option Word → Prop}
    (h : TwoScans.Automata.Regular (fun t => A (m.run t).1)) :
    Regular (fun t => A ((convert e j m).read t)) := by
  simp only [read_eq]; exact regular h

end StandardS.Bridge
