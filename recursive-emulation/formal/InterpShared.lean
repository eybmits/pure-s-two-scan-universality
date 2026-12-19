import InterpSerial

/-! A structural seed check that can share the entire directory. The supplied
subtree is itself checked, and the final equality is equality of terms. -/
namespace DepthS.Interpreter
open DirectMemory
open DirectTerminal (clock clock_succ)
open Live.Stream (Token)
open TwoScans TwoScans.Term
open DirectS (cell pair)

namespace Shared

def eqTree : (x y : Term) → Decidable (x=y)
  | .s, .s => isTrue rfl
  | .s, .app .. => isFalse (by simp)
  | .app .., .s => isFalse (by simp)
  | .app a b, .app c d =>
    withPtrEqDecEq _ _ fun _ =>
      let _ : Decidable (a=c) := eqTree a c
      let _ : Decidable (b=d) := eqTree b d
      decidable_of_iff (a=c ∧ b=d) (by simp)

variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] (e : Codebook Q Γ)

def base (lib : Term) (i : Desc.Tag Q Γ) (x : Term) :=
  pair (e.front i) (pair lib (pad 7 (cell x)))

def encode (lib : Term) (m : Mark Q) : List Γ → Term
  | [] => base e lib (Desc.baseEmpty m).tag e.zero
  | a::w => base e lib (Desc.initial m (a::w)).tag (encode lib m w)

theorem agrees (m : Mark Q) (w : List Γ) :
    encode e (library e.outer) m w = e.enc (Desc.initial m w) := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [encode,ih]; rfl

def build (lib : Term) (t : Tape Q Γ) :=
  Term.app (pad 25 (cell (encode e lib t.control t.focus)))
    (cell (encode e lib t.control t.opposite))

theorem builds (t : Tape Q Γ) : build e (library e.outer) t=e.seed t := by
  rw [build,agrees,agrees]
  rfl

def check (t : Tape Q Γ) (lib actual : Term) :=
  @decide _ (eqTree lib (library e.outer)) &&
  @decide _ (eqTree actual (build e lib t))

theorem check_iff (t : Tape Q Γ) (lib actual : Term) :
    check e t lib actual=true ↔ lib=library e.outer ∧ actual=e.seed t := by
  let _ : DecidableEq Term := eqTree
  unfold check
  rw [Bool.and_eq_true,decide_eq_true_iff,decide_eq_true_iff]
  apply and_congr_right
  intro h
  rw [h,builds]

end Shared
end DepthS.Interpreter
