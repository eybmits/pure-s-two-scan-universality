import ClosedUniversal
import InterpComplement

/-! The 309-bit complement program on the fixed LO observer. It returns
the complement of the final bit, or the empty word for empty input. -/
namespace DepthS.Interpreter.ClosedLO

theorem example_correct (x : Bits) :
    SpineUniversal.Realizes program (seed Complement.binary x) (Part.some (Complement.value x)) := by
  have inv : (Complement.value x).reverse = Complement.value x := by
    unfold Complement.value
    cases x.reverse <;> rfl
  have gives := Script.produces (Complement.evaluates x)
    (Script.enters Complement.listing (by intro h; contradiction) x)
  obtain ⟨k,hit⟩ := (output Complement.binary x (Complement.value x)).mpr
    (by rw [inv]; exact transfer gives)
  constructor
  · intro i y h
    refine ⟨Part.mem_some_iff.mpr ?_,fun _ le => SpineUniversal.persistent program _ le h⟩
    have a := SpineUniversal.persistent program _ (le_max_left i k) h
    have b := SpineUniversal.persistent program _ (le_max_right i k) hit
    exact Option.some.inj (a.symm.trans b)
  · intro y h
    rw [Part.mem_some_iff.mp h]
    exact ⟨k,hit⟩

end DepthS.Interpreter.ClosedLO
