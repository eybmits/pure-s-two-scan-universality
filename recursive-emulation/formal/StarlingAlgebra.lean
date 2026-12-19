import Std

/- Figure 14 of Barendregt, Endrullis, Klop and Waldmann, Dance of the
   Starlings (2016). The 35 right-hand columns contain 15 distinct
   functions. State q34 represents infinity. head-algebra.txt gives the
   same table in the original row and column order. -/
namespace StarlingAlgebra
inductive State where
  | q0 | q1 | q2 | q3 | q4 | q5 | q6 | q7 | q8 | q9 | q10 | q11 | q12 | q13 | q14 | q15 | q16 | q17 | q18 | q19 | q20 | q21 | q22 | q23 | q24 | q25 | q26 | q27 | q28 | q29 | q30 | q31 | q32 | q33 | q34
  deriving DecidableEq

instance (n : Nat) : OfNat State n where
  ofNat := match n with
    | 0 => .q0
    | 1 => .q1
    | 2 => .q2
    | 3 => .q3
    | 4 => .q4
    | 5 => .q5
    | 6 => .q6
    | 7 => .q7
    | 8 => .q8
    | 9 => .q9
    | 10 => .q10
    | 11 => .q11
    | 12 => .q12
    | 13 => .q13
    | 14 => .q14
    | 15 => .q15
    | 16 => .q16
    | 17 => .q17
    | 18 => .q18
    | 19 => .q19
    | 20 => .q20
    | 21 => .q21
    | 22 => .q22
    | 23 => .q23
    | 24 => .q24
    | 25 => .q25
    | 26 => .q26
    | 27 => .q27
    | 28 => .q28
    | 29 => .q29
    | 30 => .q30
    | 31 => .q31
    | 32 => .q32
    | 33 => .q33
    | _ => .q34

def act0 : State → State
  | .q0 => .q1
  | .q1 => .q6
  | .q2 => .q14
  | .q3 => .q18
  | .q4 | .q14 => .q8
  | .q5 | .q31 => .q10
  | .q6 => .q11
  | .q7 => .q26
  | .q9 | .q22 | .q27 => .q25
  | .q10 | .q20 | .q24 | .q25 => .q23
  | .q11 | .q13 => .q13
  | .q12 => .q31
  | .q16 | .q17 => .q22
  | .q18 => .q20
  | .q19 => .q32
  | .q21 => .q33
  | .q23 | .q33 | .q34 => .q34
  | .q26 => .q17
  | .q28 => .q30
  | .q30 => .q29
  | _ => .q24

def act1 : State → State
  | .q0 => .q2
  | .q1 => .q11
  | .q2 => .q16
  | .q3 | .q14 => .q20
  | .q4 | .q5 | .q13 => .q10
  | .q6 => .q8
  | .q7 => .q28
  | .q11 => .q17
  | .q12 | .q16 => .q29
  | .q15 | .q18 | .q20 => .q24
  | .q19 | .q27 => .q25
  | .q23 | .q25 | .q34 => .q34
  | _ => .q23

def act2 : State → State
  | .q0 => .q3
  | .q1 => .q13
  | .q2 => .q8
  | .q3 | .q6 | .q11 | .q13 => .q20
  | .q4 | .q5 | .q14 => .q10
  | .q7 | .q12 => .q29
  | .q15 | .q16 => .q24
  | .q19 | .q27 => .q25
  | .q23 | .q25 | .q32 | .q33 | .q34 => .q34
  | _ => .q23

def act3 : State → State
  | .q0 => .q4
  | .q1 => .q13
  | .q2 => .q9
  | .q3 => .q20
  | .q4 | .q5 | .q6 | .q11 | .q13 | .q14 => .q10
  | .q7 | .q12 => .q22
  | .q15 | .q16 => .q24
  | .q19 | .q27 => .q25
  | .q23 | .q25 | .q32 | .q33 | .q34 => .q34
  | _ => .q23

def act4 : State → State
  | .q0 => .q5
  | .q1 => .q13
  | .q2 | .q4 | .q5 | .q6 | .q11 | .q13 | .q14 => .q10
  | .q3 => .q20
  | .q7 | .q12 | .q15 | .q16 => .q24
  | .q19 | .q27 => .q25
  | .q23 | .q25 | .q32 | .q33 | .q34 => .q34
  | _ => .q23

def act5 : State → State
  | .q0 => .q7
  | .q1 => .q13
  | .q2 => .q17
  | .q3 => .q20
  | .q4 | .q5 => .q10
  | .q6 => .q22
  | .q7 | .q11 => .q30
  | .q8 | .q9 | .q10 | .q14 | .q17 | .q18 | .q20 | .q21 => .q23
  | .q12 => .q29
  | .q13 | .q15 | .q16 => .q24
  | .q19 | .q27 => .q25
  | _ => .q34

def act6 : State → State
  | .q0 => .q8
  | .q1 => .q13
  | .q2 => .q9
  | .q3 => .q20
  | .q4 | .q5 => .q10
  | .q6 | .q8 | .q9 | .q10 | .q11 | .q13 | .q14 | .q17 | .q18 | .q20 | .q21 => .q23
  | .q7 | .q12 => .q22
  | .q15 | .q16 => .q24
  | .q19 | .q27 => .q25
  | _ => .q34

def act7 : State → State
  | .q0 => .q9
  | .q1 => .q13
  | .q2 | .q4 | .q5 => .q10
  | .q3 => .q20
  | .q6 | .q8 | .q9 | .q10 | .q11 | .q13 | .q14 | .q17 | .q18 | .q20 | .q21 => .q23
  | .q7 | .q12 | .q15 | .q16 => .q24
  | .q19 | .q27 => .q25
  | _ => .q34

def act8 : State → State
  | .q0 | .q2 | .q4 | .q5 => .q10
  | .q1 => .q13
  | .q3 => .q20
  | .q6 | .q8 | .q9 | .q10 | .q11 | .q13 | .q14 | .q17 | .q18 | .q20 | .q21 => .q23
  | .q7 | .q12 | .q15 | .q16 => .q24
  | .q19 | .q27 => .q25
  | _ => .q34

def act9 : State → State
  | .q0 => .q12
  | .q1 => .q13
  | .q2 => .q17
  | .q3 => .q20
  | .q4 | .q5 => .q10
  | .q6 => .q22
  | .q7 => .q30
  | .q8 | .q9 | .q10 | .q14 | .q17 | .q18 | .q20 | .q21 => .q23
  | .q11 | .q12 => .q29
  | .q13 | .q15 | .q16 => .q24
  | .q19 | .q27 => .q25
  | _ => .q34

def act10 : State → State
  | .q0 => .q15
  | .q1 => .q13
  | .q2 | .q4 | .q5 => .q10
  | .q3 => .q20
  | .q6 | .q7 | .q11 | .q12 | .q13 | .q15 | .q16 => .q24
  | .q8 | .q9 | .q10 | .q14 | .q17 | .q18 | .q20 | .q21 => .q23
  | .q19 | .q27 => .q25
  | _ => .q34

def act11 : State → State
  | .q0 => .q8
  | .q1 => .q13
  | .q2 | .q4 | .q5 => .q10
  | .q3 => .q20
  | .q6 | .q8 | .q9 | .q10 | .q11 | .q13 | .q14 | .q17 | .q18 | .q20 | .q21 => .q23
  | .q7 | .q12 | .q15 | .q16 => .q24
  | .q19 | .q27 => .q25
  | _ => .q34

def act12 : State → State
  | .q0 => .q19
  | .q1 => .q13
  | .q2 | .q4 | .q5 => .q10
  | .q3 => .q20
  | .q6 | .q11 | .q13 | .q19 | .q27 => .q25
  | .q7 | .q12 | .q15 | .q16 => .q24
  | .q8 | .q9 | .q10 | .q14 | .q17 | .q18 | .q20 | .q21 => .q23
  | _ => .q34

def act13 : State → State
  | .q0 => .q21
  | .q1 => .q13
  | .q2 | .q4 | .q5 => .q10
  | .q3 => .q20
  | .q6 | .q8 | .q9 | .q10 | .q11 | .q13 | .q14 | .q17 | .q18 | .q20 | .q21 => .q23
  | .q7 | .q12 | .q15 | .q16 => .q24
  | .q19 | .q27 => .q25
  | _ => .q34

def act14 : State → State
  | .q0 => .q27
  | .q1 => .q13
  | .q2 | .q4 | .q5 => .q10
  | .q3 => .q20
  | .q6 | .q11 | .q13 | .q19 | .q27 => .q25
  | .q7 | .q12 | .q15 | .q16 => .q24
  | .q8 | .q9 | .q10 | .q14 | .q17 | .q18 | .q20 | .q21 => .q23
  | _ => .q34

def mul (x : State) : State → State
  | .q0 => act0 x
  | .q1 => act1 x
  | .q2 => act2 x
  | .q3 => act3 x
  | .q4 | .q5 => act4 x
  | .q6 => act5 x
  | .q7 | .q12 => act6 x
  | .q8 | .q17 | .q19 | .q21 | .q28 | .q29 | .q30 | .q32 => act7 x
  | .q11 | .q13 => act9 x
  | .q14 => act10 x
  | .q15 | .q16 => act11 x
  | .q18 => act12 x
  | .q20 => act13 x
  | .q26 | .q31 => act14 x
  | _ => act8 x

def states : List State := [.q0, .q1, .q2, .q3, .q4, .q5, .q6, .q7, .q8, .q9, .q10, .q11, .q12, .q13, .q14, .q15, .q16, .q17, .q18, .q19, .q20, .q21, .q22, .q23, .q24, .q25, .q26, .q27, .q28, .q29, .q30, .q31, .q32, .q33, .q34]
theorem member (x : State) : x ∈ states := by cases x <;> decide

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

def test (x y z : State) := mul (mul (mul 0 x) y) z == mul (mul x z) (mul y z)
/-- Check all 35 cubed instances of the S equation by definitional equality. -/
theorem all_tests : (states.all fun x => states.all fun y => states.all fun z => test x y z) = true := by rfl
theorem model (x y z : State) : mul (mul (mul 0 x) y) z = mul (mul x z) (mul y z) := by
  exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp all_tests x (member x)) y (member y)) z (member z))
theorem one_short (x : State) : mul 0 x ≠ 34 := by cases x <;> decide
theorem two_short (x y : State) : mul (mul 0 x) y ≠ 34 := by cases x <;> cases y <;> decide
theorem blocks (x : State) : mul 23 x = 34 := by cases x <;> rfl
theorem code_state (x : State) : mul (mul 0 23) x = 23 := by cases x <;> rfl

def pair (x y : State) := mul (mul 0 x) y
def dup (u : State) := pair (pair 0 u) (pair 0 u)
theorem fork_state (u v : State) : pair (dup u) (dup v) = 23 := by cases u <;> cases v <;> rfl

def twinClass : State → Bool
  | .q22 | .q23 | .q24 | .q29 | .q34 => true
  | _ => false
theorem in_twin (x y : State) : twinClass (mul (pair x y) (pair x y)) = true := by
  cases x <;> cases y <;> rfl
theorem twin_product (x y : State) : twinClass x = true → twinClass y = true → mul x y = 34 := by
  cases x <;> cases y <;> decide
theorem double_launch (a b c d : State) :
    mul (mul (pair a b) (pair a b)) (mul (pair c d) (pair c d)) = 34 :=
  twin_product _ _ (in_twin a b) (in_twin c d)

def layer1 : State → Bool
  | .q6 | .q8 | .q9 | .q10 | .q11 | .q13 | .q14 | .q16 | .q17 | .q18 | .q20
  | .q22 | .q23 | .q24 | .q25 | .q26 | .q28 | .q29 | .q30 | .q31 | .q32 | .q33 => true
  | _ => false
def layer2 : State → Bool
  | .q22 | .q23 | .q24 | .q25 | .q26 | .q28 | .q29 | .q30 | .q31 | .q32 | .q33 => true
  | _ => false
def layer3 : State → Bool
  | .q23 | .q25 => true
  | _ => false
theorem first_layer (x g : State) : layer1 (pair x g) = true := by cases x <;> cases g <;> rfl
theorem second_layer (x g : State) : layer1 x = true → layer2 (pair x g) = true := by
  cases x <;> cases g <;> decide
theorem third_layer (x g : State) : layer2 x = true → layer3 (pair x g) = true := by
  cases x <;> cases g <;> decide
theorem fourth_layer (x g : State) : layer3 x = true → pair x g = 23 := by
  cases x <;> cases g <;> decide

theorem four (x a b c d : State) : pair (pair (pair (pair x a) b) c) d = 23 :=
  fourth_layer _ _ (third_layer _ _ (second_layer _ _ (first_layer _ _)))

#print axioms model
end StarlingAlgebra
