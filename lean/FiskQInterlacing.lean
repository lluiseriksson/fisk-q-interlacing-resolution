/-
  FiskQInterlacing.lean
  Init-only Lean 4.36.0 formalization of core algebraic theorems and exact
  certificates for the complete resolution of Fisk (2008, arXiv:math/0612833)
  Questions 101, 102, 103, and 104.

  Author: Lluis Eriksson
  Constructive Init-only proofs; axioms strictly contained in {propext, Quot.sound}.
-/

namespace FiskQInterlacing

/-! ### Constructive Init-only Polynomial Reflection Engine over Z (0 Classical Axioms) -/

/-- Generic dense polynomial layer `List R` over a coefficient type `R`,
    structurally recursive on `List` with zero classical axioms. -/
private def addL {R : Type} (addR : R → R → R) : List R → List R → List R
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => addR a b :: addL addR ps qs

private def negL {R : Type} (negR : R → R) : List R → List R
  | [] => []
  | a :: ps => negR a :: negL negR ps

private def mulL {R : Type} (zeroR : R) (addR mulR : R → R → R) : List R → List R → List R
  | [], _ => []
  | a :: ps, q => addL addR (q.map (mulR a)) (zeroR :: mulL zeroR addR mulR ps q)

private def isZeroL {R : Type} (zR : R → Bool) : List R → Bool
  | [] => true
  | a :: ps => zR a && isZeroL zR ps

private def evalL {R : Type} (evR : R → Int) (x : Int) : List R → Int
  | [] => 0
  | a :: ps => evR a + x * evalL evR x ps

private theorem evalL_addL {R : Type} (addR : R → R → R) (evR : R → Int) (x : Int)
    (hadd : ∀ a b, evR (addR a b) = evR a + evR b) (p q : List R) :
    evalL evR x (addL addR p q) = evalL evR x p + evalL evR x q := by
  induction p generalizing q with
  | nil => simp only [addL, evalL, Int.zero_add]
  | cons a ps ih =>
    cases q with
    | nil => simp only [addL, evalL, Int.add_zero]
    | cons b qs =>
      simp only [addL, evalL, hadd, ih qs, Int.mul_add]
      omega

private theorem evalL_negL {R : Type} (negR : R → R) (evR : R → Int) (x : Int)
    (hneg : ∀ a, evR (negR a) = -evR a) (p : List R) :
    evalL evR x (negL negR p) = -evalL evR x p := by
  induction p with
  | nil => rfl
  | cons a ps ih =>
    simp only [negL, evalL, hneg, ih, Int.mul_neg]
    omega

private theorem evalL_map_mul {R : Type} (mulR : R → R → R) (evR : R → Int) (x : Int)
    (hmul : ∀ a b, evR (mulR a b) = evR a * evR b) (a : R) (q : List R) :
    evalL evR x (q.map (mulR a)) = evR a * evalL evR x q := by
  induction q with
  | nil => simp only [List.map, evalL, Int.mul_zero]
  | cons b qs ih =>
    simp only [List.map, evalL, hmul, ih, Int.mul_add]
    have hcomm : x * (evR a * evalL evR x qs) = evR a * (x * evalL evR x qs) := by
      rw [← Int.mul_assoc, Int.mul_comm x (evR a), Int.mul_assoc]
    rw [hcomm]

private theorem evalL_mulL {R : Type} (zeroR : R) (addR mulR : R → R → R) (evR : R → Int) (x : Int)
    (hz : evR zeroR = 0)
    (hadd : ∀ a b, evR (addR a b) = evR a + evR b)
    (hmul : ∀ a b, evR (mulR a b) = evR a * evR b) (p q : List R) :
    evalL evR x (mulL zeroR addR mulR p q) = evalL evR x p * evalL evR x q := by
  induction p with
  | nil => simp only [mulL, evalL, Int.zero_mul]
  | cons a ps ih =>
    simp only [mulL, evalL_addL addR evR x hadd, evalL_map_mul mulR evR x hmul,
               evalL, hz, Int.zero_add, ih, Int.add_mul, Int.mul_assoc]

private theorem evalL_of_isZeroL {R : Type} (zR : R → Bool) (evR : R → Int) (x : Int)
    (hz : ∀ a, zR a = true → evR a = 0) (p : List R) (h : isZeroL zR p = true) :
    evalL evR x p = 0 := by
  induction p with
  | nil => rfl
  | cons a ps ih =>
    simp only [isZeroL, Bool.and_eq_true] at h
    simp only [evalL, hz a h.1, ih h.2, Int.mul_zero, Int.add_zero]

/- 1-variable polynomials P1 = List Int -/
private abbrev P1 := List Int
private def add1 : P1 → P1 → P1 := addL (· + ·)
private def neg1 : P1 → P1 := negL (-·)
private def sub1 (p q : P1) : P1 := add1 p (neg1 q)
private def mul1 : P1 → P1 → P1 := mulL 0 (· + ·) (· * ·)
private def pow1 (p : P1) : Nat → P1 | 0 => [1] | k + 1 => mul1 (pow1 p k) p
private def isZeroInt : Int → Bool
  | Int.ofNat 0 => true
  | _ => false

private theorem eq_zero_of_isZeroInt (a : Int) (h : isZeroInt a = true) : a = 0 := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ _ => cases h
  | negSucc _ => cases h

private def isZ1 : P1 → Bool := isZeroL isZeroInt
private def ev1 (x : Int) : P1 → Int := evalL id x
private def c1 (k : Int) : P1 := [k]
private def x1 : P1 := [0, 1]

private theorem ev1_add (x : Int) (p q : P1) : ev1 x (add1 p q) = ev1 x p + ev1 x q :=
  evalL_addL _ id x (fun _ _ => rfl) p q
private theorem ev1_neg (x : Int) (p : P1) : ev1 x (neg1 p) = -ev1 x p :=
  evalL_negL _ id x (fun _ => rfl) p
private theorem ev1_sub (x : Int) (p q : P1) : ev1 x (sub1 p q) = ev1 x p - ev1 x q := by
  simp only [sub1, ev1_add, ev1_neg]; omega
private theorem ev1_mul (x : Int) (p q : P1) : ev1 x (mul1 p q) = ev1 x p * ev1 x q :=
  evalL_mulL 0 _ _ id x rfl (fun _ _ => rfl) (fun _ _ => rfl) p q
private theorem ev1_pow (x : Int) (p : P1) (k : Nat) : ev1 x (pow1 p k) = (ev1 x p) ^ k := by
  induction k with
  | zero => simp only [pow1, ev1, evalL, id, Int.mul_zero, Int.add_zero, Int.pow_zero]
  | succ k ih => simp only [pow1, ev1_mul, ih, Int.pow_succ]
private theorem ev1_c (x k : Int) : ev1 x (c1 k) = k := by
  simp only [c1, ev1, evalL, id, Int.mul_zero, Int.add_zero]
private theorem ev1_x (x : Int) : ev1 x x1 = x := by
  simp only [x1, ev1, evalL, id, Int.mul_zero, Int.add_zero, Int.mul_one, Int.zero_add]
private theorem ev1_eq (x : Int) (p q : P1) (h : isZ1 (sub1 p q) = true) :
    ev1 x p = ev1 x q := by
  have h0 : ev1 x (sub1 p q) = 0 :=
    evalL_of_isZeroL isZeroInt id x eq_zero_of_isZeroInt _ h
  rw [ev1_sub] at h0; omega

/- 2-variable polynomials P2 = List P1 -/
private abbrev P2 := List P1
private def add2 : P2 → P2 → P2 := addL add1
private def neg2 : P2 → P2 := negL neg1
private def sub2 (p q : P2) : P2 := add2 p (neg2 q)
private def mul2 : P2 → P2 → P2 := mulL [] add1 mul1
private def pow2 (p : P2) : Nat → P2 | 0 => [[1]] | k + 1 => mul2 (pow2 p k) p
private def isZ2 : P2 → Bool := isZeroL isZ1
private def ev2 (x y : Int) : P2 → Int := evalL (ev1 x) y
private def c2 (k : Int) : P2 := [[k]]
private def x2 : P2 := [[0, 1]]
private def y2 : P2 := [[], [1]]

private theorem ev2_add (x y : Int) (p q : P2) : ev2 x y (add2 p q) = ev2 x y p + ev2 x y q :=
  evalL_addL add1 (ev1 x) y (ev1_add x) p q
private theorem ev2_neg (x y : Int) (p : P2) : ev2 x y (neg2 p) = -ev2 x y p :=
  evalL_negL neg1 (ev1 x) y (ev1_neg x) p
private theorem ev2_sub (x y : Int) (p q : P2) : ev2 x y (sub2 p q) = ev2 x y p - ev2 x y q := by
  simp only [sub2, ev2_add, ev2_neg]; omega
private theorem ev2_mul (x y : Int) (p q : P2) : ev2 x y (mul2 p q) = ev2 x y p * ev2 x y q :=
  evalL_mulL [] add1 mul1 (ev1 x) y rfl (ev1_add x) (ev1_mul x) p q
private theorem ev2_pow (x y : Int) (p : P2) (k : Nat) : ev2 x y (pow2 p k) = (ev2 x y p) ^ k := by
  induction k with
  | zero => simp only [pow2, ev2, evalL, ev1, id, Int.mul_zero, Int.add_zero, Int.pow_zero]
  | succ k ih => simp only [pow2, ev2_mul, ih, Int.pow_succ]
private theorem ev2_c (x y k : Int) : ev2 x y (c2 k) = k := by
  simp only [c2, ev2, evalL, ev1, id, Int.mul_zero, Int.add_zero]
private theorem ev2_x (x y : Int) : ev2 x y x2 = x := by
  simp only [x2, ev2, evalL, ev1, id, Int.mul_zero, Int.add_zero, Int.mul_one, Int.zero_add]
private theorem ev2_y (x y : Int) : ev2 x y y2 = y := by
  simp only [y2, ev2, evalL, ev1, id, Int.mul_zero, Int.add_zero, Int.mul_one, Int.zero_add]
private theorem ev2_eq (x y : Int) (p q : P2) (h : isZ2 (sub2 p q) = true) :
    ev2 x y p = ev2 x y q := by
  have h0 : ev2 x y (sub2 p q) = 0 :=
    evalL_of_isZeroL isZ1 (ev1 x) y
      (fun a ha => evalL_of_isZeroL isZeroInt id x eq_zero_of_isZeroInt a ha) _ h
  rw [ev2_sub] at h0; omega

/- 3-variable polynomials P3 = List P2 -/
private abbrev P3 := List P2
private def add3 : P3 → P3 → P3 := addL add2
private def neg3 : P3 → P3 := negL neg2
private def sub3 (p q : P3) : P3 := add3 p (neg3 q)
private def mul3 : P3 → P3 → P3 := mulL [] add2 mul2
private def pow3 (p : P3) : Nat → P3 | 0 => [[[1]]] | k + 1 => mul3 (pow3 p k) p
private def isZ3 : P3 → Bool := isZeroL isZ2
private def ev3 (x y z : Int) : P3 → Int := evalL (ev2 x y) z
private def c3 (k : Int) : P3 := [[[k]]]
private def x3 : P3 := [[[0, 1]]]
private def y3 : P3 := [[[], [1]]]
private def z3 : P3 := [[], [[1]]]

private theorem ev3_add (x y z : Int) (p q : P3) : ev3 x y z (add3 p q) = ev3 x y z p + ev3 x y z q :=
  evalL_addL add2 (ev2 x y) z (ev2_add x y) p q
private theorem ev3_neg (x y z : Int) (p : P3) : ev3 x y z (neg3 p) = -ev3 x y z p :=
  evalL_negL neg2 (ev2 x y) z (ev2_neg x y) p
private theorem ev3_sub (x y z : Int) (p q : P3) : ev3 x y z (sub3 p q) = ev3 x y z p - ev3 x y z q := by
  simp only [sub3, ev3_add, ev3_neg]; omega
private theorem ev3_mul (x y z : Int) (p q : P3) : ev3 x y z (mul3 p q) = ev3 x y z p * ev3 x y z q :=
  evalL_mulL [] add2 mul2 (ev2 x y) z rfl (ev2_add x y) (ev2_mul x y) p q
private theorem ev3_pow (x y z : Int) (p : P3) (k : Nat) : ev3 x y z (pow3 p k) = (ev3 x y z p) ^ k := by
  induction k with
  | zero => simp only [pow3, ev3, evalL, ev2, ev1, id, Int.mul_zero, Int.add_zero, Int.pow_zero]
  | succ k ih => simp only [pow3, ev3_mul, ih, Int.pow_succ]
private theorem ev3_c (x y z k : Int) : ev3 x y z (c3 k) = k := by
  simp only [c3, ev3, evalL, ev2, ev1, id, Int.mul_zero, Int.add_zero]
private theorem ev3_x (x y z : Int) : ev3 x y z x3 = x := by
  simp only [x3, ev3, evalL, ev2, ev1, id, Int.mul_zero, Int.add_zero, Int.mul_one, Int.zero_add]
private theorem ev3_y (x y z : Int) : ev3 x y z y3 = y := by
  simp only [y3, ev3, evalL, ev2, ev1, id, Int.mul_zero, Int.add_zero, Int.mul_one, Int.zero_add]
private theorem ev3_z (x y z : Int) : ev3 x y z z3 = z := by
  simp only [z3, ev3, evalL, ev2, ev1, id, Int.mul_zero, Int.add_zero, Int.mul_one, Int.zero_add]
private theorem ev3_eq (x y z : Int) (p q : P3) (h : isZ3 (sub3 p q) = true) :
    ev3 x y z p = ev3 x y z q := by
  have h0 : ev3 x y z (sub3 p q) = 0 :=
    evalL_of_isZeroL isZ2 (ev2 x y) z
      (fun a ha => evalL_of_isZeroL isZ1 (ev1 x) y
        (fun b hb => evalL_of_isZeroL isZeroInt id x eq_zero_of_isZeroInt b hb) a ha) _ h
  rw [ev3_sub] at h0; omega

/-! ### Part 1: Theorem 1 (Fisk Question 101, Sharp q-Newton Inequality) -/

/-- Exact factorization for quadratic q-separation:
    q (r1 + r2)^2 - (q + 1)^2 r1 r2 = (r2 - q r1)(q r2 - r1). -/
theorem quadratic_q_sep_identity (r1 r2 q : Int) :
    q * (r1 + r2) ^ 2 - (q + 1) ^ 2 * (r1 * r2) = (r2 - q * r1) * (q * r2 - r1) := by
  let lhs : P3 := sub3 (mul3 z3 (pow3 (add3 x3 y3) 2)) (mul3 (pow3 (add3 z3 (c3 1)) 2) (mul3 x3 y3))
  let rhs : P3 := mul3 (sub3 y3 (mul3 z3 x3)) (sub3 (mul3 z3 y3) x3)
  have h := ev3_eq r1 r2 q lhs rhs (by decide)
  simpa only [lhs, rhs, ev3_add, ev3_sub, ev3_mul, ev3_pow, ev3_c, ev3_x, ev3_y, ev3_z] using h

/-- Sharp quadratic q-separation inequality: if r1 > 0, q >= 1, and r2 >= q * r1,
    then q * (r1 + r2)^2 >= (q + 1)^2 * r1 * r2. -/
theorem quadratic_q_sep_ineq (r1 r2 q : Int)
    (hr1 : 0 < r1) (hq : 1 ≤ q) (hsep : q * r1 ≤ r2) :
    (q + 1) ^ 2 * (r1 * r2) ≤ q * (r1 + r2) ^ 2 := by
  have hid := quadratic_q_sep_identity r1 r2 q
  have hA : 0 ≤ r2 - q * r1 := by omega
  have hqr2 : r1 ≤ q * r2 := by
    have h1 : r1 ≤ r2 := by
      have : 1 * r1 ≤ q * r1 := Int.mul_le_mul_of_nonneg_right hq (by omega)
      omega
    have h2 : 1 * r2 ≤ q * r2 := Int.mul_le_mul_of_nonneg_right hq (by omega)
    omega
  have hB : 0 ≤ q * r2 - r1 := by omega
  have hprod : 0 ≤ (r2 - q * r1) * (q * r2 - r1) := Int.mul_nonneg hA hB
  omega

/-- Exact equality in FQ101 for the degree-3 geometric polynomial
    f_3(x) = (x - 1)(x - q)(x - q^2) = x^3 - (1+q+q^2)x^2 + q(1+q+q^2)x - q^3. -/
theorem fq101_cubic_geometric_equality (q : Int) :
    let a0 := -q ^ 3
    let a1 := q * (1 + q + q ^ 2)
    let a2 := -(1 + q + q ^ 2)
    let a3 := (1 : Int)
    q * a1 ^ 2 = (1 + q + q ^ 2) * (a0 * a2) ∧
    q * a2 ^ 2 = (1 + q + q ^ 2) * (a1 * a3) := by
  let q3p : P1 := add1 (add1 (c1 1) x1) (pow1 x1 2)
  let a0p : P1 := neg1 (pow1 x1 3)
  let a1p : P1 := mul1 x1 q3p
  let a2p : P1 := neg1 q3p
  let a3p : P1 := c1 1
  constructor
  · have h := ev1_eq q (mul1 x1 (pow1 a1p 2)) (mul1 q3p (mul1 a0p a2p)) (by decide)
    simpa only [q3p, a0p, a1p, a2p, ev1_add, ev1_mul, ev1_neg, ev1_pow, ev1_c, ev1_x] using h
  · have h := ev1_eq q (mul1 x1 (pow1 a2p 2)) (mul1 q3p (mul1 a1p a3p)) (by decide)
    simpa only [q3p, a1p, a2p, a3p, ev1_add, ev1_mul, ev1_neg, ev1_pow, ev1_c, ev1_x] using h

/-! ### Part 2: Theorem 2 (Fisk Question 102, Symmetric q-Derivative Dichotomy) -/

/-- Exact rational refutations of Fisk's Question 102:
    (a) q = 3/2, n = 3: (7/6)^2 = 49/36 < 3/2 = 54/36.
    (b) q = 2,   n = 5: (11/8)^2 = 121/64 < 2 = 128/64.
    (c) q = 2,   n = 6: (65/48)^2 = 4225/2304 < 2 = 4608/2304. -/
theorem fq102_concrete_refutations :
    (7 : Int) ^ 2 * 2 < 3 * (6 : Int) ^ 2 ∧
    (11 : Int) ^ 2 < 2 * (8 : Int) ^ 2 ∧
    (65 : Int) ^ 2 < 2 * (48 : Int) ^ 2 := by
  decide

/-- Exact supergolden factorization over Z:
    P(psi^2) = (psi^2)^3 - (psi^2)^2 - 2 psi^2 - 1 = (psi^3 - psi^2 - 1)(psi^3 + psi^2 + 1). -/
theorem fq102_supergolden_factorization (psi : Int) :
    let q := psi ^ 2
    q ^ 3 - q ^ 2 - 2 * q - 1 = (psi ^ 3 - psi ^ 2 - 1) * (psi ^ 3 + psi ^ 2 + 1) := by
  let qp : P1 := pow1 x1 2
  let lhs : P1 := sub1 (sub1 (sub1 (pow1 qp 3) (pow1 qp 2)) (mul1 (c1 2) qp)) (c1 1)
  let rhs : P1 := mul1 (sub1 (sub1 (pow1 x1 3) (pow1 x1 2)) (c1 1))
                       (add1 (add1 (pow1 x1 3) (pow1 x1 2)) (c1 1))
  have h := ev1_eq psi lhs rhs (by decide)
  simpa only [lhs, rhs, qp, ev1_add, ev1_sub, ev1_mul, ev1_pow, ev1_c, ev1_x] using h

/-- Exact cleared-denominator bracketing of the golden ratio phi (root of x^2 - x - 1 = 0)
    and the supergolden square q_* = psi^2 (root of x^3 - x^2 - 2x - 1 = 0) to 10 decimal digits. -/
theorem fq102_golden_and_supergolden_brackets :
    let D : Int := 10000000000
    let phiLo : Int := 16180339887
    let phiHi : Int := 16180339888
    let qLo : Int := 21478990357
    let qHi : Int := 21478990358
    phiLo ^ 2 - phiLo * D - D ^ 2 < 0 ∧
    0 < phiHi ^ 2 - phiHi * D - D ^ 2 ∧
    qLo ^ 3 - qLo ^ 2 * D - 2 * qLo * D ^ 2 - D ^ 3 < 0 ∧
    0 < qHi ^ 3 - qHi ^ 2 * D - 2 * qHi * D ^ 2 - D ^ 3 := by
  decide

/-- Exact cleared-denominator double-root numerator and denominator identities for t_*(N, q) - 1:
      numT - denT = -q * (N - q) * (N * q^2 - 1) * (N * (q + 1 - q^2) - 1)
      denT        = -q^2 * N * (N * q - 1) * (q - N * (q + 1 - q^2)). -/
theorem fq102_tstar_minus_one_identity (N q : Int) :
    let numT := q * ((N - q) * (N - 1) - q ^ 2 * N ^ 2 * (q ^ 2 - 1) * (q - 1))
    let denT := N * (q ^ 2 * (N - q) * (N - 1) - q ^ 2 * N ^ 2 * (q ^ 2 - 1) * (q - 1))
    numT - denT = -q * (N - q) * (N * q ^ 2 - 1) * (N * (q + 1 - q ^ 2) - 1) ∧
    denT = -q ^ 2 * N * (N * q - 1) * (q - N * (q + 1 - q ^ 2)) := by
  let q2p : P2 := pow2 y2 2
  let N2p : P2 := pow2 x2 2
  let tail : P2 := mul2 (mul2 (mul2 q2p N2p) (sub2 q2p (c2 1))) (sub2 y2 (c2 1))
  let prodN : P2 := mul2 (sub2 x2 y2) (sub2 x2 (c2 1))
  let numP : P2 := mul2 y2 (sub2 prodN tail)
  let denP : P2 := mul2 x2 (sub2 (mul2 (mul2 q2p (sub2 x2 y2)) (sub2 x2 (c2 1))) tail)
  let golden : P2 := sub2 (add2 y2 (c2 1)) q2p
  let rhs1 : P2 := mul2 (mul2 (mul2 (neg2 y2) (sub2 x2 y2)) (sub2 (mul2 x2 q2p) (c2 1)))
                        (sub2 (mul2 x2 golden) (c2 1))
  let rhs2 : P2 := mul2 (mul2 (mul2 (neg2 q2p) x2) (sub2 (mul2 x2 y2) (c2 1)))
                        (sub2 y2 (mul2 x2 golden))
  constructor
  · have h := ev2_eq N q (sub2 numP denP) rhs1 (by decide)
    simpa only [numP, denP, rhs1, tail, prodN, golden, q2p, N2p,
                ev2_add, ev2_sub, ev2_mul, ev2_neg, ev2_pow, ev2_c, ev2_x, ev2_y] using h
  · have h := ev2_eq N q denP rhs2 (by decide)
    simpa only [denP, rhs2, tail, prodN, golden, q2p, N2p,
                ev2_add, ev2_sub, ev2_mul, ev2_neg, ev2_pow, ev2_c, ev2_x, ev2_y] using h

/-- Exact double-root certificate at q = 5/4, n0 = 4, t_* = 8404/7625 > 1:
    P(x) = (x - 1)(4x - 5)(16x - 25)(976x - 2101)
         = 62464 x^4 - 372608 x^3 + 810324 x^2 - 762805 x + 262625.
    Verifies P(x) agrees with the product at 5 points and D_{5/4}^sym P(5/4) = (D_{5/4}^sym P)'(5/4) = 0. -/
theorem fq102_double_root_q54_n4 :
    let a0 : Int := 262625
    let a1 : Int := -762805
    let a2 : Int := 810324
    let a3 : Int := -372608
    let a4 : Int := 62464
    let evalP (x : Int) : Int := a0 + x * (a1 + x * (a2 + x * (a3 + x * a4)))
    let prodP (x : Int) : Int := (x - 1) * (4 * x - 5) * (16 * x - 25) * (976 * x - 2101)
    let b0 : Int := a1 * (5 ^ 2 - 4 ^ 2) * 20 ^ 3
    let b1 : Int := a2 * (5 ^ 4 - 4 ^ 4) * 20 ^ 2
    let b2 : Int := a3 * (5 ^ 6 - 4 ^ 6) * 20 ^ 1
    let b3 : Int := a4 * (5 ^ 8 - 4 ^ 8) * 20 ^ 0
    (evalP 0 = prodP 0 ∧ evalP 1 = prodP 1 ∧ evalP 2 = prodP 2 ∧
     evalP (-1) = prodP (-1) ∧ evalP 3 = prodP 3) ∧
    (4 ^ 3 * b0 + 4 ^ 2 * 5 * b1 + 4 * 5 ^ 2 * b2 + 5 ^ 3 * b3 = 0) ∧
    (4 ^ 2 * b1 + 2 * 4 * 5 * b2 + 3 * 5 ^ 2 * b3 = 0) ∧
    (8404 : Int) > 7625 := by
  decide

/-! ### Part 3: Theorem 3 (Fisk Question 103, Complex Perturbation Interlacing) -/

/-- Exact n = 2 Gaussian-integer identity for f(z) + i f(z + 1) with f(z) = z^2 - d^2:
    Setting z = (x + i y) / 2, proves both real and imaginary parts of
      4 * ((z^2 - d^2) + i ((z+1)^2 - d^2)) = (1+i) * ((2z + 1 + i)^2 - 4 d^2 + 2). -/
theorem fq103_n2_gaussian_identity (x y d : Int) :
    let u := x + 1
    let v := y + 1
    (x ^ 2 - y ^ 2 - 4 * d ^ 2) - 2 * (x + 2) * y
      = (u ^ 2 - v ^ 2 - 4 * d ^ 2 + 2) - 2 * u * v ∧
    2 * x * y + ((x + 2) ^ 2 - y ^ 2 - 4 * d ^ 2)
      = (u ^ 2 - v ^ 2 - 4 * d ^ 2 + 2) + 2 * u * v := by
  let up : P3 := add3 x3 (c3 1)
  let vp : P3 := add3 y3 (c3 1)
  let baseR : P3 := add3 (sub3 (sub3 (pow3 up 2) (pow3 vp 2)) (mul3 (c3 4) (pow3 z3 2))) (c3 2)
  let crossR : P3 := mul3 (mul3 (c3 2) up) vp
  let l1 : P3 := sub3 (sub3 (sub3 (pow3 x3 2) (pow3 y3 2)) (mul3 (c3 4) (pow3 z3 2)))
                      (mul3 (mul3 (c3 2) (add3 x3 (c3 2))) y3)
  let l2 : P3 := add3 (mul3 (mul3 (c3 2) x3) y3)
                      (sub3 (sub3 (pow3 (add3 x3 (c3 2)) 2) (pow3 y3 2)) (mul3 (c3 4) (pow3 z3 2)))
  constructor
  · have h := ev3_eq x y d l1 (sub3 baseR crossR) (by decide)
    simpa only [l1, baseR, crossR, up, vp, ev3_add, ev3_sub, ev3_mul, ev3_pow, ev3_c, ev3_x, ev3_y, ev3_z] using h
  · have h := ev3_eq x y d l2 (add3 baseR crossR) (by decide)
    simpa only [l2, baseR, crossR, up, vp, ev3_add, ev3_sub, ev3_mul, ev3_pow, ev3_c, ev3_x, ev3_y, ev3_z] using h

/-- Exact sharpness failure of FQ103 when f >= alpha f holds (2d > 1) but f >= alpha^2 f fails (2d < 2):
    At d = 7/10: d^2 - 1/2 = -1/100 < 0 and -1/2 < d - 1 = -3/10.
    At d = 18/25: d^2 - 1/2 = 23/1250 > 0, yet 23/1250 < (11/50)^2 = 121/2500. -/
theorem fq103_sharpness_counterexamples :
    (7 : Int) ^ 2 * 2 < 10 ^ 2 ∧
    (-1 : Int) * 10 < (7 - 10) * 2 ∧
    (18 : Int) ^ 2 * 2 - 25 ^ 2 > 0 ∧
    ((18 : Int) ^ 2 * 2 - 25 ^ 2) * 2 < (18 * 2 - 25) ^ 2 := by
  decide

/-- Telescoping integer sum underlying the subtended-angle bound in Theorem 3 (FQ103). -/
def telescopeSum (g : Nat → Int) : Nat → Int
  | 0 => 0
  | m + 1 => telescopeSum g m + (g m - g (m + 1))

theorem telescopeSum_eq (g : Nat → Int) (M : Nat) :
    telescopeSum g M = g 0 - g M := by
  induction M with
  | zero =>
    simp [telescopeSum]
  | succ m ih =>
    simp [telescopeSum, ih]
    omega

/-! ### Part 4: Theorem 4 (Fisk Question 104, q-Charlier Polynomials) -/

/-- Exact n = 2 base-case discriminant identity for shifted q-Charlier H_2(u; a(q-1)):
    u1 + u2 = a(q^2 - 1) + (q + 1),  u1 * u2 = a^2 q (q - 1)^2 + a(q^2 - 1) + q.
    Proves q (u1 + u2)^2 - (q + 1)^2 u1 u2 = a (q^2 - 1)^2 universally over Z. -/
theorem fq104_n2_affine_discriminant (a q : Int) :
    let s := a * (q ^ 2 - 1) + (q + 1)
    let p := a ^ 2 * q * (q - 1) ^ 2 + a * (q ^ 2 - 1) + q
    q * s ^ 2 - (q + 1) ^ 2 * p = a * (q ^ 2 - 1) ^ 2 := by
  let q2m1 : P2 := sub2 (pow2 y2 2) (c2 1)
  let sp : P2 := add2 (mul2 x2 q2m1) (add2 y2 (c2 1))
  let pp : P2 := add2 (add2 (mul2 (mul2 (pow2 x2 2) y2) (pow2 (sub2 y2 (c2 1)) 2)) (mul2 x2 q2m1)) y2
  let lhs : P2 := sub2 (mul2 y2 (pow2 sp 2)) (mul2 (pow2 (add2 y2 (c2 1)) 2) pp)
  let rhs : P2 := mul2 x2 (pow2 q2m1 2)
  have h := ev2_eq a q lhs rhs (by decide)
  simpa only [lhs, rhs, sp, pp, q2m1, ev2_add, ev2_sub, ev2_mul, ev2_pow, ev2_c, ev2_x, ev2_y] using h

/-- Shifted q-Charlier polynomials H_0, H_1, H_2, H_3 in u, b, q (exact integer polynomials). -/
def H0 (_u _b _q : Int) : Int := 1

def H1 (u b _q : Int) : Int := (u - 1) - b

def H2 (u b q : Int) : Int :=
  (u - 1) * (u - q) - (q + 1) * b * (u - 1) + q * b ^ 2

def H3 (u b q : Int) : Int :=
  (u - 1) * (u - q) * (u - q ^ 2)
  - (1 + q + q ^ 2) * b * (u - 1) * (u - q)
  + (1 + q + q ^ 2) * q * b ^ 2 * (u - 1)
  - q ^ 3 * b ^ 3

private def H1p (u b _q : P3) : P3 := sub3 (sub3 u (c3 1)) b
private def H2p (u b q : P3) : P3 :=
  add3 (sub3 (mul3 (sub3 u (c3 1)) (sub3 u q))
             (mul3 (mul3 (add3 q (c3 1)) b) (sub3 u (c3 1))))
       (mul3 q (pow3 b 2))
private def H3p (u b q : P3) : P3 :=
  let q123 := add3 (add3 (c3 1) q) (pow3 q 2)
  let um1 := sub3 u (c3 1)
  let umq := sub3 u q
  let umq2 := sub3 u (pow3 q 2)
  sub3 (add3 (sub3 (mul3 (mul3 um1 umq) umq2)
                   (mul3 (mul3 (mul3 q123 b) um1) umq))
             (mul3 (mul3 (mul3 q123 q) (pow3 b 2)) um1))
       (mul3 (pow3 q 3) (pow3 b 3))

/-- Universal verification of the four shift identities (id1, id2, IdA, IdB)
    for n = 2 (cleared denominators for u/q and b/q via u := q*u0, b := q*b0). -/
theorem fq104_shift_identities_n2 (u0 b0 q : Int) :
    let u := q * u0
    let b := q * b0
    H2 u b q = q * (u - 1) * H1 u0 b q - b * H1 u (q * b) q ∧
    H2 u b q = q * (u - 1) * H1 u0 b0 q - b * q * H1 u b q ∧
    H2 u (q * b) q - H2 u b q = -b * (q ^ 2 - 1) * H1 u (q * b) q ∧
    H2 (q * u) (q * b) q - q ^ 2 * H2 u b q = q * (q ^ 2 - 1) * H1 u b q := by
  let up : P3 := mul3 z3 x3
  let bp : P3 := mul3 z3 y3
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := ev3_eq u0 b0 q (H2p up bp z3)
        (sub3 (mul3 (mul3 z3 (sub3 up (c3 1))) (H1p x3 bp z3))
              (mul3 bp (H1p up (mul3 z3 bp) z3))) (by decide)
    simpa only [H1, H2, H1p, H2p, up, bp, ev3_add, ev3_sub, ev3_mul, ev3_pow, ev3_c, ev3_x, ev3_y, ev3_z] using h
  · have h := ev3_eq u0 b0 q (H2p up bp z3)
        (sub3 (mul3 (mul3 z3 (sub3 up (c3 1))) (H1p x3 y3 z3))
              (mul3 (mul3 bp z3) (H1p up bp z3))) (by decide)
    simpa only [H1, H2, H1p, H2p, up, bp, ev3_add, ev3_sub, ev3_mul, ev3_pow, ev3_c, ev3_x, ev3_y, ev3_z] using h
  · have h := ev3_eq u0 b0 q (sub3 (H2p up (mul3 z3 bp) z3) (H2p up bp z3))
        (mul3 (mul3 (neg3 bp) (sub3 (pow3 z3 2) (c3 1))) (H1p up (mul3 z3 bp) z3)) (by decide)
    simpa only [H1, H2, H1p, H2p, up, bp, ev3_add, ev3_sub, ev3_mul, ev3_neg, ev3_pow, ev3_c, ev3_x, ev3_y, ev3_z] using h
  · have h := ev3_eq u0 b0 q (sub3 (H2p (mul3 z3 up) (mul3 z3 bp) z3) (mul3 (pow3 z3 2) (H2p up bp z3)))
        (mul3 (mul3 z3 (sub3 (pow3 z3 2) (c3 1))) (H1p up bp z3)) (by decide)
    simpa only [H1, H2, H1p, H2p, up, bp, ev3_add, ev3_sub, ev3_mul, ev3_pow, ev3_c, ev3_x, ev3_y, ev3_z] using h

/-- Universal verification of the four shift identities (id1, id2, IdA, IdB)
    for n = 3 (cleared denominators for u/q and b/q via u := q*u0, b := q*b0). -/
theorem fq104_shift_identities_n3 (u0 b0 q : Int) :
    let u := q * u0
    let b := q * b0
    H3 u b q = q ^ 2 * (u - 1) * H2 u0 b q - b * H2 u (q * b) q ∧
    H3 u b q = q ^ 2 * (u - 1) * H2 u0 b0 q - b * q ^ 2 * H2 u b q ∧
    H3 u (q * b) q - H3 u b q = -b * (q ^ 3 - 1) * H2 u (q * b) q ∧
    H3 (q * u) (q * b) q - q ^ 3 * H3 u b q = q ^ 2 * (q ^ 3 - 1) * H2 u b q := by
  let up : P3 := mul3 z3 x3
  let bp : P3 := mul3 z3 y3
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := ev3_eq u0 b0 q (H3p up bp z3)
        (sub3 (mul3 (mul3 (pow3 z3 2) (sub3 up (c3 1))) (H2p x3 bp z3))
              (mul3 bp (H2p up (mul3 z3 bp) z3))) (by decide)
    simpa only [H2, H3, H2p, H3p, up, bp, ev3_add, ev3_sub, ev3_mul, ev3_pow, ev3_c, ev3_x, ev3_y, ev3_z] using h
  · have h := ev3_eq u0 b0 q (H3p up bp z3)
        (sub3 (mul3 (mul3 (pow3 z3 2) (sub3 up (c3 1))) (H2p x3 y3 z3))
              (mul3 (mul3 bp (pow3 z3 2)) (H2p up bp z3))) (by decide)
    simpa only [H2, H3, H2p, H3p, up, bp, ev3_add, ev3_sub, ev3_mul, ev3_pow, ev3_c, ev3_x, ev3_y, ev3_z] using h
  · have h := ev3_eq u0 b0 q (sub3 (H3p up (mul3 z3 bp) z3) (H3p up bp z3))
        (mul3 (mul3 (neg3 bp) (sub3 (pow3 z3 3) (c3 1))) (H2p up (mul3 z3 bp) z3)) (by decide)
    simpa only [H2, H3, H2p, H3p, up, bp, ev3_add, ev3_sub, ev3_mul, ev3_neg, ev3_pow, ev3_c, ev3_x, ev3_y, ev3_z] using h
  · have h := ev3_eq u0 b0 q (sub3 (H3p (mul3 z3 up) (mul3 z3 bp) z3) (mul3 (pow3 z3 3) (H3p up bp z3)))
        (mul3 (mul3 (pow3 z3 2) (sub3 (pow3 z3 3) (c3 1))) (H2p up bp z3)) (by decide)
    simpa only [H2, H3, H2p, H3p, up, bp, ev3_add, ev3_sub, ev3_mul, ev3_pow, ev3_c, ev3_x, ev3_y, ev3_z] using h

end FiskQInterlacing
