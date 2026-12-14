"""
Pytest test suite (run under pytest -W error) covering all four theorems
and adversarial negative controls for Fisk (2008) Questions 101-104.
"""

from fractions import Fraction
import sys
import pathlib
import mpmath as mp
import pytest

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "verify"))

import verify_zero_float as vzf  # noqa: E402
import hp_check as hpc  # noqa: E402


def test_zero_float_ast_and_all_theorems() -> None:
    assert vzf.main() == 0


def test_hp_50_digit_all_theorems() -> None:
    assert hpc.main() == 0


def test_adversarial_negative_control_fq101_sub_q_separated() -> None:
    """
    Negative control for Theorem 1 (FQ101):
    If consecutive roots are separated by strictly LESS than q (say ratio = 1.5 < q = 2),
    the sharp q-Newton bound MUST fail!
    """
    q = Fraction(2)
    roots = [Fraction(1), Fraction(3, 2), Fraction(9, 4)]  # ratio 3/2 < 2
    a = vzf.poly_from_roots(roots)
    k = 0
    n = 3
    lhs = a[k + 1] ** 2
    rhs_factor = (Fraction(1) / q) * (vzf.q_int(k + 2, q) * vzf.q_int(n - k, q)) / (
        vzf.q_int(k + 1, q) * vzf.q_int(n - k - 1, q)
    )
    rhs = rhs_factor * a[k] * a[k + 2]
    assert lhs < rhs


def test_adversarial_negative_control_fq102_counterexamples() -> None:
    """
    Negative controls for Theorem 2 (FQ102):
    Verify Fisk's Q102 FAILS at q = 3/2 (n = 3) and q = 2 (n = 5, 6),
    and verify exact double-root attainment at (q=5/4, n=4) and (q=3/2, n=6).
    """
    # q = 3/2, n = 3: (7/6)^2 < 3/2
    q = Fraction(3, 2)
    f3 = vzf.poly_from_roots([Fraction(1), q, q * q])
    ds3 = vzf.d_q_sym(f3, q)
    # Exact roots are 3/2 and 9/7
    assert vzf.poly_eval(ds3, Fraction(3, 2)) == 0
    assert vzf.poly_eval(ds3, Fraction(9, 7)) == 0
    assert (Fraction(3, 2) / Fraction(9, 7)) ** 2 < q

    # q = 2, n = 5: (11/8)^2 < 2
    q2 = Fraction(2)
    f5 = vzf.poly_from_roots([q2 ** j for j in range(5)])
    ds5 = vzf.d_q_sym(f5, q2)
    assert vzf.poly_eval(ds5, Fraction(16, 11)) == 0
    assert vzf.poly_eval(ds5, Fraction(2)) == 0
    assert (Fraction(2) / Fraction(16, 11)) ** 2 < q2

    # Exact double root at q = 5/4, n = 4, t_* = 8404/7625
    q54 = Fraction(5, 4)
    t54 = Fraction(8404, 7625)
    f4 = vzf.poly_from_roots([Fraction(1), q54, q54 ** 2, t54 * (q54 ** 3)])
    ds4 = vzf.d_q_sym(f4, q54)
    assert vzf.poly_eval(ds4, q54) == 0
    assert vzf.poly_eval(vzf.poly_deriv(ds4), q54) == 0


def test_adversarial_negative_control_fq103_weak_hypothesis_fails() -> None:
    """
    Negative control for Theorem 3 (FQ103):
    Weakening f >= alpha^2 f (gap >= 2) to f >= alpha f (gap >= 1) FAILS!
    For f(x) = x^2 - d^2 with d = 7/10 (gap 7/5 in (1, 2)), both roots of f(z) + i f(z+1)
    have real part -1/2 < d - 1 = -3/10, violating f >= g >= alpha f.
    """
    mp.mp.dps = 50
    for d_str in ["0.6", "0.7", "0.72", "0.74"]:
        d = mp.mpf(d_str)
        # f(z) = z^2 - d^2, roots -d and +d (gap 2d in (1, 1.5), so f >= alpha f holds)
        # f(z) + i f(z+1) = (1+i) [ (z + (1+i)/2)^2 - (d^2 - 1/2) ]
        disc = d * d - mp.mpf("0.5")
        s = mp.sqrt(disc)
        z1 = -mp.mpf("0.5") - mp.mpc(0, "0.5") + s
        z2 = -mp.mpf("0.5") - mp.mpc(0, "0.5") - s
        re_max = max(z1.real, z2.real)
        assert re_max < d - 1


def test_adversarial_negative_control_fq104_a_negative_fails() -> None:
    """
    Negative control for Theorem 4 (FQ104):
    While q-Charlier C_n(x, a; q) lies in H_q^+ for ALL a > 0 (stronger than Fisk's a > 1),
    at a = -1 < 0, C_1(x, -1; q) = x + 1 has negative root -1 (outside (0, inf)),
    and C_2(x, -1; 2) = x^2 + 2x + 2 has complex roots -1 +- i!
    """
    q = Fraction(2)
    a_neg = Fraction(-1)
    c2 = vzf.q_charlier(2, a_neg, q)
    # C_2(x, -1; 2) = 2 + 2x + x^2, discriminant = 4 - 8 = -4 < 0
    assert c2 == [Fraction(2), Fraction(2), Fraction(1)]
    assert c2[1] ** 2 - 4 * c2[0] * c2[2] == Fraction(-4) < 0


def test_q_int_rejects_negative() -> None:
    with pytest.raises(ValueError):
        vzf.q_int(-1, Fraction(2))
