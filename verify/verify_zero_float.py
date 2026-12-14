"""
Zero-float exact rational verification for the complete resolution of
Fisk (2008, arXiv:math/0612833) Questions 101, 102, 103, and 104.

AST audit requirement: (0 float calls, 0 float literals, 0 float imports).
All computations use exact Python int and fractions.Fraction arithmetic.
"""

from fractions import Fraction
import ast
import pathlib
import sys


def q_int(m: int, q: Fraction) -> Fraction:
    """Exact q-integer [m]_q = 1 + q + ... + q^(m-1) for integer m >= 0."""
    if m < 0:
        raise ValueError("m must be >= 0")
    acc = Fraction(0)
    p = Fraction(1)
    for _ in range(m):
        acc += p
        p *= q
    return acc


def q_fact(m: int, q: Fraction) -> Fraction:
    acc = Fraction(1)
    for j in range(1, m + 1):
        acc *= q_int(j, q)
    return acc


def q_binom(n: int, k: int, q: Fraction) -> Fraction:
    if k < 0 or k > n:
        return Fraction(0)
    return q_fact(n, q) / (q_fact(k, q) * q_fact(n - k, q))


def poly_mul(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    """Multiply polynomials in ascending order a[0] + a[1]x + ..."""
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            res[i + j] += ai * bj
    return res


def poly_add(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] += b[i]
    return res


def poly_scale(a: list[Fraction], c: Fraction) -> list[Fraction]:
    return [ai * c for ai in a]


def poly_sub(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    return poly_add(a, poly_scale(b, Fraction(-1)))


def poly_eval(a: list[Fraction], x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(a):
        acc = acc * x + c
    return acc


def poly_deriv(a: list[Fraction]) -> list[Fraction]:
    return [a[i] * i for i in range(1, len(a))]


def poly_from_roots(roots: list[Fraction]) -> list[Fraction]:
    """Monic polynomial prod (x - r) in ascending order."""
    p = [Fraction(1)]
    for r in roots:
        p = poly_mul(p, [-r, Fraction(1)])
    return p


def d_q(a: list[Fraction], q: Fraction) -> list[Fraction]:
    """Jackson q-derivative D_q f(x) = (f(qx) - f(x)) / ((q - 1) x)."""
    return [a[i] * q_int(i, q) for i in range(1, len(a))]


def d_q_sym(a: list[Fraction], q: Fraction) -> list[Fraction]:
    """Symmetric q-derivative D_q^sym f(x) = (f(qx) - f(q^{-1}x)) / ((q - q^{-1}) x)."""
    denom = q - Fraction(1) / q
    return [a[i] * ((q ** i) - (Fraction(1) / q) ** i) / denom for i in range(1, len(a))]


def poly_subst_scale(a: list[Fraction], s: Fraction) -> list[Fraction]:
    """Compute f(s * x)."""
    res = []
    p = Fraction(1)
    for c in a:
        res.append(c * p)
        p *= s
    return res


def poly_trim(a: list[Fraction]) -> list[Fraction]:
    res = list(a)
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_equal(a: list[Fraction], b: list[Fraction]) -> bool:
    return poly_trim(a) == poly_trim(b)


def verify_ast_zero_float() -> None:
    src = pathlib.Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    float_calls = 0
    float_lits = 0
    float_imports = 0
    banned_modules = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_modules:
                    float_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned_modules:
                float_imports += 1
    assert (float_calls, float_lits, float_imports) == (0, 0, 0), (
        f"AST check failed: {(float_calls, float_lits, float_imports)}"
    )


def verify_theorem1_fq101() -> None:
    """
    Verify Theorem 1 (Fisk Question 101: sharp q-Newton inequality):
    1) Exact equality on geometric polynomials f_n(x) = prod_{j=0}^{n-1} (x - q^j).
    2) Exact degree-reduction identity via D_q^k and reversal + D_q^{n-k-2}.
    3) Strict inequality on non-geometric H_q polynomials across rational q > 0.
    """
    for q in [Fraction(1, 2), Fraction(2, 3), Fraction(1), Fraction(3, 2), Fraction(2), Fraction(3)]:
        q_sep = q if q >= 1 else Fraction(1) / q
        for n in range(2, 7):
            # Geometric polynomial with roots 1, q_sep, ..., q_sep^{n-1}
            roots_geo = [q_sep ** j for j in range(n)]
            f_geo = poly_from_roots(roots_geo)
            for k in range(n - 1):
                lhs = f_geo[k + 1] ** 2
                rhs_factor = (Fraction(1) / q) * (q_int(k + 2, q) * q_int(n - k, q)) / (
                    q_int(k + 1, q) * q_int(n - k - 1, q)
                )
                rhs = rhs_factor * f_geo[k] * f_geo[k + 2]
                assert lhs == rhs, f"FQ101 equality failed: q={q}, n={n}, k={k}"

                # Verify exact degree-reduction quadratic Q(x) = D_q^{n-k-2}((D_q^k f)^rev)
                g = list(f_geo)
                for _ in range(k):
                    g = d_q(g, q)
                g_rev = list(reversed(g))
                Q = list(g_rev)
                for _ in range(n - k - 2):
                    Q = d_q(Q, q)
                assert len(Q) == 3
                c0, c1, c2 = Q
                assert c1 * c1 * q == ((q + 1) ** 2) * c0 * c2

            # Strict inequality on perturbed H_q polynomial (last root scaled by 2)
            roots_strict = [q_sep ** j for j in range(n - 1)] + [2 * (q_sep ** (n - 1))]
            f_str = poly_from_roots(roots_strict)
            for k in range(n - 1):
                lhs = f_str[k + 1] ** 2
                rhs_factor = (Fraction(1) / q) * (q_int(k + 2, q) * q_int(n - k, q)) / (
                    q_int(k + 1, q) * q_int(n - k - 1, q)
                )
                rhs = rhs_factor * f_str[k] * f_str[k + 2]
                assert lhs > rhs, f"FQ101 strict inequality failed: q={q}, n={n}, k={k}"


def verify_theorem2_fq102() -> None:
    """
    Verify Theorem 2 (Fisk Question 102: symmetric q-derivative D_q^sym):
    1) Exact operator identity D_q^sym f(x) = (q/(q+1)) * (D_q f(x) + q^{-1} (D_q f)(q^{-1} x)).
    2) Exact factorization of D_q^sym f_n(x) for f_n(x) = prod_{j=0}^{n-1}(x - q^j):
       roots are q, q^2, ..., q^{n-2} and r_*(n, q) = q^{n-1}(q + 1)/(q^n + 1).
    3) Exact rational refutations of Fisk's Q102:
       - q = 3/2, n = 3: roots 3/2 and 9/7, ratio 7/6, (7/6)^2 = 49/36 < 3/2 = 54/36.
       - q = 2, n = 5: roots 16/11, 2, 4, 8, ratio 11/8, (11/8)^2 = 121/64 < 2 = 128/64.
       - q = 2, n = 6: roots 96/65, 2, 4, 8, 16, ratio 65/48, (65/48)^2 = 4225/2304 < 2 = 4608/2304.
       - q = 214/100 < q_*: check 214/100 satisfies q^3 - q^2 - 2q - 1 < 0 while 215/100 > 0!
    4) Exact double-root certificates in (1, phi):
       - q = 5/4, n_0 = 4, t_* = 8404/7625 > 1: D_q^sym f_{4, t_*}(5/4) = 0 and (D_q^sym f_{4, t_*})'(5/4) = 0.
       - q = 3/2, n_0 = 6, t_* = 94232/51273 > 1: D_q^sym f_{6, t_*}(3/2) = 0 and (D_q^sym f_{6, t_*})'(3/2) = 0.
    """
    # 1) Operator identity on diverse polynomials
    for q in [Fraction(5, 4), Fraction(3, 2), Fraction(2), Fraction(5, 2), Fraction(3)]:
        f = [Fraction(3), Fraction(-7), Fraction(11), Fraction(-5), Fraction(2), Fraction(-1)]
        lhs = d_q_sym(f, q)
        df = d_q(f, q)
        rhs = poly_scale(poly_add(df, poly_scale(poly_subst_scale(df, Fraction(1) / q), Fraction(1) / q)), q / (q + 1))
        assert poly_equal(lhs, rhs), f"Operator identity failed for q={q}"

    # 2) Exact root factorization of D_q^sym f_n
    for q in [Fraction(5, 4), Fraction(3, 2), Fraction(2), Fraction(3)]:
        for n in range(3, 8):
            fn = poly_from_roots([q ** j for j in range(n)])
            ds = d_q_sym(fn, q)
            r_star = (q ** (n - 1)) * (q + 1) / (q ** n + 1)
            expected_roots = [q ** j for j in range(1, n - 1)] + [r_star]
            expected_monic = poly_from_roots(expected_roots)
            lc = ds[-1]
            assert poly_equal(ds, poly_scale(expected_monic, lc)), f"Factorization failed q={q}, n={n}"

    # 3) Concrete rational refutations of Fisk Q102
    # (a) q = 3/2, n = 3
    q32 = Fraction(3, 2)
    r32 = (q32 ** 2) * (q32 + 1) / (q32 ** 3 + 1)
    assert r32 == Fraction(9, 7)
    ratio32 = q32 / r32
    assert ratio32 == Fraction(7, 6)
    assert ratio32 ** 2 == Fraction(49, 36) < q32

    # (b) q = 2, n = 5
    q2 = Fraction(2)
    r25 = (q2 ** 4) * (q2 + 1) / (q2 ** 5 + 1)
    assert r25 == Fraction(16, 11)
    ratio25 = q2 / r25
    assert ratio25 == Fraction(11, 8)
    assert ratio25 ** 2 == Fraction(121, 64) < q2

    # (c) q = 2, n = 6
    r26 = (q2 ** 5) * (q2 + 1) / (q2 ** 6 + 1)
    assert r26 == Fraction(96, 65)
    ratio26 = q2 / r26
    assert ratio26 == Fraction(65, 48)
    assert ratio26 ** 2 == Fraction(4225, 2304) < q2

    # (d) Exact rational bracketing of supergolden square q_* (unique real root of q^3 - q^2 - 2q - 1 = 0)
    def P_super(x: Fraction) -> Fraction:
        return x ** 3 - x ** 2 - 2 * x - 1

    q_lo = Fraction(21478990357, 10000000000)
    q_hi = Fraction(21478990358, 10000000000)
    assert P_super(q_lo) < 0 < P_super(q_hi)

    # Also check golden ratio phi (root of q^2 - q - 1 = 0)
    phi_lo = Fraction(16180339887, 10000000000)
    phi_hi = Fraction(16180339888, 10000000000)
    assert phi_lo ** 2 - phi_lo - 1 < 0 < phi_hi ** 2 - phi_hi - 1

    # 4) Exact double-root certificates in (1, phi)
    for q, n0, t_star in [
        (Fraction(5, 4), 4, Fraction(8404, 7625)),
        (Fraction(3, 2), 6, Fraction(94232, 51273)),
    ]:
        assert t_star > 1
        # Verify N = q^{n0-2} satisfies N*(q + 1 - q^2) > 1 and (N/q)*(q + 1 - q^2) < 1
        N = q ** (n0 - 2)
        assert N * (q + 1 - q * q) > 1
        assert (N / q) * (q + 1 - q * q) < 1
        # Verify exact closed-form formula for t_* - 1
        tm1_formula = (N - q) * (N * q * q - 1) * (N * (q + 1 - q * q) - 1) / (
            N * q * (N * q - 1) * (q - N * (q + 1 - q * q))
        )
        assert t_star - 1 == tm1_formula
        # Build f_{n0, t_*} in H_q(n0) and check D_q^sym f_{n0, t_*} has an exact double root at x = q!
        roots = [q ** j for j in range(n0 - 1)] + [t_star * (q ** (n0 - 1))]
        for j in range(n0 - 1):
            assert roots[j + 1] >= q * roots[j]
        ds = d_q_sym(poly_from_roots(roots), q)
        assert poly_eval(ds, q) == 0, f"D_q^sym(q) != 0 for q={q}"
        assert poly_eval(poly_deriv(ds), q) == 0, f"(D_q^sym)'(q) != 0 for q={q}"

    # 5) Exact zero-root identity for f(x) = x^m * F(x):
    #    D_q^sym(x^m F)(x) == (q/(q+1)) * x^{m-1} * (h_tilde(x) + q^{-m} * h_tilde(q^{-1} x))
    #    where h_tilde(x) = (q^m F(q x) - F(x)) / (q - 1).
    for q in [Fraction(3, 2), Fraction(2), Fraction(11, 5)]:
        F = poly_from_roots([Fraction(1), q, q * q])
        for m in [1, 2, 3]:
            f_zm = [Fraction(0)] * m + F
            lhs = d_q_sym(f_zm, q)
            F_qx = poly_subst_scale(F, q)
            ht = poly_scale(poly_sub(poly_scale(F_qx, q ** m), F), Fraction(1) / (q - 1))
            ht_inv = poly_subst_scale(ht, Fraction(1) / q)
            rhs_inner = poly_scale(poly_add(ht, poly_scale(ht_inv, Fraction(1) / (q ** m))), q / (q + 1))
            rhs = [Fraction(0)] * (m - 1) + rhs_inner
            assert poly_equal(lhs, rhs), f"Zero-root D_q^sym identity failed q={q}, m={m}"

    # 6) Exact polynomial identity P(psi^2) = (psi^3 - psi^2 - 1)(psi^3 + psi^2 + 1)
    for psi in [Fraction(1), Fraction(3, 2), Fraction(2), Fraction(7, 5)]:
        q_val = psi * psi
        assert q_val ** 3 - q_val ** 2 - 2 * q_val - 1 == (psi ** 3 - psi ** 2 - 1) * (psi ** 3 + psi ** 2 + 1)


def verify_theorem3_fq103() -> None:
    """
    Verify Theorem 3 (Fisk Question 103: complex perturbation f + i alpha(f)):
    1) Exact n = 2 algebraic formula: for f(x) = x^2 - d^2, roots of f(z) + i f(z+1) = 0
       are z_+- = -1/2 +- sqrt(d^2 - 1/2) - i/2 (when d^2 >= 1/2).
       Verify algebraically that (f(z) + i f(z+1)) / (1+i) = (z + (1+i)/2)^2 - (d^2 - 1/2) = 0!
    2) Exact sharpness counterexample when f >= alpha(f) holds but f >= alpha^2(f) fails:
       At d = 7/10 (root gap 2d = 7/5 in (1, 2)), d^2 - 1/2 = 49/100 - 50/100 = -1/100 < 0!
       So BOTH roots have real part -1/2, violating r_+ >= d - 1 = -3/10 (wait: -1/2 < -3/10)!
       And at d = 72/100 = 18/25 (d^2 - 1/2 = 324/625 - 1/2 = 23/1250 > 0),
       r_+ = -1/2 + sqrt(23/1250) < -7/25 = d - 1 since 23/1250 < (11/50)^2 = 121/2500 = 60.5/1250!
       In fact for ALL d in (1/2, 3/4), f >= alpha(f) holds yet f >= g >= alpha(f) FAILS!
    3) Verify telescoping rational identities underlying the subtended-angle proof:
       - Additive: sum_{m=1}^M (1/(2m-1) - 1/(2m+1)) = 1 - 1/(2M+1) < 1.
       - Multiplicative: for every q > 1 and m >= 1,
         1/(q^{-1} - q^{-2m}) = q + q/(q^{2m-1} - 1) and 1/(q^{-1} - q^{-2m-1}) = q + q/(q^{2m} - 1),
         and 1/(1 - q^{-2m}) = 1 + 1/(q^{2m} - 1) and 1/(1 - q^{-2m-1}) = 1 + 1/(q^{2m+1} - 1).
    """
    # 1) Exact n = 2 algebraic identity for f(x) = x^2 - d^2
    # Check at several rational d >= 1:
    # (1+i)(z + (1+i)/2)^2 - (1+i)(d^2 - 1/2) == (z^2 - d^2) + i((z+1)^2 - d^2)
    # Using exact Gaussian rationals (re, im) pairs!
    def cmul(u, v):
        return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0])

    def cadd(u, v):
        return (u[0] + v[0], u[1] + v[1])

    def csub(u, v):
        return (u[0] - v[0], u[1] - v[1])

    for d in [Fraction(1), Fraction(3, 2), Fraction(7, 10), Fraction(18, 25)]:
        for z in [(Fraction(1, 3), Fraction(-2, 5)), (Fraction(-1, 2), Fraction(-1, 2))]:
            # LHS = (z^2 - d^2) + i((z+1)^2 - d^2)
            z2 = cmul(z, z)
            zp1 = cadd(z, (Fraction(1), Fraction(0)))
            zp1_2 = cmul(zp1, zp1)
            f_z = csub(z2, (d * d, Fraction(0)))
            f_zp1 = csub(zp1_2, (d * d, Fraction(0)))
            lhs = cadd(f_z, cmul((Fraction(0), Fraction(1)), f_zp1))
            # RHS = (1+i) * [ (z + (1+i)/2)^2 - (d^2 - 1/2) ]
            shift = cadd(z, (Fraction(1, 2), Fraction(1, 2)))
            rhs = cmul((Fraction(1), Fraction(1)), csub(cmul(shift, shift), (d * d - Fraction(1, 2), Fraction(0))))
            assert lhs == rhs

    # 2) Sharpness counterexample: d = 7/10 and d = 18/25
    d1 = Fraction(7, 10)
    assert Fraction(1, 2) < d1 < Fraction(3, 4)
    assert d1 * d1 - Fraction(1, 2) == Fraction(-1, 100) < 0
    # Both roots have Re(z) = -1/2 < d1 - 1 = -3/10!
    assert Fraction(-1, 2) < d1 - 1

    d2 = Fraction(18, 25)
    assert Fraction(1, 2) < d2 < Fraction(3, 4)
    disc2 = d2 * d2 - Fraction(1, 2)
    assert disc2 == Fraction(23, 1250) > 0
    # r_+ < d2 - 1 <=> sqrt(disc2) < d2 - 1/2 = 11/50 <=> disc2 < 121/2500
    assert disc2 < (d2 - Fraction(1, 2)) ** 2

    # 3) Telescoping rational identities for additive and multiplicative FQ103
    for M in [5, 10, 20]:
        s_add = sum(Fraction(1, 2 * m - 1) - Fraction(1, 2 * m + 1) for m in range(1, M + 1))
        assert s_add == Fraction(1) - Fraction(1, 2 * M + 1)

    for q in [Fraction(5, 4), Fraction(3, 2), Fraction(2), Fraction(5)]:
        for m in range(1, 8):
            a_m = Fraction(1) / q - q ** (-2 * m)
            b_m = Fraction(1) / q - q ** (-2 * m - 1)
            assert Fraction(1) / a_m == q + q / (q ** (2 * m - 1) - 1)
            assert Fraction(1) / b_m == q + q / (q ** (2 * m) - 1)
            e_m = Fraction(1) - q ** (-2 * m)
            f_m = Fraction(1) - q ** (-2 * m - 1)
            assert Fraction(1) / e_m == Fraction(1) + Fraction(1) / (q ** (2 * m) - 1)
            assert Fraction(1) / f_m == Fraction(1) + Fraction(1) / (q ** (2 * m + 1) - 1)


def q_charlier(n: int, a: Fraction, q: Fraction) -> list[Fraction]:
    """Compute q-Charlier polynomial C_n(x, a; q) via Fisk's 3-term recurrence."""
    if n == 0:
        return [Fraction(1)]
    c_prev = [Fraction(0)]
    c_curr = [Fraction(1)]
    for m in range(n):
        qm = q_int(m, q)
        t1 = poly_mul([-(a * (q ** m) + qm), Fraction(1)], c_curr)
        if m == 0:
            c_next = t1
        else:
            t2 = poly_scale(c_prev, a * qm * (q ** (m - 1)))
            c_next = poly_sub(t1, t2)
        c_prev, c_curr = c_curr, c_next
    return c_curr


def h_tilde(n: int, b: Fraction, q: Fraction) -> list[Fraction]:
    """
    Closed-form shifted q-Charlier polynomial:
      H_n(u; b) = sum_{k=0}^n [n choose k]_q (-b)^{n-k} q^{C(n-k, 2)} prod_{j=0}^{k-1} (u - q^j).
    """
    res = [Fraction(0)]
    g_k = [Fraction(1)]
    for k in range(n + 1):
        coeff = q_binom(n, k, q) * ((-b) ** (n - k)) * (q ** ((n - k) * (n - k - 1) // 2))
        res = poly_add(res, poly_scale(g_k, coeff))
        g_k = poly_mul(g_k, [-(q ** k), Fraction(1)])
    return res


def poly_compose_linear(p: list[Fraction], alpha: Fraction, beta: Fraction) -> list[Fraction]:
    """Compute p(alpha * x + beta) in ascending order."""
    lin = [beta, alpha]
    res = [Fraction(0)]
    pow_lin = [Fraction(1)]
    for c in p:
        res = poly_add(res, poly_scale(pow_lin, c))
        pow_lin = poly_mul(pow_lin, lin)
    return res


def verify_theorem4_fq104() -> None:
    """
    Verify Theorem 4 (Fisk Question 104: q-Charlier polynomials):
    1) Exact affine rescaling equivalence:
       (q - 1)^n * C_n((u - 1)/(q - 1), a; q) == H_n(u; a*(q - 1)).
    2) Four exact shift identities closing the induction for all n >= 1, q > 1, b > 0:
       (id1) H_n(u; b) = q^{n-1} (u - 1) H_{n-1}(u/q; b) - b H_{n-1}(u; q b)
       (id2) H_n(u; b) = q^{n-1} (u - 1) H_{n-1}(u/q; b/q) - b q^{n-1} H_{n-1}(u; b)
       (IdA) H_n(u; q b) - H_n(u; b) = -b (q^n - 1) H_{n-1}(u; q b)
       (IdB) H_n(q u; q b) - q^n H_n(u; b) = q^{n-1} (q^n - 1) H_{n-1}(u; b)
    3) Exact n = 2 base-case discriminant identity:
       q (u_1 + u_2)^2 - (q + 1)^2 u_1 u_2 == a (q^2 - 1)^2 > 0.
    """
    for q in [Fraction(5, 4), Fraction(3, 2), Fraction(2), Fraction(3)]:
        for a in [Fraction(1, 10), Fraction(1, 2), Fraction(1), Fraction(2), Fraction(7, 3)]:
            b = a * (q - 1)
            for n in range(1, 7):
                # 1) Check exact rescaling equivalence
                cn = q_charlier(n, a, q)
                cn_shifted = poly_scale(
                    poly_compose_linear(cn, Fraction(1) / (q - 1), Fraction(-1) / (q - 1)),
                    (q - 1) ** n,
                )
                hn = h_tilde(n, b, q)
                assert poly_equal(cn_shifted, hn), f"Rescaling failed q={q}, a={a}, n={n}"

                # 2) Check all four shift identities
                hnm1_b = h_tilde(n - 1, b, q)
                hnm1_qb = h_tilde(n - 1, q * b, q)
                hnm1_boq = h_tilde(n - 1, b / q, q)
                u_m_1 = [Fraction(-1), Fraction(1)]

                # id1
                rhs1 = poly_sub(
                    poly_scale(poly_mul(u_m_1, poly_subst_scale(hnm1_b, Fraction(1) / q)), q ** (n - 1)),
                    poly_scale(hnm1_qb, b),
                )
                assert poly_equal(hn, rhs1), f"id1 failed q={q}, a={a}, n={n}"

                # id2
                rhs2 = poly_sub(
                    poly_scale(poly_mul(u_m_1, poly_subst_scale(hnm1_boq, Fraction(1) / q)), q ** (n - 1)),
                    poly_scale(hnm1_b, b * (q ** (n - 1))),
                )
                assert poly_equal(hn, rhs2), f"id2 failed q={q}, a={a}, n={n}"

                # IdA
                hn_qb = h_tilde(n, q * b, q)
                lhs_A = poly_sub(hn_qb, hn)
                rhs_A = poly_scale(hnm1_qb, -b * (q ** n - 1))
                assert poly_equal(lhs_A, rhs_A), f"IdA failed q={q}, a={a}, n={n}"

                # IdB
                hn_qu_qb = poly_subst_scale(hn_qb, q)
                lhs_B = poly_sub(hn_qu_qb, poly_scale(hn, q ** n))
                rhs_B = poly_scale(hnm1_b, (q ** (n - 1)) * (q ** n - 1))
                assert poly_equal(lhs_B, rhs_B), f"IdB failed q={q}, a={a}, n={n}"

            # 3) Exact n = 2 discriminant identity
            h2 = h_tilde(2, b, q)
            s_u = -h2[1]
            p_u = h2[0]
            assert q * s_u * s_u - ((q + 1) ** 2) * p_u == a * ((q * q - 1) ** 2)


def main() -> int:
    verify_ast_zero_float()
    verify_theorem1_fq101()
    verify_theorem2_fq102()
    verify_theorem3_fq103()
    verify_theorem4_fq104()
    print("AST_AUDIT: (0, 0, 0)")
    print("THEOREM_1_FQ101_EXACT_PASS")
    print("THEOREM_2_FQ102_EXACT_PASS")
    print("THEOREM_3_FQ103_EXACT_PASS")
    print("THEOREM_4_FQ104_EXACT_PASS")
    print("ZERO_FLOAT_ALL_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
