"""
50-digit mpmath high-precision verification for Fisk (2008) Questions 101-104.
Prints HP_ALL_PASS on full verification.
"""

import sys
import mpmath as mp
import inspect

def mp_polyroots_desc(desc_coeffs, **kwargs):
    """Cross-version mp.polyroots accepting descending coefficients without deprecation warnings."""
    if "asc" in inspect.signature(mp.polyroots).parameters:
        return mp.polyroots(list(reversed(desc_coeffs)), asc=True, **kwargs)
    return mp.polyroots(desc_coeffs, **kwargs)


mp.mp.dps = 50


def q_int_mp(m: int, q: mp.mpf) -> mp.mpf:
    acc = mp.mpf(0)
    p = mp.mpf(1)
    for _ in range(m):
        acc += p
        p *= q
    return acc


def poly_from_roots_mp(roots: list[mp.mpf]) -> list[mp.mpf]:
    """Ascending coefficients of prod(x - r)."""
    p = [mp.mpf(1)]
    for r in roots:
        nxt = [mp.mpf(0)] * (len(p) + 1)
        for i, c in enumerate(p):
            nxt[i] -= r * c
            nxt[i + 1] += c
        p = nxt
    return p


def d_q_sym_mp(a: list[mp.mpf], q: mp.mpf) -> list[mp.mpf]:
    denom = q - mp.mpf(1) / q
    return [a[i] * (q ** i - q ** (-i)) / denom for i in range(1, len(a))]


def hp_check_theorem1() -> None:
    """50-digit check of sharp q-Newton inequality (FQ101) for irrational q and n up to 10."""
    for q in [mp.mpf("1.1"), mp.sqrt(2), (1 + mp.sqrt(5)) / 2, mp.e, mp.pi]:
        for n in [3, 5, 8]:
            # Exact equality on geometric roots
            roots_geo = [q ** j for j in range(n)]
            a = poly_from_roots_mp(roots_geo)
            for k in range(n - 1):
                lhs = (a[k + 1] ** 2) / (a[k] * a[k + 2])
                rhs = (1 / q) * (q_int_mp(k + 2, q) * q_int_mp(n - k, q)) / (
                    q_int_mp(k + 1, q) * q_int_mp(n - k - 1, q)
                )
                assert abs(lhs - rhs) < mp.mpf("1e-42")
            # Strict inequality on non-geometric roots with ratio >= q
            roots_str = [q ** j * (1 + mp.mpf(j * j) / 100) for j in range(n)]
            a2 = poly_from_roots_mp(roots_str)
            for k in range(n - 1):
                lhs = (a2[k + 1] ** 2) / (a2[k] * a2[k + 2])
                rhs = (1 / q) * (q_int_mp(k + 2, q) * q_int_mp(n - k, q)) / (
                    q_int_mp(k + 1, q) * q_int_mp(n - k - 1, q)
                )
                assert lhs > rhs + mp.mpf("1e-12")


def hp_check_theorem2() -> None:
    """50-digit check of golden ratio phi, supergolden ratio psi, q_* = psi^2, and D_q^sym separation."""
    phi = (1 + mp.sqrt(5)) / 2
    assert abs(phi ** 2 - phi - 1) < mp.mpf("1e-48")
    assert mp.nstr(phi, 16) == "1.618033988749895"

    # Unique real root psi of t^3 - t^2 - 1 = 0
    psi = mp.findroot(lambda t: t ** 3 - t ** 2 - 1, mp.mpf("1.46557"))
    assert abs(psi ** 3 - psi ** 2 - 1) < mp.mpf("1e-48")
    q_star = psi ** 2
    assert abs(q_star ** 3 - q_star ** 2 - 2 * q_star - 1) < mp.mpf("1e-47")
    assert abs(q_star ** 2 / (q_star + 1) - mp.sqrt(q_star)) < mp.mpf("1e-47")
    assert mp.nstr(psi, 16) == "1.465571231876768"
    assert mp.nstr(q_star, 16) == "2.147899035704787"

    # Verify strict bound > q^{1/2} at q = q_star for n = 3..10
    for n in [3, 5, 8, 10]:
        r_star = (q_star ** (n - 1) * (q_star + 1)) / (q_star ** n + 1)
        sep = q_star / r_star
        assert sep > mp.sqrt(q_star)
        assert abs(sep - mp.sqrt(q_star) * (1 + q_star ** (-n))) < mp.mpf("1e-45")

    # Verify refutation just below q_star (q = 2.147) at sufficiently large n
    q_sub = mp.mpf("2.147")
    r_sub = (q_sub ** 19 * (q_sub + 1)) / (q_sub ** 20 + 1)
    assert q_sub / r_sub < mp.sqrt(q_sub)

    # Verify golden-ratio boundary q = phi: separation = 1 + phi^{-n} > 1
    for n in [4, 8, 15]:
        r_phi = (phi ** (n - 1) * (phi + 1)) / (phi ** n + 1)
        assert abs(phi / r_phi - (1 + phi ** (-n))) < mp.mpf("1e-45")


def aberth_fq103_add(xs: list[mp.mpf]) -> list[mp.mpc]:
    """50-digit Aberth-Ehrlich solver for f(z) + i f(z + 1) = 0."""
    n = len(xs)

    def f_over_df(z: mp.mpc) -> mp.mpc:
        f0 = mp.mpc(1)
        s0 = mp.mpc(0)
        f1 = mp.mpc(1)
        s1 = mp.mpc(0)
        for xk in xs:
            d0 = z - xk
            d1 = z + 1 - xk
            f0 *= d0
            s0 += 1 / d0
            f1 *= d1
            s1 += 1 / d1
        F = f0 + mp.mpc(0, 1) * f1
        dF = f0 * s0 + mp.mpc(0, 1) * f1 * s1
        return F / dF

    zs = [mp.mpc(xs[k] - mp.mpf("0.5"), mp.mpf("-0.5")) for k in range(n)]
    for _ in range(80):
        max_step = mp.mpf(0)
        nxt = []
        for k in range(n):
            w = f_over_df(zs[k])
            denom = 1 - w * sum(1 / (zs[k] - zs[j]) for j in range(n) if j != k)
            step = w / denom
            nxt.append(zs[k] - step)
            if abs(step) > max_step:
                max_step = abs(step)
        zs = nxt
        if max_step < mp.mpf("1e-42"):
            break
    assert max_step < mp.mpf("1e-40")
    return sorted(zs, key=lambda z: z.real)


def aberth_fq103_mult(rs: list[mp.mpf], q: mp.mpf) -> list[mp.mpc]:
    """50-digit Aberth-Ehrlich solver for f(z) + i f(q z) = 0 with f(z) = prod(z - r_k)."""
    n = len(rs)

    def f_over_df(z: mp.mpc) -> mp.mpc:
        f0 = mp.mpc(1)
        s0 = mp.mpc(0)
        f1 = q ** n
        s1 = mp.mpc(0)
        for rk in rs:
            d0 = z - rk
            d1 = z - rk / q
            f0 *= d0
            s0 += 1 / d0
            f1 *= d1
            s1 += 1 / d1
        F = f0 + mp.mpc(0, 1) * f1
        dF = f0 * s0 + mp.mpc(0, 1) * f1 * s1
        return F / dF

    zs = [mp.mpc(rs[k] * (1 + 1 / q) / 2, -rs[k] * (1 - 1 / q) / 2) for k in range(n)]
    for _ in range(80):
        max_step = mp.mpf(0)
        nxt = []
        for k in range(n):
            w = f_over_df(zs[k])
            denom = 1 - w * sum(1 / (zs[k] - zs[j]) for j in range(n) if j != k)
            step = w / denom
            nxt.append(zs[k] - step)
            if abs(step) > max_step:
                max_step = abs(step)
        zs = nxt
        if max_step < mp.mpf("1e-42"):
            break
    assert max_step < mp.mpf("1e-40")
    return sorted(zs, key=lambda z: z.real)


def hp_check_theorem3() -> None:
    """50-digit check of FQ103 (additive n=20 uniform & nonuniform, multiplicative q=3/2 & q=2)."""
    # Additive uniform n = 20
    xs20 = [mp.mpf(2 * k) for k in range(20)]
    zs20 = aberth_fq103_add(xs20)
    for k in range(20):
        assert xs20[k] - 1 < zs20[k].real < xs20[k]
        assert zs20[k].imag < 0

    # Additive nonuniform n = 8
    xs8 = [mp.mpf(0), mp.mpf(2), mp.mpf("4.1"), mp.mpf(10), mp.mpf(12), mp.mpf(14), mp.mpf(30), mp.mpf("32.5")]
    zs8 = aberth_fq103_add(xs8)
    for k in range(8):
        assert xs8[k] - 1 < zs8[k].real < xs8[k]
        assert zs8[k].imag < 0

    # Multiplicative q = 3/2, n = 8 and q = 2, n = 8
    for q in [mp.mpf("1.5"), mp.mpf("2.0")]:
        rs = [q ** (2 * k) for k in range(8)]
        zs = aberth_fq103_mult(rs, q)
        for k in range(8):
            assert rs[k] / q < zs[k].real < rs[k]
            assert zs[k].imag < 0


def hp_check_theorem4() -> None:
    """50-digit check of q-Charlier roots: 0 < r_1 < ... < r_n with r_{k+1} > q r_k + 1 for a > 0."""
    for q in [mp.mpf("1.1"), mp.mpf("1.5"), mp.mpf("2.0"), mp.mpf("3.0")]:
        for a in [mp.mpf("0.05"), mp.mpf("0.5"), mp.mpf("1.0"), mp.mpf("2.5")]:
            c_prev = [mp.mpf(0)]
            c_curr = [mp.mpf(1)]
            prev_roots = None
            for n in range(1, 9):
                m = n - 1
                qm = q_int_mp(m, q)
                # (x - a q^m - [m]) C_m - a [m] q^{m-1} C_{m-1}
                shift = -(a * (q ** m) + qm)
                nxt = [mp.mpf(0)] * (len(c_curr) + 1)
                for i, c in enumerate(c_curr):
                    nxt[i] += shift * c
                    nxt[i + 1] += c
                if m >= 1:
                    coeff = a * qm * (q ** (m - 1))
                    for i, c in enumerate(c_prev):
                        nxt[i] -= coeff * c
                c_prev, c_curr = c_curr, nxt
                # mp.polyroots expects descending order!
                rts = mp_polyroots_desc(list(reversed(c_curr)), maxsteps=200, extraprec=40)
                for r in rts:
                    assert abs(r.imag) < mp.mpf("1e-35")
                rr = sorted([r.real for r in rts])
                assert rr[0] > 0
                for k in range(len(rr) - 1):
                    # Stronger affine separation r_{k+1} > q r_k + 1!
                    assert rr[k + 1] > q * rr[k] + 1
                if prev_roots is not None:
                    # Strict interlacing r_k^{(n)} < r_k^{(n-1)} < (r_{k+1}^{(n)} - 1)/q
                    for k in range(len(prev_roots)):
                        assert rr[k] < prev_roots[k]
                        assert q * prev_roots[k] + 1 < rr[k + 1]
                prev_roots = rr


def main() -> int:
    hp_check_theorem1()
    hp_check_theorem2()
    hp_check_theorem3()
    hp_check_theorem4()
    print("HP_THEOREM_1_PASS")

    # Verify zero-root polynomials f(x) = x^m prod_{j=0}^{n-1}(x - q^j) at q = q_* and q = 2.2
    q_star_z = mp.findroot(lambda q: q ** 3 - q ** 2 - 2 * q - 1, mp.mpf("2.15"))
    for q_z in [q_star_z, mp.mpf("2.2")]:
        for m in [1, 2, 3]:
            for n in [2, 3, 4]:
                p = [mp.mpf(1)]
                for j in range(n):
                    rj = q_z ** j
                    nxt = [mp.mpf(0)] * (len(p) + 1)
                    for idx, c in enumerate(p):
                        nxt[idx] -= c * rj
                        nxt[idx + 1] += c
                    p = nxt
                f_z = [mp.mpf(0)] * m + p
                ds_z = [f_z[i] * (q_z ** i - q_z ** (-i)) / (q_z - q_z ** (-1)) for i in range(1, len(f_z))]
                pos_roots = sorted([mp.re(r) for r in mp_polyroots_desc(list(reversed(ds_z[m - 1:])), maxsteps=500, extraprec=50)])
                sep_z = min(pos_roots[j + 1] / pos_roots[j] for j in range(len(pos_roots) - 1))
                bound_m = (q_z ** (m + 1)) / (q_z ** m + 1)
                assert sep_z > bound_m, f"Zero-root sep failed: q={q_z}, m={m}, n={n}, sep={sep_z}"
                assert sep_z > (q_z ** 2) / (q_z + 1)

    print("HP_THEOREM_2_PASS")
    print("HP_THEOREM_3_PASS")
    print("HP_THEOREM_4_PASS")
    print("HP_ALL_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
