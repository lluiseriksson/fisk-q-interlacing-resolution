# Complete Resolution of Fisk's Four Open Questions on $q$-Interlacing and Affine Root Separation

**Author:** Lluis Eriksson

This repository contains the manuscript and machine-checkable verification suite resolving Questions 101, 102, 103, and 104 from Chapter 11 of Steve Fisk's monograph *Polynomials, roots, and interlacing* (2008, `arXiv:math/0612833`).

## Summary of Main Results

1. **Theorem 1 (Question 101, Sharp $q$-Newton Inequality):** For all $q > 0$, $n \ge 2$, $f(x) = \sum_{i=0}^n a_i x^i \in \mathcal{H}_q^+(n)$, and $0 \le k \le n - 2$,
   $$\frac{a_{k+1}^2}{a_k a_{k+2}} \ge \frac{1}{q} \cdot \frac{[k+2]_q [n-k]_q}{[k+1]_q [n-k-1]_q},$$
   with equality if and only if $q = 1$ and all roots coincide, or $q \neq 1$ and $f(x) = c \prod_{j=0}^{n-1}(x - \lambda \tilde{q}^j)$ ($\tilde{q} = \max(q, q^{-1})$, $\lambda > 0$, $c \neq 0$).

2. **Theorem 2 (Question 102, Symmetric $q$-Derivative Trichotomy):** For $f \in \mathcal{H}_q^+(n)$, $D_q^{\mathrm{sym}} f$ is always real-rooted with positive roots, governed by the golden ratio $\phi = (1+\sqrt{5})/2$ and the supergolden ratio square $q_* = \psi^2 \approx 2.1478990357$ (unique real root of $q^3 - q^2 - 2q - 1 = 0$):
   - $1 < q < \phi$: exact double roots are attained at $x = q$ (so $\min \operatorname{sep} = 1$).
   - $q = \phi$: all roots are strictly simple while $\inf \operatorname{sep} = 1$.
   - $q > \phi$: $\operatorname{sep}(D_q^{\mathrm{sym}} f) > q^2/(q+1)$ universally, with sharp infimum $q^2/(q+1)$.
   - $D_q^{\mathrm{sym}}(\mathcal{H}_q^+) \subseteq \mathcal{H}_{q^{1/2}}^+$ holds if and only if $q \ge q_*$.

3. **Theorem 3 (Question 103, Complex Perturbation $f + i \alpha f$):** For every orientation-preserving affine map $\alpha(x) = qx + b$ ($q > 0$, $(q,b) \neq (1,0)$) and every $f \in \mathbb{R}[x]$ with $f \succeq \alpha^2 f$, all non-fixed-point roots of $f + i \alpha f$ lie in the open lower half-plane and $g(x) = \prod (x - \operatorname{Re} z_k)$ satisfies $f \succeq g \succeq \alpha f$ (strictly when $f$ does not vanish at the fixed point of $\alpha$). Weakening $f \succeq \alpha^2 f$ to $f \succeq \alpha f$ fails already at $n = 2$.

4. **Theorem 4 (Question 104, $q$-Charlier Polynomials):** For all $q > 1$, $a > 0$ (strengthening Fisk's $a > 1$), and $n \ge 1$, the $q$-Charlier polynomial $C_n(x,a;q)$ has $n$ simple positive roots satisfying $r_{k+1}^{(n)} > q r_k^{(n)} + 1 > q r_k^{(n)}$ and $r_k^{(n)} < r_k^{(n-1)} < (r_{k+1}^{(n)} - 1)/q$.

## Repository Structure

- `paper/main.tex`, `paper/main.pdf`: Complete self-contained manuscript.
- `verify/verify_zero_float.py`: AST-audited `(0, 0, 0)` zero-float exact rational verification across all four theorems and explicit certificates.
- `verify/hp_check.py`: 50-digit `mpmath` cross-verification (including 50-digit Aberth-Ehrlich root finding up to degree $n = 20$).
- `tests/test_all.py`: `pytest -W error` test suite with adversarial negative controls.
- `lean/FiskQInterlacing.lean`, `lean/AuditAxioms.lean`: `Init`-only Lean 4.36.0 formalization (`warningAsError := true`, 0 `sorry`, 0 `admit`, 0 `native_decide`, axioms strictly contained in `{propext, Quot.sound}`).

## Reproducing All Checks

```bash
python verify/verify_zero_float.py
python verify/hp_check.py
pytest -W error
cd lean && lake build && lake env lean AuditAxioms.lean
```

## License

MIT License (see `LICENSE`).
