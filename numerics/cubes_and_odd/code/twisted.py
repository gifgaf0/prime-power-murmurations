"""Single-prime twisted duality for j = 3.

Squares (Lemma 8(b)): E_l(t) = sum_n G(l^n) c_{l^n}(t).  Since c_c(t) = sum_{u unit mod c} e(ut/c),
the frequency-u/l Fourier coefficient of E_l (u a unit) is G(l), the same for every u.

For cubes E_l(t) varies with the cubic class of t, so the level-l coefficient w(u) can vary with u.
Candidate: w(u) = l^-2 (1 - l^-2)^-1 * B_k(u),  B_k(u) = phi(l)^-1 sum_{a unit} S(a^3 u^k, 1; l).
(k = 0 is the untwisted A3(l) that failed.)

The t = 0 mod l class adds the same constant to every w(u), so the clean test uses differences:
  [D(u) - D(u')] / [B_k(u) - B_k(u')]  should equal  l^-2 (1 - l^-2)^-1,
with D(u) = l^-1 sum_{t unit mod l} E_l(t) e(-ut/l), exact because E_l(t) for units t is exact.
"""
import cmath, math, sys
from math import gcd
sys.path.insert(0, '.')
from local import euler_factor, kloosterman


def e(x):
    return cmath.exp(2j * math.pi * x)


def run(l, j=3, ks=(0, 1, 2)):
    units = list(range(1, l))
    E = {t: euler_factor(t, l, j, qmax=200000)[0] for t in units}
    D = {u: sum(E[t] * e(-u * t / l) for t in units) / l for u in units}
    pred = l ** -2 / (1 - l ** -2)
    S = {m: kloosterman(m, 1, l) for m in range(l)}
    out = {}
    for k in ks:
        B = {u: sum(S[pow(a, 3, l) * pow(u, k, l) % l] for a in units) / (l - 1) for u in units}
        ratios = []
        for u in units:
            for v in units:
                if abs(B[u] - B[v]) > 1e-6:
                    ratios.append(((D[u] - D[v]) / (B[u] - B[v])).real)
        out[k] = (min(ratios), max(ratios)) if ratios else None
    imagD = max(abs(D[u].imag) for u in units)
    return pred, out, imagD


if __name__ == "__main__":
    print("l    predicted l^-2/(1-l^-2)   k: ratio range [min, max] of dD/dB")
    for l in [7, 13, 19, 31, 37, 43]:
        pred, out, imagD = run(l)
        line = f"{l:3d}  {pred:.10f}  "
        for k, r in out.items():
            line += f"  k={k}: " + ("B constant" if r is None else f"[{r[0]:.10f}, {r[1]:.10f}]")
        print(line, f"  (max |Im D| = {imagD:.1e})")
