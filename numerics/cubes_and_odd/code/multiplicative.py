"""Multiplicativity in c of the twisted cube weights, and the primes 2 and 3.

W(c, t) = Gt(c) * sum_{u unit mod c} B(c; u) e(ut/c),
Gt(c)   = c^-2 prod_{l|c} (1 - l^-2)^-1,
B(c; u) = phi(c)^-1 sum_{b unit mod c} S(u^2 b^3, 1; c).
Claim: B(c1 c2; u) = B(c1; u c2bar) B(c2; u c1bar)  (so W is multiplicative in c), and
prod_l E_l(t) = sum_c W(c, t).
"""
import sys
from math import gcd
import numpy as np

sys.path.insert(0, '.')
from local import euler_factor, nu


def units(c):
    return np.array([x for x in range(1, c + 1) if gcd(x, c) == 1]) % c


def S_table(c):
    """S(m, 1; c) for every m mod c."""
    if c == 1:
        return np.ones(1, dtype=complex)
    x = units(c)
    xbar = np.array([pow(int(v), -1, c) for v in x])
    m = np.arange(c)[:, None]
    return np.exp(2j * np.pi * ((m * x[None, :] + xbar[None, :]) % c) / c).sum(axis=1)


def B_table(c):
    """B(c; u) for every u mod c (meaningful for units u)."""
    S = S_table(c)
    b = units(c)
    u = np.arange(c)[:, None]
    return S[(u * u % c * (b ** 3 % c)[None, :]) % c].mean(axis=1)


def Gt(c):
    val = c ** -2.0
    l = 2
    n = c
    while n > 1:
        if n % l == 0:
            val /= 1 - l ** -2.0
            while n % l == 0:
                n //= l
        l += 1
    return val


def W(c, t, Btab=None):
    B = B_table(c) if Btab is None else Btab
    u = units(c)
    return (Gt(c) * (B[u] * np.exp(2j * np.pi * (u * t % c) / c)).sum()).real if c > 1 else 1.0


if __name__ == "__main__":
    print("A. B(c1c2; u) vs B(c1; u c2bar) B(c2; u c1bar), directly computed")
    for c1, c2 in [(5, 7), (7, 13), (4, 7), (8, 13), (9, 7), (3, 13), (7, 19), (13, 31), (27, 4)]:
        c = c1 * c2
        Bc, B1, B2 = B_table(c), B_table(c1), B_table(c2)
        i2, i1 = pow(c2, -1, c1), pow(c1, -1, c2)
        err = max(abs(Bc[u] - B1[u * i2 % c1] * B2[u * i1 % c2]) for u in units(c))
        print(f"   c = {c1}*{c2}: max error {err:.1e}   (max |B(c)| = {abs(Bc[units(c)]).max():.3f})")

    print("\nB. trace side: nu_t(q1 q2) vs nu_t(q1) nu_t(q2), directly from the definition")
    for q1, q2 in [(5, 7), (7, 13), (4, 7), (9, 7), (8, 13), (49, 4)]:
        err = max(abs(nu(t, q1 * q2, 3) - nu(t, q1, 3) * nu(t, q2, 3)) for t in range(0, 60))
        print(f"   q = {q1}*{q2}: max error over t = 0..59: {err:.1e}")

    print("\nC. end to end, l in {5, 7, 13}:  prod E_l(t)  vs  sum_{c | 455} W(c, t), W at c = 455 direct")
    divs = [1, 5, 7, 13, 35, 65, 91, 455]
    Bt = {c: B_table(c) for c in divs}
    worst = 0
    for t in list(range(0, 30)) + [91, 455, 910]:
        lhs = np.prod([euler_factor(t if t else 5 * 7 * 13 * 1000, l, 3, qmax=40000)[0] for l in (5, 7, 13)])
        rhs = sum(W(c, t, Bt[c]) for c in divs)
        worst = max(worst, abs(lhs - rhs))
    print(f"   max |difference| over 33 values of t: {worst:.1e}")

    print("\nD. the primes 3 and 2: E_l(t) vs sum_n W(l^n, t), n <= N")
    for l, N in [(3, 4), (2, 6)]:
        tabs = {l ** n: B_table(l ** n) for n in range(1, N + 1)}
        rows = []
        for t in range(1, 2 * l ** 3 + 1):
            E = euler_factor(t, l, 3, qmax=200000)[0]
            rhs = 1 + sum(W(l ** n, t, tabs[l ** n]) for n in range(1, N + 1))
            rows.append((t, E, rhs))
        worst = max(abs(E - r) for _, E, r in rows)
        print(f"   l={l}: max |E - sum| = {worst:.1e};  t, E, sum for t = 1..8:",
              [(t, round(E, 5), round(r, 5)) for t, E, r in rows[:8]])
