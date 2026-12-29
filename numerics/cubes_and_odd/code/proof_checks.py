"""Numerical checks of the steps in the written proof (general exponent j)."""
import sys; sys.path.insert(0, '.')
import numpy as np
from math import gcd
from local import nu, euler_factor
from multiplicative import S_table, units, Gt

def B_table_j(c, j):
    S = S_table(c); b = units(c); u = np.arange(c)[:, None]
    return S[(u * u % c * (b ** j % c)[None, :]) % c].mean(axis=1)

def R(c, t, j, Bt):
    u = units(c)
    return (Bt[u] * np.exp(2j * np.pi * (u * t % c) / c)).sum().real if c > 1 else 1.0

def phi(c): return len(units(c)) if c > 1 else 1

# Step 1: the alpha-substitution: nu_t(q) = phi(q)^-1 sum_b #{alpha mod q : alpha(t - alpha) = b^j}
print("1. nu via alpha(t - alpha) = b^j")
worst = 0
for q in [2, 4, 8, 16, 3, 9, 27, 5, 25, 7, 49, 12, 45]:
    for j in (2, 3, 5):
        for t in range(0, 40):
            bs = [b for b in range(q) if gcd(b, q) == 1]
            cnt = sum(1 for b in bs for a in range(q) if (a * (t - a) - pow(b, j, q)) % q == 0)
            worst = max(worst, abs(cnt / len(bs) - nu(t, q, j)))
print("   max error:", worst)

# Step 2: nu_t(l^i) = (1 - 1/l) sum_{n<=i} R_n(t) / phi(l^n), i >= 1
print("2. Fourier formula for nu_t(l^i)")
worst = 0
for l, imax in [(2, 6), (3, 4), (5, 3), (7, 3)]:
    for j in (2, 3, 5):
        Bt = {l ** n: B_table_j(l ** n, j) for n in range(1, imax + 1)}
        for i in range(1, imax + 1):
            for t in range(0, 30):
                rhs = (1 - 1 / l) * (1 + sum(R(l ** n, t, j, Bt[l ** n]) / phi(l ** n) for n in range(1, i + 1)))
                worst = max(worst, abs(rhs - nu(t, l ** i, j)))
print("   max error:", worst)

# Step 3: B(l^n; u) = 0 for n >= 2 when l does not divide j  (Hensel)
print("3. B(l^n) at n >= 2")
for j in (3, 5):
    for c in [4, 8, 16, 25, 49, 121, 9, 27, 125]:
        l = [p for p in (2, 3, 5, 7, 11) if c % p == 0][0]
        mx = abs(B_table_j(c, j)[units(c)]).max()
        print(f"   j={j} c={c:3d} (l | j: {j % l == 0}): max|B| = {mx:.1e}")

# Step 4: E_l(t) - 1 = sum_n Gt(l^n) R_n(t), j = 5 (new exponent, not used to find the identity)
print("4. single-prime identity for j = 5")
worst = 0
for l, N in [(2, 6), (3, 4), (5, 4), (11, 2)]:
    Bt = {l ** n: B_table_j(l ** n, 5) for n in range(1, N + 1)}
    for t in range(1, 40):
        E = euler_factor(t, l, 5, qmax=60000)[0]
        worst = max(worst, abs(E - 1 - sum(Gt(l ** n) * R(l ** n, t, 5, Bt[l ** n]) for n in range(1, N + 1))))
print("   max error:", worst)
