"""Lemma 7' (cubes), revised after the blind check (second_moment_check.md).

For q = l^j and every t mod 2q (N_q(t^2 - 4b^3) depends only on t mod 2q):
  W_N(q) = sum_b N_q(t^2-4b^3)^2          (the quantity the proof bounds)
  W_a(q) = sum_b a_{t^2-4b^3}(q)^2,  a(q) = sum_{i<=j} (-1)^(j-i) N_{l^i}   (the lemma's quantity)
Prediction: max_t W/phi(q) <= C j, slope 3 in j when units have 3 cube roots (l = 3 or l = 1 mod 3), else 1.
Uniformity in t for composite n then follows from multiplicativity: S(n, t) = prod_{l^e || n} S(l^e, t),
and t can be chosen independently mod each 2 l^e (CRT), so max_t S(n) = prod max_t S(l^e).
The multiplicativity itself is spot-checked for all t at a few n.
"""
import sys
from math import gcd
import numpy as np
sys.path.insert(0, '.')
from local import square_counts


def Ntab(q):
    c = square_counts(q)
    tab = np.zeros(4 * q, dtype=np.int64)
    for r, k in c.items(): tab[r] = k
    return tab


def moments(l, j):
    """Arrays over t mod 2q of W_N and W_a, q = l^j."""
    q = l ** j
    t = np.arange(2 * q, dtype=np.int64)[:, None]
    b = np.array([x for x in range(1, q) if x % l], dtype=np.int64)[None, :]
    Nj = Ntab(q)[(t * t - 4 * (b ** 3 % (4 * q))) % (4 * q)]
    a = np.zeros_like(Nj)
    for i in range(0, j + 1):
        qi = l ** i
        Ni = np.ones_like(Nj) if i == 0 else Ntab(qi)[(t * t - 4 * (b ** 3 % (4 * qi))) % (4 * qi)]
        a += (-1) ** (j - i) * Ni
    return (Nj ** 2).sum(axis=1), (a ** 2).sum(axis=1), b.size


def S_composite(n):
    """S(n, t) = sum over units b mod n of a(b)^2, for every t mod 2n, from the definition."""
    divs = [d for d in range(1, n + 1) if n % d == 0]
    lam = {}
    for d in divs:
        m, k, p = n // d, 0, 2
        while m > 1:
            while m % p == 0: m //= p; k += 1
            p += 1
        lam[d] = (-1) ** k
    t = np.arange(2 * n, dtype=np.int64)[:, None]
    b = np.array([x for x in range(1, n + 1) if gcd(x, n) == 1], dtype=np.int64)[None, :]
    a = np.zeros((2 * n, b.size), dtype=np.int64)
    for d in divs:
        a += lam[d] * (Ntab(d)[(t * t - 4 * (b ** 3 % (4 * d))) % (4 * d)] if d > 1 else 1)
    return (a ** 2).sum(axis=1)


if __name__ == "__main__":
    print("max over ALL t mod 2q of W/phi(q), q = l^j:  N-moment | a-moment")
    for l, jmax in [(2, 8), (3, 6), (5, 4), (7, 3), (11, 3), (13, 3), (19, 2), (31, 2), (37, 2)]:
        row = []
        for j in range(1, jmax + 1):
            WN, Wa, ph = moments(l, j)
            row.append(f"j={j}: {WN.max()/ph:.2f} | {Wa.max()/ph:.2f}")
        print(f"   l={l:2d}: " + ";  ".join(row), flush=True)
    print("j = 1, primes 5..199, all t: max W_N/phi and W_a/phi")
    ps = [p for p in range(5, 200) if all(p % d for d in range(2, int(p ** 0.5) + 1))]
    mN = max(moments(p, 1)[0].max() / (p - 1) for p in ps)
    ma = max(moments(p, 1)[1].max() / (p - 1) for p in ps)
    print(f"   max W_N/phi = {mN:.2f}, max W_a/phi = {ma:.2f}")
    print("multiplicativity S(n,t) = prod S(l^e,t), all t mod 2n")
    for n in [12, 18, 36, 45, 63, 98, 105, 144, 180, 273]:
        Sn = S_composite(n)
        fac, m, p = [], n, 2
        while m > 1:
            if m % p == 0:
                e = 0
                while m % p == 0: m //= p; e += 1
                fac.append(p ** e)
            p += 1
        prod = np.ones(2 * n, dtype=np.int64)
        for q in fac:
            Sq = S_composite(q)
            prod *= Sq[np.arange(2 * n) % (2 * q)]
        print(f"   n={n}: exact = {bool((Sn == prod).all())}")
