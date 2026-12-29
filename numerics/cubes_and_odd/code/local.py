"""Local densities and Kloosterman averages for lambda_f(p^j), j = 2 (check) and j = 3 (new).

Definitions follow the prime-squares paper:
  N_q(D)      = #{x mod 2q : x^2 = D mod 4q}
  nu_t^(j)(q) = average over units b mod q of N_q(t^2 - 4 b^j)
  delta(l^n)  = sum_{i<=n} (-1)^(n-i) nu(l^i)
  E_l(t)      = sum_n delta(l^n) l^(-n)
  A_j(c)      = phi(c)^-1 sum_{a unit mod c} S(a^j, 1; c)
  G_j(c)      = A_j(c) c^-2 prod_{l|c} (1 - l^-2)^-1
Lemma 8(b) for j = 2: E_l(t) = sum_n G(l^n) c_{l^n}(t)   (Ramanujan sums).
"""
import cmath
import math
from functools import lru_cache
from math import gcd

import cypari2

pari = cypari2.Pari()


@lru_cache(maxsize=None)
def square_counts(q):
    cnt = {}
    for x in range(2 * q):
        r = x * x % (4 * q)
        cnt[r] = cnt.get(r, 0) + 1
    return cnt


def nu(t, q, j):
    cnt = square_counts(q)
    units = [b for b in range(q) if gcd(b, q) == 1]
    tot = sum(cnt.get((t * t - 4 * pow(b, j, 4 * q)) % (4 * q), 0) for b in units)
    return tot / len(units)


def euler_factor(t, l, j, qmax=200000):
    nus = [1.0]
    q = l
    while q <= qmax:
        nus.append(nu(t, q, j))
        q *= l
    stable = abs(nus[-1] - nus[-2]) < 1e-12
    # delta(n) = nu(n) - delta(n-1); extend with the last nu value
    E, d = 1.0, 1.0
    for n in range(1, 400):
        v = nus[n] if n < len(nus) else nus[-1]
        d = v - d
        E += d * l ** (-n)
    return E, stable, nus


def kloosterman(m, n, c):
    return sum(cmath.exp(2j * math.pi * (m * x + n * pow(x, -1, c)) / c)
               for x in range(1, c) if gcd(x, c) == 1) if c > 1 else 1


def A(c, j):
    units = [a for a in range(1, c + 1) if gcd(a, c) == 1]
    return sum(kloosterman(pow(a, j, c), 1, c) for a in units) / len(units)


def primes_of(c):
    return [int(p) for p in pari.factor(c)[0]] if c > 1 else []


def G(c, j):
    val = A(c, j) / c ** 2
    for l in primes_of(c):
        val /= 1 - l ** -2
    return val


def ramanujan(c, t):
    return sum(cmath.exp(2j * math.pi * a * t / c) for a in range(1, c + 1) if gcd(a, c) == 1).real


def dual_side(t, l, j, nmax):
    return sum((G(l ** n, j) * ramanujan(l ** n, t)).real for n in range(nmax + 1))
