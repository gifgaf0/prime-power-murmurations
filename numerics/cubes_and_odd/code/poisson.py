"""Theorem B3 numerically: the t-series  sum_t f3(t) J(t)  against the point masses
2 sum_c Gt(c) sum_{(m,c)=1} B(c; m) psi3(m/c),   psi3(x) = Phi(x^-2) x^(-5/3),
J(t) = int Phi(y) cos(2 pi t / sqrt y) y^(-2/3) dy = 2 int psi3(x) cos(2 pi t x) dx.
Reported as the would-be limit  Lambda = sum_t f3(t) J(t) / (2 zeta(2) J(0)).
"""
import sys, math, time
import numpy as np
sys.path.insert(0, '.')
from f3 import f3, pari
from multiplicative import B_table

BUMPS = {"[8,10]": (8.0, 10.0), "[0.6,1.5]": (0.6, 1.5), "[1.6,3]": (1.6, 3.0)}


def Phi(y, a, b):
    m, h = (a + b) / 2, (b - a) / 2
    z = (y - m) / h
    out = np.zeros_like(y)
    ok = np.abs(z) < 1
    out[ok] = np.exp(-1 / (1 - z[ok] ** 2))
    return out


def psi3(x, a, b):
    return Phi(x ** -2.0, a, b) * x ** (-5 / 3)


def J_table(a, b, T, n=None):
    width = a ** -0.5 - b ** -0.5
    n = n or int(40 * (T + 50) * width) + 4001
    x = np.linspace(b ** -0.5, a ** -0.5, n)
    w = psi3(x, a, b) * (x[1] - x[0])            # trapezoid = spectral for a smooth compactly supported integrand
    t = np.arange(T + 1)
    out = np.empty(T + 1)
    for s in range(0, T + 1, 200):
        tt = t[s:s + 200]
        out[s:s + 200] = 2 * (w[None, :] * np.cos(2 * np.pi * tt[:, None] * x[None, :])).sum(axis=1)
    return out


def t_side(a, b, tol=1e-11, Tmax=6000):
    J = J_table(a, b, Tmax)
    T = int(np.nonzero(np.abs(J) > tol * abs(J[0]))[0].max()) + 1
    tot = f3(0) * J[0] + 2 * sum(f3(t, 5000) * J[t] for t in range(1, T + 1))
    return tot / (2 * float(pari.zeta(2)) * J[0]), T, J[0]


# ---- point masses -------------------------------------------------------------
def spf_sieve(n):
    s = np.zeros(n + 1, dtype=np.int64)
    for p in range(2, n + 1):
        if s[p] == 0:
            s[p::p][s[p::p] == 0] = p
    return s


def powmod(v, e, l):
    r = np.ones_like(v); v = v % l
    while e:
        if e & 1: r = r * v % l
        v = v * v % l; e >>= 1
    return r


class LocalB:
    def __init__(self):
        self.g2 = {}                                   # l = 1 mod 3: (g(chi)^2, generator data)
        self.small = {2: B_table(2).real, 3: B_table(3).real, 9: B_table(9).real}

    def prime(self, l, v):
        """B(l; v) for l >= 5, v array of units mod l."""
        if l % 3 == 2:
            return np.full(v.shape, 1.0 / (l - 1))
        if l not in self.g2:
            e3 = (l - 1) // 3
            xs = np.arange(1, l, dtype=np.int64)
            c = powmod(xs, e3, l)                      # chi(x) as a cube root of unity mod l
            zeta = int(c[c != 1][0])                   # fix chi: chi(x) = omega^k where c = zeta^k
            k = np.where(c == 1, 0, np.where(c == zeta, 1, 2))
            omega = np.exp(2j * np.pi / 3)
            g = (omega ** k * np.exp(2j * np.pi * xs / l)).sum()
            self.g2[l] = (g * g, zeta)
        g2, zeta = self.g2[l]
        c = powmod(v, (l - 1) // 3, l)
        k = np.where(c == 1, 0, np.where(c == zeta, 1, 2))
        chi = np.exp(2j * np.pi * k / 3)
        return (1 + 2 * (chi * g2).real) / (l - 1)

    def part(self, q, l, v):
        if q in self.small: return self.small[q][v % q]
        if q == l: return self.prime(l, v)
        return np.zeros(v.shape)                      # every other prime-power level vanishes (Lemma 3)


def point_side(a, b, Cs):
    lo, hi = b ** -0.5, a ** -0.5
    C = max(Cs)
    spf = spf_sieve(C)
    LB = LocalB()
    zeta2 = float(pari.zeta(2))
    J0 = J_table(a, b, 0)[0]
    tot, out, c_marks = 0.0, {}, sorted(Cs)
    for c in range(1, C + 1):
        n, fac = c, []
        while n > 1:
            p = int(spf[n]); q = 1
            while n % p == 0: n //= p; q *= p
            fac.append((p, q))
        if any((p >= 5 and q > p) or (p == 2 and q > 2) or (p == 3 and q > 9) for p, q in fac):
            pass                                        # B(c; .) = 0
        else:
            m = np.arange(int(math.floor(lo * c)) + 1, int(math.ceil(hi * c)), dtype=np.int64)
            if m.size:
                cop = np.ones(m.size, bool)
                for p, _ in fac: cop &= (m % p != 0)
                m = m[cop]
            if m.size:
                val = np.ones(m.size)
                Gt = c ** -2.0
                for p, q in fac:
                    Gt /= 1 - p ** -2.0
                    val *= LB.part(q, p, m * pow(c // q, -1, q) % q)
                tot += 2 * Gt * float((val * psi3(m / c, a, b)).sum())
        if c in c_marks:
            out[c] = tot / (2 * zeta2 * J0)
    return out


if __name__ == "__main__":
    for name in sys.argv[1:]:
        a, b = BUMPS[name]
        t0 = time.time()
        lam, T, J0 = t_side(a, b)
        print(f"{name}: t-side Lambda = {lam:.9f}  (|t| <= {T}, {time.time()-t0:.0f}s)", flush=True)
        Cs = [1000, 3000, 10000, 30000, 60000]
        t0 = time.time()
        ps = point_side(a, b, Cs)
        print("   point masses, c <= C: " + "  ".join(f"C={C}: {v:.7f}" for C, v in ps.items()),
              f"({time.time()-t0:.0f}s)", flush=True)
