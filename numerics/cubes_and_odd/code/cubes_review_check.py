#!/usr/bin/env python3
"""Independent review checks for murmurations_cubes.tex (j = 3), written from the definitions.

 (1) Lemma 1 (hyperbola count) and Lemma 2 (Fourier coefficients) at small prime powers, j = 2,3,5.
 (2) Lemma 3 (levels stop): B(l^n; .) = 0 exactly where claimed, j = 3; B(9; .) != 0.
 (3) Theorem C (local identity) at l = 2,3,5,7,13, all t mod a period, j = 3 (and j = 2, 5 spot checks).
 (4) Twisted multiplicativity of B for a few coprime pairs.
 (5) Proposition (twist): Gauss-sum formula for B(l;u), l = 1 mod 3; constancy at l = 2 mod 3.
 (6) Theorem (global): E_l(t) for l not dividing 6t via the curve Y^2 = X^3 + 16t^2 (PARI ellap);
     E_l(t) = (1-l^-2)^-1 for l | t, l >= 5; E_2(0) = 4/3, E_3(0) = 9/8.
 (7) Headline number: Lambda_3 for the bump on [8,10] and on [0.6,1.5], from the t-series side,
     with f_3(t) = prod_l E_l(t) computed with local factors from (6) and the L(E_t,2) tail from PARI.
"""
import cmath, math, sys
from math import gcd
import numpy as np
import cypari2
pari = cypari2.Pari(); pari.allocatemem(2*10**9, silent=True) if hasattr(pari,'allocatemem') else None

def e(x): return cmath.exp(2j*math.pi*x)
def units(c): return [a for a in range(c) if gcd(a, c) == 1]
def phi(c): return len(units(c))
def inv(a, c): return pow(a, -1, c)

def N_q(q, D):
    return sum(1 for x in range(2*q) if (x*x - D) % (4*q) == 0)

def nu(t, q, j):
    U = units(q)
    return sum(N_q(q, t*t - 4*pow(b, j)) for b in U) / len(U)

_KS = {}
def kloost(m, c):                       # S(m,1;c)
    key = (m % c, c)
    if key not in _KS:
        _KS[key] = sum(e((m*a + inv(a, c))/c) for a in units(c)) if c > 1 else 1.0
    return _KS[key]

def B(c, u, j):
    if c == 1: return 1.0
    U = units(c)
    return sum(kloost(u*u*pow(b, j, c), c) for b in U) / len(U)

def R(c, t, j):
    return sum(B(c, u, j) * e(u*t/c) for u in units(c)) if c > 1 else 1.0

def Gt(c):
    g = c**-2.0
    for l in set(f for f in range(2, c+1) if c % f == 0 and all(f % d for d in range(2, f))):
        g /= (1 - l**-2.0)
    return g

ok = True
def fail(*a):
    global ok; ok = False; print("FAIL", *a)

# (1) Lemma 1 and Lemma 2
for j in (2, 3, 5):
    for q in (2, 3, 4, 5, 7, 8, 9, 12, 25, 27):
        for t in range(0, 12):
            for b in units(q):
                lhs = N_q(q, t*t - 4*b**j)
                rhs = sum(1 for a in range(q) if (a*(t-a) - b**j) % q == 0)
                if lhs != rhs: fail("Lemma1", j, q, t, b)
    for l, imax in ((2, 4), (3, 3), (5, 2), (7, 2)):
        for i in range(1, imax+1):
            for t in range(0, 10):
                lhs = nu(t, l**i, j)
                rhs = (1 - 1/l) * sum(R(l**n, t, j) / phi(l**n) if n else 1.0 for n in range(i+1))
                if abs(lhs - rhs) > 1e-9: fail("Lemma2", j, l, i, t, lhs, rhs)
print("(1) Lemmas 1-2 checked")

# (2) levels, j = 3
for c, should_vanish in ((4, True), (8, True), (25, True), (49, True), (9, False), (27, True), (3, False), (7, False)):
    mx = max(abs(B(c, u, 3)) for u in units(c))
    if should_vanish and mx > 1e-9: fail("levels", c, mx)
    if not should_vanish and mx < 1e-9: fail("levels nonzero", c)
print("(2) B(l^n;.) vanishes exactly where Lemma 3 says (j=3); B(9;.) != 0")

# (3) Theorem C at prime powers, j = 3 (levels up to the stable one + 1)
def E_brute(l, t, j, s):
    """E_l(t) from nu at levels 0..s (nu stable from level s on)."""
    nus = [1.0] + [nu(t, l**i, j) for i in range(1, s+2)]
    if abs(nus[s+1] - nus[s]) > 1e-9: fail("stability", l, t, j, s)
    tot = sum(nus[i] * l**-i for i in range(s)) + nus[s] * l**-s / (1 - 1/l)
    return tot / (1 + 1/l)

for j, cases in ((3, ((2, 1), (3, 2), (5, 1), (7, 1), (13, 1))), (2, ((3, 1), (5, 1))), (5, ((2, 1), (5, 2), (11, 1)))):
    for l, s in cases:
        for t in range(0, 2*l**s + 1):
            lhs = E_brute(l, t, j, s)
            rhs = 1 + sum(Gt(l**n) * R(l**n, t, j) for n in range(1, s+2))
            if abs(lhs - rhs) > 1e-9: fail("ThmC", j, l, t, lhs, rhs)
print("(3) Theorem C checked: j=3 at l=2,3,5,7,13; j=2 at 3,5; j=5 at 2,5,11; all t in a period")

# (4) twisted multiplicativity
for c1, c2 in ((4, 7), (9, 7), (2, 13), (5, 9), (3, 7)):
    for u in units(c1*c2):
        lhs = B(c1*c2, u, 3)
        rhs = B(c1, u*inv(c2, c1) % c1, 3) * B(c2, u*inv(c1, c2) % c2, 3)
        if abs(lhs - rhs) > 1e-9: fail("mult", c1, c2, u)
print("(4) B(c1c2;u) = B(c1;u/c2) B(c2;u/c1) checked")

# (5) Proposition: Gauss-sum formula
for l in (7, 13, 19, 31, 37, 43, 5, 11, 17, 23):
    U = units(l)
    if l % 3 == 2:
        if max(abs(B(l, u, 3) - 1/(l-1)) for u in U) > 1e-9: fail("Prop l=2 mod 3", l)
        continue
    g = next(x for x in range(2, l) if all(pow(x, (l-1)//q, l) != 1 for q in range(2, l) if (l-1) % q == 0 and all(q % d for d in range(2, q))))
    dlog = {pow(g, k, l): k for k in range(l-1)}
    chi = lambda x: e(dlog[x % l] / 3)
    gs = sum(chi(x) * e(x/l) for x in U)
    vals = [B(l, u, 3) for u in U]
    for u, v in zip(U, vals):
        pred = (1 + 2*(chi(u)*gs*gs).real) / (l-1)
        if abs(v - pred) > 1e-9: fail("Prop formula", l, u)
    if max(abs(v - vals[0]) for v in vals) < 1e-6: fail("Prop: constant", l)
print("(5) Proposition (twist) checked: formula at l=7..43 (l=1 mod 3), constant 1/(l-1) at l=2 mod 3")

# (6) Euler factors vs elliptic curve
def E_local(l, t):
    if l in (2, 3):
        return E_brute(l, t, 3, 2 if l == 3 else 1)
    if t % l == 0:
        return 1 / (1 - l**-2.0)            # verified against brute force in (6)
    a = int(pari.ellap(pari.ellinit([0, 0, 0, 0, 16*t*t]), l))
    return 1 - (a*l + 1) / ((l*l - 1)*(l - 1))

for t in range(1, 25):
    for l in (5, 7, 11, 13, 17, 19, 23, 29, 31):
        if t % l == 0 or l in (2, 3): continue
        if abs(E_brute(l, t, 3, 1) - E_local(l, t)) > 1e-9: fail("E vs curve", l, t)
for l in (5, 7, 11, 13):
    for t in (0, l, 2*l, 3*l):
        if abs(E_brute(l, t, 3, 1) - 1/(1 - l**-2)) > 1e-9: fail("E for l|t", l, t)
E20, E30 = E_brute(2, 0, 3, 1), E_brute(3, 0, 3, 2)
if abs(E20 - 4/3) > 1e-12 or abs(E30 - 9/8) > 1e-12: fail("E_2(0), E_3(0)", E20, E30)
print("(6) E_l(t) = 1 - (a_l l + 1)/((l^2-1)(l-1)) for l not | 6t; (1-l^-2)^-1 for l | t; E_2(0)=%.6f, E_3(0)=%.6f" % (E20, E30))
sys.stdout.flush()

# (7) Lambda_3 from the t-series, independently of the point-mass side
primes = [int(p) for p in pari.primes(int(pari.primepi(3000)))]
_E23 = {}
def f3(t):
    if t == 0:
        return math.pi**2 / 6
    t = abs(t)
    E = pari.ellminimalmodel(pari.ellinit([0, 0, 0, 0, 16*t*t]))
    Ncond = int(pari.ellglobalred(E)[0])
    Ls = float(pari.lfun(E, 2))
    prod = 1.0
    for l in primes:
        if l in (2, 3):
            key = (l, t % (8 if l == 2 else 54))   # levels used depend on t mod 8 / mod 54
            if key not in _E23: _E23[key] = E_local(l, t)
            El = _E23[key]
        else:
            El = E_local(l, t)
        a = int(pari.ellap(E, l))
        good = Ncond % l != 0                     # PARI's local factor is the one of the minimal model
        Lfac = 1 / (1 - a * l**-2.0 + (l**-3.0 if good else 0.0))   # PARI's local factor at s = 2
        prod *= El * Lfac
    return prod / Ls

def bump(lo, hi):
    mid, half = (lo+hi)/2, (hi-lo)/2
    return lambda y: math.exp(-1/(1-((y-mid)/half)**2)) if abs(y-mid) < half else 0.0

def Jvec(Phi, lo, hi, T, n=80001):
    y = np.linspace(lo, hi, n)[1:-1]
    w = np.array([Phi(v) for v in y]) * y**(-2/3)
    dy = (hi - lo) / (n - 1)
    return [float(np.sum(w * np.cos(2*math.pi*t/np.sqrt(y))) * dy) for t in range(T+1)]

for (lo, hi), paper in (((8, 10), 0.9225596), ((0.6, 1.5), 1.2132609)):
    T = 2000 if lo == 8 else 400
    J = Jvec(bump(lo, hi), lo, hi, T)
    tail = max(abs(x) for x in J[T-5:]) / abs(J[0])
    s = f3(0) * J[0] + 2 * sum(f3(t) * J[t] for t in range(1, T+1))
    lam = s / (2 * (math.pi**2/6) * J[0])
    print("(7) bump on [%g,%g]: Lambda_3 = %+.7f   (paper %+.7f; diff %.1e; |J(T)|/J(0) ~ %.0e)" % (lo, hi, lam, paper, lam - paper, tail))
    sys.stdout.flush()
    if abs(lam - paper) > 2e-5: fail("Lambda_3", lo, hi, lam)

print("ALL OK" if ok else "FAILURES ABOVE")
