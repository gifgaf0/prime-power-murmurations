#!/usr/bin/env python3
"""Independent audit checks for 'Twisted Kloosterman duality for prime cubes'.
Written from the definitions only; shares no code with local.py / twisted.py / multiplicative.py."""
import numpy as np
from math import gcd
from fractions import Fraction
from functools import lru_cache

def units(c): return [a for a in range(c) if gcd(a, c) == 1] if c > 1 else [0]
def phi(c): return len(units(c)) if c > 1 else 1
def factor(n):
    f, d = {}, 2
    while d*d <= n:
        while n % d == 0: f[d] = f.get(d, 0)+1; n //= d
        d += 1
    if n > 1: f[n] = f.get(n, 0)+1
    return f

@lru_cache(None)
def sqcount(q):                      # N_q table: index D mod 4q -> #{x mod 2q : x^2 = D mod 4q}
    tab = [0]*(4*q)
    for x in range(2*q): tab[x*x % (4*q)] += 1
    return tab
def N(q, D): return sqcount(q)[D % (4*q)]

def nu(t, q, j):                      # definition: average over units b mod q of N_q(t^2 - 4 b^j)
    if q == 1: return Fraction(1)
    us = units(q)
    return Fraction(sum(N(q, t*t - 4*pow(b, j, q)) for b in us), len(us))

def E_exact(t, l, j, I):              # E_l(t) = (1+1/l)^-1 sum_i nu_i l^-i, tail closed once nu stabilises
    nus = [nu(t, l**i, j) for i in range(I+1)]
    assert nus[-1] == nus[-2], ("nu not yet stable", l, j, t, nus)
    s = sum(nus[i]*Fraction(1, l**i) for i in range(I)) + nus[I]*Fraction(1, l**I)/(1-Fraction(1, l))
    return s/(1+Fraction(1, l))

@lru_cache(None)
def Ktab(c):                          # S(m,1;c) for m mod c
    if c == 1: return np.array([1.0+0j])
    a = np.array(units(c)); inv = np.array([pow(int(x), -1, c) for x in a])
    m = np.arange(c)[:, None]
    return np.exp(2j*np.pi*((m*a[None, :] + inv[None, :]) % c)/c).sum(axis=1)

def Btab(c, j):                       # B(c;u) for every u mod c (only units used)
    if c == 1: return np.array([1.0+0j])
    S = Ktab(c); bs = units(c); out = np.zeros(c, complex)
    bj = np.array([pow(b, j, c) for b in bs])
    for u in units(c): out[u] = S[(u*u % c)*bj % c].mean()
    return out

def W(c, t, j):
    if c == 1: return 1.0
    Gt = c**-2.0*np.prod([1/(1-p**-2.0) for p in factor(c)])
    B = Btab(c, j)
    return (Gt*sum(B[u]*np.exp(2j*np.pi*(u*t % c)/c) for u in units(c))).real

def legendre(x, p):
    x %= p
    return 0 if x == 0 else (1 if pow(x, (p-1)//2, p) == 1 else -1)
def a_l(t, l):                        # trace of Frobenius of Y^2 = X^3 + 16 t^2 over F_l
    return -sum(legendre(X**3 + 16*t*t, l) for X in range(l))

ok = True
def check(cond, *msg):
    global ok
    if not cond: ok = False; print("FAIL", *msg)

# (1) Extended Lemma 3: levels vanish beyond e+1 (l odd) / e+2 (l = 2, j even), e = v_l(j)
print("(1) max|B(l^n;u)| by level  (prediction: 0 for n >= e+2, l odd;  n >= e+3, l = 2 and j even)")
for l, j, nmax in [(3, 3, 5), (3, 9, 5), (5, 5, 3), (2, 2, 6), (2, 4, 7), (2, 3, 5), (7, 7, 2), (3, 6, 5)]:
    e = 0; jj = j
    while jj % l == 0: e += 1; jj //= l
    row = []
    for n in range(1, nmax+1):
        mx = np.abs(Btab(l**n, j)[units(l**n)]).max(); row.append(mx)
        if l > 2: last = e+1
        else: last = e+2 if e >= 1 else 1
        if n > last: check(mx < 1e-9, "level", l, j, n, mx)
    print(f"   l={l} j={j} e={e}: " + "  ".join(f"n={n}:{m:.2g}" for n, m in enumerate(row, 1)))

# (2) nu stabilises at the predicted level (direct from the definition), all t mod l^(lvl+1)
print("(2) nu_t(l^i) constant for i >= e+1 (odd l) / e+2 (l=2, j even)")
for l, j, stab, I in [(3, 3, 2, 5), (2, 2, 3, 7), (2, 4, 4, 8), (5, 5, 2, 3), (3, 9, 3, 5)]:
    bad = 0
    for t in range(0, 3*l**2):
        v = [nu(t, l**i, j) for i in range(stab, I+1)]
        bad += len(set(v)) != 1
    check(bad == 0, "stabilisation", l, j, bad)
    print(f"   l={l} j={j}: stable from i={stab} up to i={I}: {'ok' if bad == 0 else bad}")

# (3) t = 0, j = 3: nu_0(l) = 1 and E_l(0) = 1/(1 - l^-2) for every l >= 5
print("(3) t = 0, j = 3")
for l in [5, 7, 11, 13, 17, 19, 23, 29, 31]:
    check(nu(0, l, 3) == 1, "nu_0", l)
    check(E_exact(0, l, 3, 3) == 1/(1-Fraction(1, l*l)), "E_l(0)", l)
E2, E3 = E_exact(0, 2, 3, 6), E_exact(0, 3, 3, 5)
print(f"   nu_0(l)=1 and E_l(0)=(1-l^-2)^-1 for 5<=l<=31: {'ok' if ok else 'FAIL'};  E_2(0)={E2}, E_3(0)={E3}")
print(f"   so f_3(0) = E_2(0) E_3(0) (1-1/4)(1-1/9) zeta(2) = {float(E2*E3*Fraction(3,4)*Fraction(8,9))*np.pi**2/6:.10f}  (absolutely convergent)")

# (4) l | t, l not | 6: W(l,t) = Gt(l) exactly  (R_1 = 1)
print("(4) l | t, l >= 5: R_1(t) = 1")
for l in [5, 7, 11, 13]:
    for t in [l, 2*l, 3*l, l*l]:
        w = W(l, t, 3); g = l**-2.0/(1-l**-2.0)
        check(abs(w-g) < 1e-12, "l|t", l, t, w, g)
print("   ok" if ok else "   FAIL")

# (5) Curve count and R_1 formula, and 'twist not constant' for l = 1 mod 3
print("(5) R_1(t) = -(a_l l + 1)/(l-1) for l not | 6t; B(l;u) constant in u iff l = 2 mod 3")
for l in [5, 7, 11, 13, 17, 19, 31, 37, 43]:
    for t in range(1, 2*l):
        if t % l == 0: continue
        R1 = W(l, t, 3)*l*l*(1-l**-2.0)
        check(abs(R1 + (a_l(t, l)*l+1)/(l-1)) < 1e-9, "R1", l, t)
    Bu = Btab(l, 3)[units(l)]
    spread = np.ptp(Bu.real) + np.ptp(Bu.imag)
    check((spread < 1e-9) == (l % 3 == 2), "twist constancy", l, spread)
print("   ok" if ok else "   FAIL")

# (6) Theorem 2 + 3 end to end with the 2- and 3-adic levels present (the original check used 455 = 5*7*13)
print("(6) prod_{l in {2,3,5,7}} E_l(t) = sum_{c | 4*9*5*7} W(c,t), W computed directly at composite c")
C = 4*9*5*7
divs = [d for d in range(1, C+1) if C % d == 0]
worst = 0.0
for t in list(range(1, 25)) + [0, 30, 42, 63, 105]:
    lhs = float(E_exact(t, 2, 3, 6)*E_exact(t, 3, 3, 5)*E_exact(t, 5, 3, 3)*E_exact(t, 7, 3, 3))
    # sum over c | C picks up only levels <= v_l(C); prediction: 2-levels >=2 and 3-levels >=3 vanish, so C suffices
    rhs = sum(W(d, t, 3) for d in divs)
    worst = max(worst, abs(lhs-rhs))
check(worst < 1e-10, "end to end", worst)
print(f"   max |difference| over 29 values of t (incl. t=0): {worst:.1e}")

# (7) f_3(t) and L(E_t, 2):  E_l(t) / (1 - a_l l^-2 + l^-3) - 1 = O(l^-5/2)
print("(7) E_l(t) * L_l(E_t,2) - 1, scaled by l^(5/2)  (bounded => f_3(t) = (abs. conv. product) / L(E_t,2))")
mx = 0
for l in [p for p in range(5, 400) if all(p % q for q in range(2, int(p**.5)+1))]:
    for t in [1, 2, 5, 7]:
        if t % l == 0: continue
        a = a_l(t, l)
        El = 1 - (a*l+1)/((l*l-1)*(l-1))
        mx = max(mx, abs(El/(1 - a/l**2 + 1/l**3) - 1)*l**2.5)
check(mx < 10, "L(E,2) comparison", mx)
print(f"   max over 5<=l<400, t in {{1,2,5,7}}: {mx:.3f}")

print("ALL OK" if ok else "FAILURES ABOVE")
