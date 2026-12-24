"""Supplementary checks for the even-powers paper (Section 8, items 2, 4, 7).

1. Odd top levels: B^(j)(l^n; .) with n = v_l(j)+1 is not identically zero, and B^(3)(27; .) = 0.
2. Proposition 3.6: #{Y^2 = t^2 - 4X^4} = #{y^2 = x^3 - 4t^2 x} - chi_{-4}(l), and
   #{y^2 = x^3 + 16t^2 x} = #{y^2 = x^3 - 4t^2 x}, for odd primes l <= 53, 1 <= t < l;
   the birational map u = (t+Y)/X^2, x = 2tu, y = 2tX(u^2+4) in exact rational arithmetic.
3. The chi^2-coefficient identity of Lemma 6.2 and g(chi)^2 + g(chi eps)^2 = 2 g(chi^2) S
   at l = 13, 17, 29, 41, 97.
"""
import cmath, math, random
from fractions import Fraction as Fr

def units(c): return [x for x in range(1, c) if math.gcd(x, c) == 1]

def vval(l, j):
    v = 0
    while j % l == 0: j //= l; v += 1
    return v

def Btable(j, c):
    U = units(c); inv = {x: pow(x, -1, c) for x in U}
    S = [sum(cmath.exp(2j * math.pi * ((m * x + inv[x]) % c) / c) for x in U).real for m in range(c)]
    return {u: sum(S[(u * u * pow(b, j, c)) % c] for b in U) / len(U) for u in U}

ok = True
print("1. odd top levels")
for (j, l) in [(9, 3), (18, 3), (27, 3), (6, 3), (25, 5), (10, 5), (49, 7)]:
    n = vval(l, j) + 1; c = l ** n
    B = Btable(j, c); ss = sum(v * v for v in B.values())
    print(f"  j={j:2d} l={l} level {c:3d}: sum_u B^2 = {ss:.4f}")
    ok &= ss > 1e-6
B3 = Btable(3, 27); m3 = max(abs(v) for v in B3.values())
print(f"  max |B^(3)(27;u)| = {m3:.2e}"); ok &= m3 < 1e-9

print("2. Proposition 3.6")
def leg(a, p):
    a %= p
    return 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)
nfail = npairs = 0
for p in [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]:
    sq = [0] * p
    for y in range(p): sq[y * y % p] += 1
    for t in range(1, p):
        Q = sum(sq[(t * t - 4 * X ** 4) % p] for X in range(p))
        Em = sum(sq[(x ** 3 - 4 * t * t * x) % p] for x in range(p))
        Ep = sum(sq[(x ** 3 + 16 * t * t * x) % p] for x in range(p))
        npairs += 1
        if Q != Em - leg(-1, p) or Em != Ep: nfail += 1
print(f"  {npairs} pairs (l, t), {nfail} failures"); ok &= nfail == 0
random.seed(1); rat_ok = True
for _ in range(500):
    t = Fr(random.randint(1, 60), random.randint(1, 9)); u = Fr(random.randint(-80, 80), random.randint(1, 9))
    # X itself is X2^(1/2); test the identities in X2 = X^2 (y^2 = 4 t^2 X^2 (u^2+4)^2)
    X2 = 2 * t * u / (u * u + 4); Y = u * X2 - t
    x = 2 * t * u; y2 = 4 * t * t * X2 * (u * u + 4) ** 2
    rat_ok &= (Y * Y == t * t - 4 * X2 ** 2) and (y2 == x ** 3 + 16 * t * t * x) and ((t + Y) / X2 == u if X2 else True)
print(f"  birational map, 500 random rational points: {rat_ok}"); ok &= rat_ok

print("3. Lemma 6.2")
def prim_root(p):
    fs = {q for q in range(2, p) if (p - 1) % q == 0 and all(q % r for r in range(2, q))}
    return next(g for g in range(2, p) if all(pow(g, (p - 1) // q, p) != 1 for q in fs))
for (p, o) in [(13, 4), (17, 8), (17, 16), (29, 4), (41, 8), (97, 32), (13, 3), (37, 9)]:
    g = prim_root(p); L = {pow(g, k, p): k for k in range(p - 1)}
    chi = lambda x, e=1: 0 if x % p == 0 else cmath.exp(2j * math.pi * e * L[x % p] / o)
    eps = lambda x: 0 if x % p == 0 else (1 if L[x % p] % 2 == 0 else -1)
    psi = lambda x: cmath.exp(2j * math.pi * x / p)
    gs = lambda f: sum(f(x) * psi(x) for x in range(1, p))
    inv = {x: pow(x, -1, p) for x in range(1, p)}
    S = lambda m: sum(psi(m * x + inv[x]) for x in range(1, p))
    err = 0
    for jj in [1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 32]:
        lhs = sum(chi(u) ** 2 * sum(S(u * u * pow(b, jj, p)) for b in range(1, p)) for u in range(1, p))
        A = gs(chi) ** 2 if abs(chi(g) ** jj - 1) < 1e-9 else 0
        ce = lambda x: chi(x) * eps(x)
        Bv = gs(ce) ** 2 if abs((chi(g) * eps(g)) ** jj - 1) < 1e-9 else 0
        err = max(err, abs(lhs - (p - 1) * (A + Bv)))
    T = [x for x in range(p) if (x * (1 - x)) % p and eps(x * (1 - x)) == 1]
    Ssum = sum(chi(x * (1 - x)) for x in T)
    perr = abs(gs(chi) ** 2 + gs(lambda x: chi(x) * eps(x)) ** 2 - 2 * gs(lambda x: chi(x, 2)) * Ssum)
    print(f"  l={p:3d} ord chi={o:2d}: coefficient error {err:.1e}, pair error {perr:.1e}, #T={len(T)}")
    ok &= err < 1e-6 and perr < 1e-9
print("all extra checks passed" if ok else "SOME CHECK FAILED")
