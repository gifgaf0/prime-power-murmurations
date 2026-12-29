"""Checks for the staged section "Structure of the Euler factors" (plain Python, seconds).

1. Doubling:   a_l(C_2m, t) = a_l(C_m, t) + a_l(D_m, t),  D_m : W^2 = Z (t^2 - 4 Z^m),  m <= 8.
2. gcd collapse: a_l(C_j, t) = a_l(C_gcd(j, l-1), t),  2 <= j <= 16.
3. Mobius-inverted traces vanish when d does not divide l - 1  (d | j, d >= 3, j <= 16).
4. j = 4: a_l(C_4, t) = (2t/l) a_l(y^2 = x^3 - x)  for l not dividing 2t, l < 120.
5. j = 6: both factors y^2 = x^3 + 16t^2 and y^2 = x^3 - 4t^4 depend on t only modulo cubes.
6. H_4^good(t) = prod_{l odd, l nmid t, l < 4000} E_l(t) (1 - a/l^2 + 1/l^3)^{-1} (1 - chi/l^2)^{-1}.
Here C_j : Y^2 = t^2 - 4X^j, and a_l = l + 1 - #(smooth projective model)(F_l), with 1 point at
infinity for odd degree and 1 + chi_{-4}(l) for even degree (leading coefficient -4).
"""
import math

def isprime(n): return n > 1 and all(n % q for q in range(2, int(n ** .5) + 1))
def leg(a, p):
    a %= p
    return 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)
def mob(n):
    r, m = 1, n
    for q in range(2, n + 1):
        if m % q == 0:
            m //= q
            if m % q == 0: return 0
            r = -r
    return r
def a_poly(f, deg, p):
    inf = 1 if deg % 2 else 1 + leg(-1, p)   # leading coefficient -4 in every case used here
    return p + 1 - sum(1 + leg(f(x), p) for x in range(p)) - inf
def aC(j, t, p): return a_poly(lambda X: t * t - 4 * pow(X, j, p), j, p)
def aD(m, t, p): return a_poly(lambda Z: Z * (t * t - 4 * pow(Z, m, p)), m + 1, p)

ok = True
P70 = [p for p in range(3, 70) if isprime(p)]
f1 = n1 = 0
for m in range(1, 9):
    for p in P70:
        if (2 * m) % p == 0: continue
        for t in range(1, p):
            n1 += 1; f1 += aC(2 * m, t, p) != aC(m, t, p) + aD(m, t, p)
print(f"1. doubling: {n1} cases, {f1} failures"); ok &= f1 == 0

f2 = f3 = n2 = 0
for j in range(2, 17):
    for p in P70:
        if (2 * j) % p == 0: continue
        for t in range(1, p):
            n2 += 1
            f2 += aC(j, t, p) != aC(math.gcd(j, p - 1), t, p)
            for d in [d for d in range(3, j + 1) if j % d == 0 and (p - 1) % d]:
                f3 += sum(mob(d // e) * aC(e, t, p) for e in range(1, d + 1) if d % e == 0) != 0
print(f"2. gcd collapse: {n2} cases, {f2} failures"); ok &= f2 == 0
print(f"3. Mobius-inverted traces: {f3} failures"); ok &= f3 == 0

P120 = [p for p in range(3, 120) if isprime(p)]
f4 = f5 = n4 = 0
for p in P120:
    a32 = -sum(leg(x ** 3 - x, p) for x in range(p))
    cubes = {pow(c, 3, p) for c in range(1, p)}
    for t in range(1, p):
        n4 += 1
        f4 += aC(4, t, p) != leg(2 * t, p) * a32
        for s in range(1, p):
            if (t * pow(s, -1, p)) % p in cubes:
                f5 += -sum(leg(x**3 + 16*t*t, p) for x in range(p)) != -sum(leg(x**3 + 16*s*s, p) for x in range(p))
                f5 += -sum(leg(x**3 - 4*t**4, p) for x in range(p)) != -sum(leg(x**3 - 4*s**4, p) for x in range(p))
print(f"4. j = 4 twist of y^2 = x^3 - x: {n4} pairs, {f4} failures"); ok &= f4 == 0
print(f"5. j = 6 factors depend on t mod cubes: {f5} failures"); ok &= f5 == 0

P = [p for p in range(3, 4000) if isprime(p)]
a32 = {p: -sum(leg(x ** 3 - x, p) for x in range(p)) for p in P}
for t in [1, 2, 3, 5, 6, 30, 210]:
    H = bad = 1.0
    for p in P:
        c = leg(-1, p)
        if t % p == 0:
            bad *= 1 + (1 + c * p) / (p * p - 1)
            continue
        a = leg(2 * t, p) * a32[p]
        H *= (1 - (a * p + c * p + 1) / ((p * p - 1) * (p - 1))) / ((1 - a / p**2 + 1 / p**3) * (1 - c / p**2))
    print(f"6. t = {t:3d}: H_4^good = {H:.4f}; product of factors at odd l | t = {bad:.4f}")
print("all structure checks passed" if ok else "SOME CHECK FAILED")
