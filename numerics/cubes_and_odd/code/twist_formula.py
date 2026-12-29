"""Proposition (the twist is genuine), j = 3, checked from the definition of B.

For l = 2 mod 3: B(l;u) = 1/(l-1) for every unit u.
For l = 1 mod 3: B(l;u) = (1 + 2 Re(chi(u) g(chi)^2)) / (l-1), chi a cubic character, g its Gauss sum,
and B(l;.) is not constant in u.
B(l;u) = phi(l)^-1 sum_{b unit} S(u^2 b^3, 1; l) is computed directly with Kloosterman sums.
"""
import cmath, math


def e(x):
    return cmath.exp(2j * math.pi * x)


def kloost(m, l):
    return sum(e((m * a + pow(a, -1, l)) / l) for a in range(1, l))


def B(l, u, S):
    return sum(S[u * u * pow(b, 3, l) % l] for b in range(1, l)) / (l - 1)


def generator(l):
    qs = [q for q in range(2, l) if (l - 1) % q == 0 and all(q % d for d in range(2, q))]
    return next(g for g in range(2, l) if all(pow(g, (l - 1) // q, l) != 1 for q in qs))


primes = [l for l in range(5, 68) if all(l % d for d in range(2, l))]
worst_formula, worst_const = 0.0, 0.0
print(" l  l mod 3   max |B - formula|   spread of B over units u")
for l in primes:
    S = {m: kloost(m, l) for m in range(l)}
    vals = {u: B(l, u, S) for u in range(1, l)}
    if l % 3 == 2:
        err = max(abs(v - 1 / (l - 1)) for v in vals.values())
        worst_const = max(worst_const, err)
    else:
        g = generator(l)
        dlog = {pow(g, k, l): k for k in range(l - 1)}
        chi = lambda x: e(dlog[x % l] / 3)
        gs = sum(chi(x) * e(x / l) for x in range(1, l))
        err = max(abs(v - (1 + 2 * (chi(u) * gs * gs).real) / (l - 1)) for u, v in vals.items())
        worst_formula = max(worst_formula, err)
    spread = max(v.real for v in vals.values()) - min(v.real for v in vals.values())
    print(f"{l:2d}  {l % 3}        {err:.1e}             {spread:.4f}" + ("   (constant)" if spread < 1e-9 else ""))
print(f"max error, Gauss-sum formula (l = 1 mod 3, l <= 67): {worst_formula:.1e}")
print(f"max error, B = 1/(l-1)      (l = 2 mod 3, l <= 67): {worst_const:.1e}")
