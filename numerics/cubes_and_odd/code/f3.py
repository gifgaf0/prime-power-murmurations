"""f_3(t) = prod_l E_l(t), computed fast and accurately.

E_l(t), exactly:
  l >= 5, l does not divide t: 1 - (a l + 1)/((l^2 - 1)(l - 1)),  a = a_l(E_t),  E_t: Y^2 = X^3 + 16 t^2
  l >= 5, l | t:               (1 - l^-2)^-1
  l = 2, 3:                    tables by t mod 2 and t mod 81 (from the definition, local.euler_factor)
Acceleration: for good l, E_l = rho_l / L_l(E_t, 2) with rho_l = 1 + O(l^-5/2), so
  f_3(t) = prod_{l in S} E_l L_l(E_t,2) * prod_{l not in S, l <= P} rho_l / L(E_t, 2),   S = {l | 6t},
with tail error O(P^-3/2). L_l at l in S comes from PARI's minimal model.
"""
import sys
from functools import lru_cache
import cypari2

sys.path.insert(0, '.')
from local import euler_factor

pari = cypari2.Pari()
pari.allocatemem(2 * 10 ** 9)
pari.default("realprecision", 30)

PRIMES = [int(p) for p in pari.primes(pari.primepi(20000))]


@lru_cache(None)
def E2(r): return euler_factor(r if r else 2, 2, 3, qmax=2 ** 17)[0]


@lru_cache(None)
def E3(r): return euler_factor(r if r else 81, 3, 3, qmax=3 ** 11)[0]


def E_local(t, l, a=None):
    if l == 2: return E2(t % 2)
    if l == 3: return E3(t % 81)
    if t % l == 0: return 1 / (1 - l ** -2)
    return 1 - (a * l + 1) / ((l * l - 1) * (l - 1))


def f3_direct(t, P):
    E = pari.ellinit([0, 0, 0, 0, 16 * t * t])
    val = 1.0
    for l in PRIMES:
        if l > P: break
        a = int(pari.ellap(E, l)) if (l > 3 and t % l) else None
        val *= E_local(t, l, a)
    return val


def f3(t, P=20000):
    if t == 0:
        return float(pari.zeta(2))                    # audit + Theorem 3: f_3(0) = zeta(2)
    E = pari.ellinit([0, 0, 0, 0, 16 * t * t])
    Em = pari.ellminimalmodel(E)
    cond = int(pari.ellglobalred(E)[0])
    S = {2, 3} | {int(p) for p in pari.factor(abs(t))[0]} if abs(t) > 1 else {2, 3}
    val = 1.0
    for l in S:
        a = int(pari.ellap(Em, l))
        Linv = 1 - a * l ** -2.0 if cond % l == 0 else 1 - a * l ** -2.0 + l ** -3.0
        val *= E_local(t, l, int(pari.ellap(E, l)) if l > 3 and t % l else None) / Linv
    for l in PRIMES:
        if l > P: break
        if l in S: continue
        a = int(pari.ellap(E, l))
        val *= E_local(t, l, a) / (1 - a * l ** -2.0 + l ** -3.0)
    return val / float(pari.lfun(Em, 2))


if __name__ == "__main__":
    print("t, f3 accelerated (P=20000), (P=5000), direct product to 20000")
    for t in [1, 2, 3, 5, 6, 7, 12, 30, 97]:
        print(t, f"{f3(t):.10f}", f"{f3(t, 5000):.10f}", f"{f3_direct(t, 20000):.6f}")
