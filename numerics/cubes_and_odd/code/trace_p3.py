"""Eichler-Selberg (Zagier's form, level 1) for n = p^3 vs PARI's trace form."""
import cypari2, math
pari = cypari2.Pari()

def P(k, t, n):          # (rho^(k-1) - rhobar^(k-1)) / (rho - rhobar), rho + rhobar = t, rho*rhobar = n
    a, b = 1, t          # P_1 = 1, P_2 = t, P_{m+1} = t P_m - n P_{m-1}
    if k - 1 == 1: return a
    for _ in range(k - 3):
        a, b = b, t * b - n * a
    return b

def H(m): return pari.qfbhclassno(m) if m > 0 else pari('-1/12')

def trace(k, n):
    s = 0
    t = 0
    while t * t <= 4 * n:
        term = H(4 * n - t * t) * P(k, t, n)
        s += term if t == 0 else 2 * term
        t += 1
    divs = [d for d in range(1, n + 1) if n % d == 0]
    s2 = sum(min(d, n // d) ** (k - 1) for d in divs)
    return -s / 2 - pari(s2) / 2

worst = 0
for k in range(12, 44, 2):
    tf = pari.mftraceform([1, k])
    for p in [2, 3, 5, 7]:
        n = p ** 3
        ref = pari.mfcoef(tf, n)
        mine = trace(k, n)
        worst = max(worst, abs(float(mine - ref)))
    # also: no t with t^2 = 4 p^3
print("max |Tr(T_{p^3}) formula - PARI| over k = 12..42, p = 2, 3, 5, 7:", worst)
print("t^2 = 4p^3 has no solution since p^3 is not a square: no H(0) term")
