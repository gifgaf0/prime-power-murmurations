import sys; sys.path.insert(0, '.')
from local import *

print("1. nu^(3)_t(l) vs CM-curve formula (l - 2 - a_l)/(l - 1), E_t: Y^2 = X^3 + 16 t^2")
worst = 0
for l in [5, 7, 11, 13, 17, 19, 31, 37, 43]:
    for t in range(1, 2 * l):
        if t % l == 0: continue
        a = int(pari.ellap(pari.ellinit([0, 0, 0, 0, 16 * t * t]), l))
        worst = max(worst, abs(nu(t, l, 3) - (l - 2 - a) / (l - 1)))
print("   max deviation over 9 primes, all t:", worst)

print("\n2. Does E_l(t) depend on t only through v_l(t)?  (squares: yes)")
for l in [5, 11, 7, 13]:
    vals = sorted({round(euler_factor(t, l, 3, qmax=30000)[0], 9) for t in range(1, l)})
    print(f"   l={l:2d} (l mod 3 = {l%3}): distinct E_l(t) over units t: {vals}")
for l in [2, 3]:
    print(f"   l={l}: E_l(t) for t=1..9:", [round(euler_factor(t, l, 3, qmax=60000)[0], 6) for t in range(1, 10)])

print("\n3. A3(l) vs Gauss sums: (1 + g(chi)^2 + g(chibar)^2)/(l - 1) for l = 1 mod 3, 1/(l-1) for l = 2 mod 3")
for l in [5, 11, 17, 7, 13, 19, 31, 37]:
    a3 = A(l, 3)
    if l % 3 == 2:
        pred = 1 / (l - 1)
    else:
        g0 = int(pari.znprimroot(l).lift())
        ind = {pow(g0, k, l): k for k in range(l - 1)}
        w = cmath.exp(2j * math.pi / 3)
        g = sum(w ** (ind[x] % 3) * cmath.exp(2j * math.pi * x / l) for x in range(1, l))
        pred = (1 + g * g + g.conjugate() ** 2) / (l - 1)
    print(f"   l={l:2d}: A3 = {a3.real:+.6f}{a3.imag:+.1e}i   pred = {pred.real:+.6f}")

print("\n4. Lemma 8(b) form with Ramanujan sums, j = 3:  E_l(t) vs sum_n G3(l^n) c_{l^n}(t)")
for l in [5, 7, 13]:
    for t in [1, 2, 3, l]:
        E = euler_factor(t, l, 3, qmax=30000)[0]
        D = dual_side(t, l, 3, 3)
        print(f"   l={l:2d} t={t:2d}: trace side {E:.8f}   Ramanujan side {D:.8f}   diff {E-D:+.1e}")
