"""Absolute check of the level-l coefficient: w(u) = D(u) + Ebar0/l  vs  pred * B_2(u).
Ebar0 = Haar average of E_l over l Z_l = sum_v (1-1/l) l^-(v-1) avg_s E_l(l^v s)."""
import sys; sys.path.insert(0, '.')
from twisted import *
from local import euler_factor

for l, vmax in [(7, 3), (13, 2), (19, 2)]:
    units = list(range(1, l))
    per_v = []
    for v in range(1, vmax + 1):
        qmax = l ** (2 * v + 2)
        vals = [euler_factor(l ** v * s, l, 3, qmax=qmax) for s in units]
        per_v.append((sum(x[0] for x in vals) / len(vals), all(x[1] for x in vals)))
    Ebar0 = sum((1 - 1 / l) * l ** -(v - 1) * per_v[v - 1][0] for v in range(1, vmax + 1))
    Ebar0 += l ** -vmax * per_v[-1][0]          # tail: assume v > vmax behaves like vmax
    E = {t: euler_factor(t, l, 3, qmax=200000)[0] for t in units}
    S = {m: kloosterman(m, 1, l) for m in range(l)}
    pred = l ** -2 / (1 - l ** -2)
    worst = 0
    for u in units:
        D = sum(E[t] * e(-u * t / l) for t in units).real / l
        B = sum(S[pow(a, 3, l) * pow(u, 2, l) % l] for a in units).real / (l - 1)
        worst = max(worst, abs(D + Ebar0 / l - pred * B))
    print(f"l={l}: E(l^v s) by v = {[round(x[0], 9) for x in per_v]} stable={[x[1] for x in per_v]}"
          f"  max |w(u) - pred*B2(u)| = {worst:.2e}  (scale of w ~ {pred*1.6:.1e})")
