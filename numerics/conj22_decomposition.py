#!/usr/bin/env python3
"""conj22_decomposition.py -- splits K*R_{m=2}/(M_C sqrt C) into the three parts of Step 3 of the
proof of Theorem 1 (non-oscillating, t = 0, |t| >= 1), E = [1,2], H = floor(K^0.9), C = ((K-1)/4pi)^2.
Reuses the definitions of conj22_and_trace_checks.py (run from the same folder)."""
import math
src = open("conj22_and_trace_checks.py").read()
exec(src[:src.index("t0 = time.time()")])
exec(src[src.index("def window("):src.index("# self-test of the window sum")])
print("K  delta  primes  non-osc  t=0  |t|>=1  total")
for K in [2000, 5000, 10000, 20000]:
    H = int(K ** 0.9); C = ((K - 1) / (4 * math.pi)) ** 2
    Ps = [int(p) for p in pari.primes([math.floor(math.sqrt(C)) - 1, math.ceil(math.sqrt(2 * C)) + 1]) if C <= int(p) ** 2 <= 2 * C]
    for dl in (0, 1):
        ks = window(K, H, dl); MC = sum(dimS(int(k)) for k in ks); den = MC * math.sqrt(C) / K
        acc = dict(ident=0., hyp=0., t0=0., ell=0.)
        for P in Ps:
            v, pc = TC(P * P, ks)
            for key in acc: acc[key] += math.log(P) * pc[key]
        r = {k: v / den for k, v in acc.items()}
        print("%6d %d %3d  %.4f  %.4f  %.4f  %.4f" % (K, dl, len(Ps), r['ident'] + r['hyp'], r['t0'], r['ell'], sum(r.values())))
print("PNT prediction: non-osc 12*int_1^sqrt2 (pi/(3u)-1/2) du = %.4f ; t=0 +-3(sqrt2-1) = %.4f" % (
      12 * ((math.pi / 3) * math.log(math.sqrt(2)) - (math.sqrt(2) - 1) / 2), 3 * (math.sqrt(2) - 1)))
