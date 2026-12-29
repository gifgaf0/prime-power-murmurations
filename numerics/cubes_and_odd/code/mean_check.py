"""Prime mean of L(1, t^2 - 4p^3) (log-weighted) against f3(t)."""
import sys, math
sys.path.insert(0, '.')
from f3 import f3, pari
import numpy as np
ps = [int(p) for p in pari.primes([3000, 9000])]
w = np.array([math.log(p) for p in ps])
print(f"{len(ps)} primes in [3000, 9000]")
for t in [0, 1, 2, 3, 5, 6, 7, 12, 30]:
    L = np.array([math.pi * float(pari.qfbhclassno(4 * p**3 - t * t)) / math.sqrt(4 * p**3 - t * t) for p in ps])
    m = float((w * L).sum() / w.sum())
    se = float(np.sqrt((w**2 * (L - m)**2).sum()) / w.sum())
    ft = f3(t, 5000)
    print(f"t={t:3d}: mean {m:.4f} +- {se:.4f}   f3(t) {ft:.4f}   z = {(m - ft)/se:+.2f}", flush=True)
