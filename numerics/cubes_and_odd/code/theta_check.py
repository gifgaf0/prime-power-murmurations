"""Reproduce one logged row at theta = 0.9, then run inside the stated range (theta = 0.95 > 11/12)."""
import sys, time
sys.path.insert(0, sys.argv[1])
from analytic_check import statistic

for K, th in [(10 ** 5, 0.9), (10 ** 5, 0.95), (10 ** 6, 0.95), (3 * 10 ** 6, 0.95)]:
    t0 = time.time()
    n, Mv, Av, se, mt, kappa = statistic(K, theta=th)
    print(f"K={K:>8} theta={th}: primes {n:>3}  M3 {Mv:+.4f}  A3 {Av:+.4f}  M-A {Mv-Av:+.4f} +- {se:.4f}"
          f"  main {mt:+.5f}  A-main {Av-mt:+.4f}  kappa {kappa:.3f}  [{time.time()-t0:.0f}s]", flush=True)
