import sys; sys.path.insert(0, '.')
from local import *
# Validate against the paper: j = 2, Lemma 6 values and Lemma 8(b) duality
print("j=2: l, t, E_l(t) trace side, dual (Ramanujan) side, diff")
worst = 0
for l in [2, 3, 5, 7, 11, 13]:
    nmax = 3 if l == 13 else (4 if l > 3 else 6)   # 13^4: 28561^2 Kloosterman terms, too slow in pure Python
    for t in [1, 2, 3, 4, 5, 6, 8, 12, 25, 49]:
        E, st, _ = euler_factor(t, l, 2)
        D = dual_side(t, l, 2, nmax)
        worst = max(worst, abs(E - D))
        if t in (1, 2, 4, l):
            print(l, t, round(E, 10), round(D, 10), f"{E-D:.1e}", "stable" if st else "UNSTABLE")
print("worst |E - dual| over all:", worst)
print("A2 checks: A2(5)", A(5,2), "pred", (1+1*5)/4, " A2(7)", A(7,2), "pred", (1-7)/6, " A2(4)", A(4,2), " A2(9)", A(9,2))
