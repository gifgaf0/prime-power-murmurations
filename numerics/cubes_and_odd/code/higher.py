import sys; sys.path.insert(0, '.')
from twisted import *
from local import euler_factor
from math import gcd
# (a) level l^2: twisted Kloosterman weight should vanish (E_l depends on t mod l only)
for l in [7, 13]:
    c = l * l
    units = [a for a in range(1, c) if gcd(a, c) == 1]
    S = {m: kloosterman(m, 1, c) for m in range(c)}
    mx = max(abs(sum(S[pow(a, 3, c) * pow(u, 2, c) % c] for a in units)) / len(units) for u in units[:20])
    print(f"(a) l={l}: max |B_2(u)| at c=l^2 over 20 units u = {mx:.1e}")
# (b) level 0: Haar mean of E_l should be the c = 1 term, 1
for l in [7, 13]:
    units = range(1, l)
    Eu = [euler_factor(t, l, 3, qmax=200000)[0] for t in units]
    E0 = euler_factor(l, l, 3, qmax=l ** 4)[0]
    print(f"(b) l={l}: mean of E_l = {(sum(Eu) + E0) / l:.12f}")
