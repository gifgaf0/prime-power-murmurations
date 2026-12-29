"""Closed form of the 3-adic weight: B(9;u) = 3 cos(4 pi u / 9) for every unit u mod 9 (j = 3).
Also checks the two steps of the proof: S(m,1;9) = 0 for m = 2 mod 3, and S(u^2,1;9) = 6 cos(4 pi u/9)."""
import cmath, math
from math import gcd
e = lambda x: cmath.exp(2j * math.pi * x)
U = [a for a in range(9) if gcd(a, 9) == 1]
S = lambda m: sum(e((m * a + pow(a, -1, 9)) / 9) for a in U)
w1 = max(abs(S(m)) for m in U if m % 3 == 2)
w2 = max(abs(S(u * u) - 6 * math.cos(4 * math.pi * u / 9)) for u in U)
w3 = 0.0
print(" u   B(9;u) direct      3cos(4 pi u/9)")
for u in U:
    B = sum(S(u * u * pow(b, 3, 9)) for b in U) / 6
    c = 3 * math.cos(4 * math.pi * u / 9)
    w3 = max(w3, abs(B - c))
    print(f" {u}   {B.real:+.12f}   {c:+.12f}")
print(f"max |S(m,1;9)|, m = 2 mod 3: {w1:.1e}")
print(f"max |S(u^2,1;9) - 6cos(4 pi u/9)|: {w2:.1e}")
print(f"max |B(9;u) - 3cos(4 pi u/9)|: {w3:.1e}")
