#!/usr/bin/env python3
"""verify_even_j.py -- numerical audit of the even-exponent blueprint (j = 2m >= 4) for
murmurations of Hecke eigenvalues at prime powers in the level-one weight aspect.

Notation as in murmurations_odd_powers.tex, Section 2:
  N_q(D) = #{x mod 2q : x^2 = D mod 4q},  nu_t(q) = phi(q)^-1 sum_b N_q(t^2 - 4 b^j),
  delta_t(n) = sum_{q|n} lambda(n/q) nu_t(q),  E_l(t) = sum_n delta_t(l^n) l^-n,
  B^(j)(c;u) = phi(c)^-1 sum_b S(u^2 b^j, 1; c),  R_c(t) = sum_u B(c;u) e(ut/c),
  W(c,t) = Gt(c) R_c(t),  Gt(c) = c^-2 prod_{l|c} (1-l^-2)^-1,  T_j(c;m) = B(c;m) c^2 Gt(c)/zeta(2).

Every quantity under test is computed from its definition (Kloosterman sums, N_q counts, brute
point counts, PARI trace forms and class numbers) and compared with the blueprint's formula.
Exceptions, stated where they occur:
  * Part 5 builds f_j(t) = prod_l E_l(t) for l <= 2e6 from the curve formula of Part 4, with
    a_l(t) from PARI ellap on the Jacobian (validated in Part 4 against hyperellcharpoly and brute
    counts); E_l for l | 2j comes from the definition; f_j(0) is set to pi/4 (Part 1).
  * Part 5's point masses use B(l;u) computed by FFT from the definition, validated at small l.

Requires numpy, cypari2.  Usage: python verify_even_j.py  (about 10 minutes).
"""
import math, cmath, time
from math import gcd
from fractions import Fraction
import numpy as np
import cypari2

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)
ZETA2 = math.pi ** 2 / 6
T0 = time.time()
FAIL = []


def log(*a):
    print(*a, flush=True)


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        log("   ** FAIL:", msg)


def is_prime(n):
    return n > 1 and all(n % p for p in range(2, int(n ** .5) + 1))


def units(c):
    return [a for a in range(1, c) if gcd(a, c) == 1] if c > 1 else [0]


def vp(p, n):
    v = 0
    while n % p == 0:
        n //= p; v += 1
    return v


def chi4(n):
    return 0 if n % 2 == 0 else (1 if n % 4 == 1 else -1)


def chi8(n):
    return 0 if n % 2 == 0 else (1 if n % 8 in (1, 7) else -1)


def liouville(n):
    return (-1) ** sum(k for k in factor_small(n).values())


def factor_small(n):
    f, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1; n //= p
        p += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def powmod_vec(base, e, m):
    base = np.asarray(base, dtype=np.int64) % m
    res = np.ones_like(base)
    while e:
        if e & 1:
            res = (res * base) % m
        base = (base * base) % m
        e >>= 1
    return res


def sBound(l, j):
    """Last possibly nonzero level (LevelsGen.lean): 1 if l does not divide j; v_l(j)+1 for odd l | j;
    v_2(j)+2 for l = 2 | j."""
    if j % l:
        return 1
    return vp(l, j) + (2 if l == 2 else 1)


# ---------------------------------------------------------------- definitions
def Nq(D, q):
    x = np.arange(2 * q, dtype=np.int64)
    return int(((x * x - D) % (4 * q) == 0).sum())


def kloost_table(c):
    U = np.array(units(c))
    inv = np.array([pow(int(a), -1, c) for a in U]) if c > 1 else np.array([0])
    m = np.arange(c)[:, None]
    return np.exp(2j * np.pi * ((m * U[None, :] + inv[None, :]) % c) / c).sum(axis=1)


def B_def(j, c):
    """B^(j)(c;u) for every unit u, as a dict."""
    S = kloost_table(c)
    U = units(c)
    bj = [pow(b, j, c) for b in U]
    return {u: sum(S[(u * u * x) % c] for x in bj) / len(U) for u in U}


def nu_def(j, t, q):
    U = np.array(units(q), dtype=np.int64)
    x = np.arange(2 * q, dtype=np.int64)
    cnt = np.bincount((x * x) % (4 * q), minlength=4 * q)
    D = (t * t - 4 * np.array([pow(int(b), j, 4 * q) for b in U], dtype=np.int64)) % (4 * q)
    return cnt[D].sum() / len(U)


def E_def(j, t, l, depth=None):
    depth = depth or sBound(l, j) + 1
    nus = [1.0] + [nu_def(j, t, l ** i) for i in range(1, depth + 1)]
    assert abs(nus[-1] - nus[-2]) < 1e-12, ("levels not stable", j, t, l, nus)
    s = sum(nus[i] * l ** -i for i in range(depth + 1)) + nus[-1] * l ** -(depth + 1) / (1 - 1 / l)
    return s / (1 + 1 / l)


def Gt(c):
    return c ** -2.0 * np.prod([1 / (1 - p ** -2.0) for p in factor_small(c)]) if c > 1 else 1.0


def R_def(j, c, t, Bc=None):
    Bc = Bc or B_def(j, c)
    return sum(v * cmath.exp(2j * math.pi * u * t / c) for u, v in Bc.items())


# ================================================================ Part 1
log("=" * 78, "\nPART 1  Universal t = 0 invariance for even j")
bad = [(j, q) for j in (2, 4, 6, 8, 10, 12) for q in range(1, 201) if abs(nu_def(j, 0, q) - Nq(-4, q)) > 1e-12]
log(f"nu_0^(j)(q) = N_q(-4) for j in {{2,4,6,8,10,12}}, q = 1..200: failures {bad}")
check(not bad, "nu_0 = N_q(-4)")
nu4 = {q: nu_def(4, 0, q) for q in range(1, 401)}
dbad = [n for n in range(1, 401)
        if abs(sum(liouville(n // q) * nu4[q] for q in range(1, n + 1) if n % q == 0) - chi4(n)) > 1e-12]
log(f"delta_0^(4)(n) [from nu_def] = chi_-4(n) for n = 1..400: failures {dbad}")
check(not dbad, "delta_0 = chi_-4")
Rbad = []
for c in range(1, 121):
    r2 = sum(B_def(2, c).values())
    for j in (4, 6, 8, 12):
        if abs(sum(B_def(j, c).values()) - r2) > 1e-9:
            Rbad.append((j, c))
log(f"R_c^(j)(0) = R_c^(2)(0) for j in {{4,6,8,12}}, c = 1..120: failures {Rbad}")
check(not Rbad, "R_c(0) invariance")
for M in (10, 100, 1000, 10000, 100000):
    n = np.arange(1, 60 * M + 1)
    ch = np.where(n % 2 == 0, 0, np.where(n % 4 == 1, 1, -1))
    FM = (ch / n * np.exp(-n / M)).sum()
    log(f"   M = {M:>6}: F_M(0) - pi/4 = {FM - math.pi / 4:+.3e},  M (F_M(0) - pi/4) = {M * (FM - math.pi / 4):+.4f}")
# ordered sum of W(c, 0): W(l, 0) for odd l checked against the definition, 2-adic part from the definition
wl = {l: R_def(2, l, 0).real * Gt(l) for l in range(3, 62) if is_prime(l)}
werr = max(abs(wl[l] - (1 + chi4(l) * l) / (l * l - 1)) for l in wl)
log(f"W(l,0) = (1 + chi_-4(l) l)/(l^2 - 1) for odd l <= 61 [definition]: max err {werr:.1e}")
check(werr < 1e-12, "W(l,0)")
W2 = {2 ** n: R_def(2, 2 ** n, 0).real * Gt(2 ** n) for n in (1, 2, 3, 4)}
W2_4 = {2 ** n: R_def(4, 2 ** n, 0).real * Gt(2 ** n) for n in (1, 2, 3, 4, 5)}
log(f"W^(2)(2^n,0), n=1..4: {[round(v, 12) for v in W2.values()]};  W^(4)(2^n,0), n=1..5: "
    f"{[round(v, 12) for v in W2_4.values()]}")
CM = 10 ** 6
spf = np.zeros(CM + 1, dtype=np.int64)
for p in range(2, CM + 1):
    if spf[p] == 0:
        spf[p::p][spf[p::p] == 0] = p
Wc = np.zeros(CM + 1); Wc[1] = 1.0
for c in range(2, CM + 1):
    p = int(spf[c]); q = 1; m = c
    while m % p == 0:
        m //= p; q *= p
    if p == 2:
        loc = W2.get(q, 0.0)
    else:
        loc = (1 + chi4(p) * p) / (p * p - 1) if q == p else 0.0
    Wc[c] = Wc[m] * loc
cs = np.cumsum(Wc)
log("ordered sums sum_{c<=C} W^(2)(c,0) - pi/4: " +
    ", ".join(f"C=1e{k}: {cs[10 ** k] - math.pi / 4:+.2e}" for k in (2, 3, 4, 5, 6)) +
    f";  sum_c |W(c,0)| up to 1e6 = {np.abs(Wc).sum():.2f} (grows like log C)")

# ================================================================ Part 2
log("=" * 78, "\nPART 2  Stopping of levels and exact local evaluations")
tab = []
for j in range(1, 25):
    row = []
    for l in (2, 3, 5, 7):
        s = sBound(l, j)
        top = max(abs(v) for v in B_def(j, l ** s).values())
        nxt = max(abs(v) for v in B_def(j, l ** (s + 1)).values())
        check(nxt < 1e-9, f"B^({j})({l}^{s + 1}) = 0")
        if l > 2:
            check(top > 1e-3, f"B^({j})({l}^{s}) != 0")
        row.append(f"{l}^{s}:{top:5.2f}/{nxt:.0e}")
    tab.append(f"   j={j:2d}  " + "  ".join(row))
log("max|B(l^s)| / max|B(l^(s+1))| at the last level s = sBound(l,j) (LevelsGen.lean) and the next:")
log("\n".join(tab))
log("=> the vanishing bound l^(sBound+1) = 0 holds in every case; at odd l the top level l^(v_l(j)+1) is "
    "always nonzero (sharp), but at l = 2 the level 2^(v_2(j)+2) VANISHES when v_2(j) = 1 or 3 (j = 2, 6, ..., 8, 24).")
top2 = {}
for j in (1, 2, 6, 4, 12, 8, 24, 16, 48, 32, 64):
    mx = [max(abs(v) for v in B_def(j, 2 ** n).values()) for n in range(1, 10)]
    top2[j] = (vp(2, j), max(n for n in range(1, 10) if mx[n - 1] > 1e-9))
log("2-adic top nonzero level 2^n by v_2(j), j: (v_2, n): " + str(top2))
log("   => top level: v_2 = 0 -> 2, 1 -> 4, 2 -> 16, 3 -> 16, 4 -> 64, 5 -> 128, 6 -> 256 "
    "(sharp bound v_2+2 fails exactly at v_2 = 1, 3 here)")
same48 = max(abs(B_def(4, 2 ** n)[u] - B_def(8, 2 ** n)[u]) for n in range(1, 10) for u in units(2 ** n))
d48 = {l: max(abs(B_def(4, l)[u] - B_def(8, l)[u]) for u in range(1, l)) for l in (17, 41, 89, 97)}
log(f"j = 4 vs 8: B^(4)(2^n;.) = B^(8)(2^n;.) for n <= 9 (max diff {same48:.1e}); they differ at primes "
    f"l = 1 mod 8: max|B^(4)(l;.) - B^(8)(l;.)| = {d48}")
b4 = {j: sorted(set(round(v.real, 12) for v in B_def(j, 4).values())) for j in range(1, 13)}
log(f"B^(j)(4;u) values, j = 1..12: {b4}")
check(all(b4[j] == ([-2.0] if j % 2 == 0 else [0.0]) for j in b4), "B(4) = -2 / 0")
e16 = {}
for j in range(1, 25):
    B16 = B_def(j, 16)
    ref = (4 * math.sqrt(2) if j % 4 == 0 else 0.0)
    e16[j] = max(abs(B16[u] - ref * chi8(u)) for u in B16)
log(f"B^(j)(16;u) vs 4 sqrt2 chi_8(u) [4|j] or 0 [else], j = 1..24: max err {max(e16.values()):.1e}")
check(max(e16.values()) < 1e-9, "B(16)")
for l in (3, 5, 7):
    Bl, B2l = B_def(l, l * l), B_def(2 * l, l * l)
    err = max(abs(B2l[u] - 2 * Bl[u]) for u in Bl)
    s2 = sum(abs(v) ** 2 for v in B2l.values())
    log(f"l={l}: max|B^(2l)(l^2;u) - 2 B^(l)(l^2;u)| = {err:.1e};  sum_u B^(2l)(l^2;u)^2 = {s2:.6f} "
        f"(4 l^3 = {4 * l ** 3});  sum_u B^(2l) = {sum(B2l.values()).real:+.1e}")
    check(err < 1e-9 and abs(s2 - 4 * l ** 3) < 1e-6, f"B^(2l)(l^2) l={l}")
# general Teichmuller formula: for odd l | j, B^(j)(l^2;u) = (l/|G|) sum_{z in U, z^2 in G} e(2uz/l^2),
# U = Teichmuller lifts, G = {b^j} (a subgroup of U)
gerr = {}
for j, l in ((6, 3), (12, 3), (18, 3), (10, 5), (30, 5), (30, 3), (14, 7), (21, 7), (9, 3), (15, 5)):
    q = l * l
    U = [r for r in range(1, q) if gcd(r, l) == 1 and pow(r, l - 1, q) == 1]
    G = sorted({pow(b, j, q) for b in units(q)})
    Gp = [z for z in U if (z * z) % q in G]
    Bj = B_def(j, q)
    gerr[(j, l)] = max(abs(Bj[u] - l / len(G) * sum(cmath.exp(2j * math.pi * 2 * u * z / q) for z in Gp)) for u in Bj)
log(f"general level-l^2 formula B^(j)(l^2;u) = (l/|G_j|) sum_(z in U, z^2 in G_j) e(2uz/l^2), l | j: "
    f"max err {max(gerr.values()):.1e} over (j,l) = {list(gerr)}")
check(max(gerr.values()) < 1e-9, "general Teichmuller")
log(f"j = 3 vs 9: max|B^(3)(27)| = {max(abs(v) for v in B_def(3, 27).values()):.1e}, "
    f"max|B^(9)(27)| = {max(abs(v) for v in B_def(9, 27).values()):.3f}  (so nu_3 != nu_9 at c = 27)")

# ================================================================ Part 3
log("=" * 78, "\nPART 3  Prime level, d = gcd(j, l-1) = 2r even: paired Gauss-sum formula")


def gauss_paired(j, l):
    d = gcd(j, l - 1); r = d // 2
    g = int(pari.znprimroot(l))
    dlog = {pow(g, k, l): k for k in range(l - 1)}
    chi = lambda k, x: cmath.exp(2j * math.pi * k * dlog[x % l] / d)
    gs = {k: sum(chi(k, x) * cmath.exp(2j * math.pi * x / l) for x in range(1, l)) for k in range(d)}
    return {u: (1 + chi4(l) * l + sum(chi(2 * k, u).conjugate() * (gs[k] ** 2 + gs[k + r] ** 2)
                                     for k in range(1, r))) / (l - 1) for u in range(1, l)}, d


for j in (2, 4, 6, 8, 12):
    worst, consts = 0.0, []
    for l in [p for p in range(3, 74) if is_prime(p)]:
        Bd = B_def(j, l)
        Bg, d = gauss_paired(j, l)
        worst = max(worst, max(abs(Bd[u] - Bg[u]) for u in Bd))
        if np.ptp([Bd[u].real for u in Bd]) < 1e-10:
            consts.append((l, round(Bd[1].real, 6)))
    log(f"j={j:2d}, odd l <= 73: max err {worst:.1e};  constant B(l;.) at (l, value) = {consts[:8]}{' ...' if len(consts) > 8 else ''}")
    check(worst < 1e-9, f"paired Gauss j={j}")
log("   (B(l;.) is constant exactly when d = 2, with value (1 + chi_-4(l) l)/(l - 1): "
    "-1 for l = 3 mod 4 and (l+1)/(l-1) for l = 1 mod 4)")
# per-prime size of W(l, t): l | t and l not | t
for j in (4, 6, 8):
    sup_ndiv, err_div = 0.0, 0.0
    for l in [p for p in range(3, 102) if is_prime(p) and j % p]:
        Bl = B_def(j, l)
        for t in range(l):
            Wlt = (R_def(j, l, t, Bl) * Gt(l)).real
            if t == 0:
                err_div = max(err_div, abs(Wlt - (1 + chi4(l) * l) / (l * l - 1)))
            else:
                sup_ndiv = max(sup_ndiv, abs(Wlt) * (l - 1) ** 1.5)
    log(f"j={j}: l <= 101 prime to 2j: W(l,t) = (1+chi_-4(l) l)/(l^2-1) for l | t (max err {err_div:.1e}); "
        f"max_(l not | t) |W(l,t)| (l-1)^(3/2) = {sup_ndiv:.3f} (<= j = {j}: {sup_ndiv <= j})")
    check(err_div < 1e-12 and sup_ndiv <= j, f"W(l,t) sizes j={j}")

# ================================================================ Part 4
log("=" * 78, "\nPART 4  The curve C_t: Y^2 = t^2 - 4X^j (genus (j-2)/2) and E_l(t)")


def a_brute(j, t, l):
    sq = np.zeros(l, dtype=np.int64)
    np.add.at(sq, (np.arange(l) ** 2) % l, 1)
    rhs = (t * t - 4 * powmod_vec(np.arange(l), j, l)) % l
    affine = int(sq[rhs].sum())
    return l + 1 - (affine + 1 + chi4(l))        # two points at infinity iff -4 is a square


def ap(a4, a6, l):
    return int(pari.ellap(pari.ellinit([0, 0, 0, a4, a6]), l))


def a_jac(j, t, l):
    if j == 2:
        return 0
    if j == 4:
        return ap(16 * t * t, 0, l)
    if j == 6:
        return ap(0, 16 * t * t, l) + ap(0, -4 * t ** 4, l)
    raise ValueError


for j in (2, 4, 6):
    n, maxerr, nh, nj, ndiv, errdiv, ss = 0, 0.0, 0, 0, 0, 0.0, True
    for l in [p for p in range(3, 60) if is_prime(p) and (2 * j) % p]:
        for t in range(-12, 25):
            if t % l == 0:
                if t:
                    errdiv = max(errdiv, abs(E_def(j, t, l) - (1 + (1 + chi4(l) * l) / (l * l - 1))))
                    ndiv += 1
                continue
            a = a_brute(j, t, l)
            if j >= 4:
                P = pari(f"hyperellcharpoly(Mod(1,{l})*({t * t} - 4*x^{j}))")
                check(-int(pari.polcoef(P, j - 3)) == a, f"hyperellcharpoly j={j} l={l} t={t}")
                nh += 1
            check(a_jac(j, t, l) == a, f"Jacobian a j={j} l={l} t={t}")
            nj += 1
            if (j == 4 and l % 4 == 3) or (j == 6 and l % 3 == 2):
                ss &= (a == 0)
            maxerr = max(maxerr, abs(E_def(j, t, l) - (1 - (a * l + chi4(l) * l + 1) / ((l * l - 1) * (l - 1)))))
            n += 1
    log(f"j={j}: E_l(t) [N_q definition] vs 1 - (a l + chi_-4(l) l + 1)/((l^2-1)(l-1)): {n} pairs, "
        f"3 <= l <= 59, l not | 2jt: max err {maxerr:.1e}")
    log(f"      a_l(t): brute projective count == hyperellcharpoly ({nh} pairs) == Jacobian ellap ({nj} pairs); "
        f"a = 0 at supersingular l: {ss};  l | t: E = 1 + (1+chi l)/(l^2-1) on {ndiv} pairs, max err {errdiv:.1e}")
    check(maxerr < 1e-12 and errdiv < 1e-12, f"E_l curve j={j}")
log("   Jacobians: j = 4: y^2 = x^3 + 16 t^2 x (j-invariant 1728); j = 6: Jac(C_t) ~ E1 x E2 with "
    "E1: y^2 = x^3 + 16 t^2, E2: y^2 = x^3 - 4 t^4 (both j-invariant 0)")
# a_l(t) depends on t only through its class mod squares (j = 4) or cubes (j = 6), as used in Part 5
cls_bad = []
for j, k in ((4, 2), (6, 3)):
    for l in [p for p in range(5, 400) if is_prime(p) and (l_ := p) % (2 * k if k == 2 else 3) == 1 and j % p]:
        g = int(pari.znprimroot(l))
        rep = {pow(pow(g, i, l), (l - 1) // k, l): a_jac(j, pow(g, i, l), l) for i in range(k)}
        cls_bad += [(j, l, t) for t in range(1, l) if a_jac(j, t, l) != rep[pow(t, (l - 1) // k, l)]]
log(f"a_l(t) constant on classes of t mod squares (j=4, l = 1 mod 4) / cubes (j=6, l = 1 mod 3), l < 400: "
    f"failures {cls_bad[:5]}")
check(not cls_bad, "a_l class dependence")
# Lemma 10 input: for l | t, h(l) = nu_t(l) - 1 = chi_-4(l) (size 1, not l^-1/2)
hb = [(j, l, t) for j in (4, 6) for l in (5, 7, 11, 13, 17, 19) for t in (l, 2 * l, 3 * l)
      if j % l and abs(nu_def(j, t, l) - 1 - chi4(l)) > 1e-12]
log(f"nu_t(l) - 1 = chi_-4(l) for l | t, l not | 2j (j = 4, 6; l <= 19): failures {hb}")
check(not hb, "h(l) at l | t")

# ================================================================ Part 5
log("=" * 78, "\nPART 5  Lambda_j for j = 2 (control), 4, 6: t-series and ordered point-mass sums")
PMAX = 2_000_000
PRIMES = [int(p) for p in pari(f"primes([3,{PMAX}])")]


def f_table(j, T, Pmax):
    ts = np.arange(0, T + 1, dtype=np.int64)
    logf = np.zeros(T + 1)
    for l in [p for p in (2, 3, 5, 7) if j % p == 0 or p == 2]:      # l | 2j: from the definition
        per = 4 * l ** (sBound(l, j) + 1)
        Ev = np.array([E_def(j, int(t), l) for t in range(per)])
        logf += np.log(Ev[ts % per])
    snap = None
    for l in PRIMES:
        if l > Pmax:
            break
        if snap is None and l > Pmax // 2:
            snap = logf.copy()
        if j % l == 0:
            continue
        ch = chi4(l)
        if j == 2 or (j == 4 and l % 4 == 3) or (j == 6 and l % 3 == 2):
            E = np.full(T + 1, 1 - (ch * l + 1) / ((l * l - 1) * (l - 1)))
        else:
            k = 2 if j == 4 else 3
            g = int(pari.znprimroot(l))
            reps = [pow(g, i, l) for i in range(k)]
            keys = [pow(r, (l - 1) // k, l) for r in reps]
            av = {kk: a_jac(j, r, l) for kk, r in zip(keys, reps)}
            pw = powmod_vec(ts % l, (l - 1) // k, l)
            avec = np.zeros(T + 1)
            for kk, a in av.items():
                avec[pw == kk] = a
            E = 1 - (avec * l + ch * l + 1) / ((l * l - 1) * (l - 1))
        E[ts % l == 0] = 1 + (1 + ch * l) / (l * l - 1)
        logf += np.log(E)
    if snap is None:
        snap = logf.copy()
    return np.exp(logf), np.exp(snap)


BUMPS = {"[8,10]": (8.0, 10.0, 6000), "[0.6,1.5]": (0.6, 1.5, 1000)}


def Phi(y, a, b):
    z = (y - (a + b) / 2) / ((b - a) / 2)
    out = np.zeros_like(y, dtype=float)
    m = np.abs(z) < 1
    out[m] = np.exp(-1 / (1 - z[m] ** 2))
    return out


def J_table(a, b, j, T):
    width = a ** -0.5 - b ** -0.5
    x = np.linspace(b ** -0.5, a ** -0.5, int(60 * (T + 50) * width) + 8001)
    w = Phi(x ** -2.0, a, b) * x ** (-1 - 2 / j) * (x[1] - x[0])
    out = np.empty(T + 1)
    for s in range(0, T + 1, 200):
        tt = np.arange(s, min(s + 200, T + 1))
        out[s:s + tt.size] = 2 * (w[None, :] * np.cos(2 * np.pi * tt[:, None] * x[None, :])).sum(axis=1)
    return out


Tmax = max(v[2] for v in BUMPS.values())
LAM = {}
for j in (2, 4, 6):
    tj = time.time()
    f, fh = f_table(j, Tmax, PMAX)
    log(f"j={j}: truncated product at t = 0: {f[0]:.6f} (P=2e6), {fh[0]:.6f} (P=1e6); pi/4 = {math.pi / 4:.6f}; "
        f"f_j(0) set to pi/4.  f_{j}(1..6) = {np.round(f[1:7], 6)};  max_(t>=1) |f(P=2e6) - f(P=1e6)| = "
        f"{np.abs(f[1:] - fh[1:]).max():.1e}  ({time.time() - tj:.0f} s)")
    f[0] = fh[0] = math.pi / 4
    for nm, (a, b, T) in BUMPS.items():
        J = J_table(a, b, j, T)
        lam = lambda ff, TT: (ff[0] * J[0] + 2 * (ff[1:TT + 1] * J[1:TT + 1]).sum()) / (2 * ZETA2 * J[0])
        LAM[(j, nm)] = lam(f, T)
        log(f"   {nm}: J_{j}(0) = {J[0]:.10f};  t-series Lambda_{j} = {LAM[(j, nm)]:+.7f}  "
            f"(P=1e6: {lam(fh, T):+.7f}; |t|<={T // 2}: {lam(f, T // 2):+.7f})")

# point masses
CMAX = 60000
spfp = spf[:CMAX + 1]


def B_prime_fft(j, l):
    """B^(j)(l;u), u = 0..l-1, from the definition: (l-1)^-1 sum_x e(xbar/l) sum_b e(u^2 b^j x / l)."""
    bb = np.arange(1, l, dtype=np.int64)
    G = np.conj(np.fft.fft(np.bincount(powmod_vec(bb, j, l), minlength=l).astype(float)))
    ex = np.exp(2j * np.pi * powmod_vec(bb, l - 2, l) / l)
    d = gcd(j, l - 1)
    key = powmod_vec(bb, (2 * (l - 1) // d) % (l - 1), l)       # B depends on u^2 mod (l-1)/d ... classes
    uk, first = np.unique(key, return_index=True)
    vals = {}
    for kk, i0 in zip(uk, first):
        u = int(bb[i0])
        vals[int(kk)] = ((ex * G[(u * u % l) * bb % l]).sum() / (l - 1)).real
    arr = np.zeros(l)
    arr[1:] = np.array([vals[int(k)] for k in key])
    return arr


def B_tables(j):
    Btab = {}
    for l in (2, 3, 5, 7):
        for n in range(1, sBound(l, j) + 1):
            if l ** n <= CMAX:
                Bd = B_def(j, l ** n)
                Btab[l ** n] = np.array([Bd[u].real if gcd(u, l) == 1 else 0.0 for u in range(l ** n)])
    for l in PRIMES:
        if l > CMAX:
            break
        if l not in Btab:
            Btab[l] = B_prime_fft(j, l)
    dmax = max(abs(Btab[l][u] - B_def(j, l)[u].real) for l in (11, 13, 17, 29, 37) for u in range(1, l))
    return Btab, dmax


def point_masses(j, Btab, a, b, Cs):
    out, tot = {}, 0.0
    ec, em = -(1 - 2 / j), -(1 + 2 / j)
    for c in range(1, max(Cs) + 1):
        m0, fac = c, {}
        while m0 > 1:
            p = int(spfp[m0]); fac[p] = fac.get(p, 0) + 1; m0 //= p
        if all(k <= sBound(p, j) for p, k in fac.items()):
            m = np.arange(math.ceil(c / math.sqrt(b)), math.floor(c / math.sqrt(a)) + 1, dtype=np.int64)
            if c > 1:
                m = m[np.gcd(m, c) == 1]
            if m.size:
                Bv = np.ones(m.size)
                for p, k in fac.items():
                    q = p ** k
                    Bv *= Btab[q][(m * pow((c // q) % q, -1, q)) % q]
                corr = np.prod([1 / (1 - p ** -2.0) for p in fac])
                tot += float((Bv * Phi((c / m) ** 2.0, a, b) * c ** ec * m.astype(float) ** em).sum()) * corr / ZETA2
        if c in Cs:
            out[c] = tot
    return out


Cs = [1000, 3000, 10000, 30000, 60000]
log(f"\n{'j':<3}{'bump':<10} {'t-series':>11} " + " ".join(f"{'c<=' + str(C):>11}" for C in Cs))
for j in (2, 4, 6):
    Btab, dmax = B_tables(j)
    for nm, (a, b, T) in BUMPS.items():
        J0 = J_table(a, b, j, 0)[0]
        pm = point_masses(j, Btab, a, b, Cs)
        log(f"{j:<3}{nm:<10} {LAM[(j, nm)]:>+11.6f} " + " ".join(f"{pm[C] / J0:>+11.6f}" for C in Cs))
    log(f"   (FFT B(l;.) vs definition at l = 11,13,17,29,37 for j={j}: max diff {dmax:.1e})")
log("quoted for comparison (not recomputed): [8,10]: L1 = +0.859, L2 = -1.708, L3 = +0.9225596, "
    "L5 = +0.880120278;  [0.6,1.5]: +1.145, +1.104, +1.2132609, +1.170735454")

# ================================================================ Part 6
log("=" * 78, "\nPART 6  Eichler-Selberg at p^j (j even) and the second moment")


def tr_es(k, n):
    """-1/2 sum_{t^2 <= 4n} H(4n-t^2) V_{k-2}(t) - 1/2 sum_{dd'=n} min(d,d')^(k-1), unnormalized, H(0) = -1/12."""
    s = Fraction(0)
    lim = 2 * math.isqrt(n) + 2
    for t in range(-lim, lim + 1):
        D = 4 * n - t * t
        if D < 0:
            continue
        V0, V1 = 1, t
        for _ in range(k - 3):
            V0, V1 = V1, t * V1 - n * V0
        s += Fraction(str(pari.qfbhclassno(D))) * V1
    dv = [d for d in range(1, n + 1) if n % d == 0]
    return -s / 2 - Fraction(sum(min(d, n // d) ** (k - 1) for d in dv), 2)


mism, cnt = [], 0
for j, ps in ((4, (2, 3, 5)), (6, (2, 3)), (8, (2,))):
    for p in ps:
        for k in range(12, 37, 4):
            n = p ** j
            ref = Fraction(str(pari.mfcoefs(pari.mftraceform([1, k]), n)[n]))
            cnt += 1
            if tr_es(k, n) != ref:
                mism.append((j, p, k))
log(f"Tr_k(p^j), j = 4, 6, 8, Eichler-Selberg (with t = +-2p^(j/2), H(0) = -1/12, middle divisor) vs "
    f"PARI mftraceform: {cnt} cases, exact mismatches {mism}")
check(not mism, "trace formula even j")
log("   normalized: the t = +-2p^(j/2) terms give +(k-1)/(12 p^(j/2)) and the middle divisor -1/2")
# the two non-oscillating terms in the i^k-weighted smooth sum
for K in (400, 1000, 4000):
    sig = K ** 0.95
    ks = np.arange(2, 3 * K, 2)
    z = (ks - K) / sig
    h = np.where(np.abs(z) < 1, np.exp(-1 / np.maximum(1 - z ** 2, 1e-300)), 0.0)
    ik = (-1.0) ** (ks // 2)
    DK = (h * (ks - 1) / 12).sum()
    log(f"   K={K}: |sum h(k) i^k (k-1)| / sum h(k)(k-1) = {abs((h * ik * (ks - 1)).sum()) / (12 * DK):.1e};  "
        f"|sum h(k) i^k| / sum h(k) = {abs((h * ik).sum()) / h.sum():.1e}")


def omega(q):
    return len(factor_small(q)) if q > 1 else 0


def tau(q):
    return int(np.prod([k + 1 for k in factor_small(q).values()])) if q > 1 else 1


for j in (2, 4, 6, 8, 12):
    worst = 0.0
    for q in list(range(1, 121)) + [125, 128, 243, 256, 343, 512, 625, 729]:
        x = np.arange(2 * q, dtype=np.int64)
        cntq = np.bincount((x * x) % (4 * q), minlength=4 * q)
        bj = np.array([pow(b, j, 4 * q) for b in units(q)], dtype=np.int64)
        tt = np.arange(2 * q, dtype=np.int64)[:, None]
        Q = (cntq[(tt * tt - 4 * bj[None, :]) % (4 * q)] ** 2).sum(axis=1).max()
        bound = 4 * j ** omega(q) * tau(q) * q
        check(Q <= bound, f"second moment j={j} q={q}")
        worst = max(worst, Q / bound)
    roots = max(sum(1 for b in units(2 ** kk) if pow(b, j, 2 ** kk) == 1) / (2 * 2 ** vp(2, j)) for kk in range(1, 11))
    log(f"j={j:2d}: Q(q) <= 4 j^omega(q) tau(q) q for every t mod 2q, q <= 120 and prime powers to 729: "
        f"max Q/bound = {worst:.3f};  max_k #{{b^j = 1 mod 2^k}} / (2 * 2^v_2(j)) = {roots:.2f}")


# ================================================================ Part 7
log("=" * 78, "\nPART 7  Complete separation: the prime-level 2^b argument, and the dominant atoms")


def chars_2b(l, b):
    """chi of exact order 2^b mod l (l = 1 mod 2^b), as a dict on units, and Gauss sums."""
    g = int(pari.znprimroot(l))
    dlog = {pow(g, k, l): k for k in range(l - 1)}
    o = 2 ** b
    chi = {x: cmath.exp(2j * math.pi * dlog[x] / o) for x in range(1, l)}
    eps = {x: chi[x] ** (o // 2) for x in range(1, l)}
    return chi, eps


def gsum(ch, l):
    return sum(ch[x] * cmath.exp(2j * math.pi * x / l) for x in range(1, l))


rows = []
for j, jp in ((1, 4), (2, 4), (4, 8), (3, 12), (6, 24), (8, 16), (4, 16), (12, 24), (1, 8), (2, 16)):
    a, b = vp(2, j), vp(2, jp)
    assert j >> a == jp >> b and a < b and b >= 2
    for l in [p for p in range(3, 700) if is_prime(p) and p % 2 ** b == 1][:3]:
        chi, eps = chars_2b(l, b)
        chi2 = {x: chi[x] ** 2 for x in chi}
        ce = {x: chi[x] * eps[x] for x in chi}
        Bj, Bjp = B_def(j, l), B_def(jp, l)
        inner = sum(chi2[u] * (l - 1) * (Bjp[u] - Bj[u]) for u in range(1, l))
        rhs = (l - 1) * (gsum(chi, l) ** 2 + gsum(ce, l) ** 2)
        sq = {(x * x) % l for x in range(1, l)}
        xs = [x for x in range(2, l) if (x * (1 - x)) % l in sq]
        S = sum(chi[(x * (1 - x)) % l] for x in xs)
        jac = 2 * gsum(chi2, l) * S
        N = len(xs)
        rows.append((j, jp, l, abs(inner - rhs), abs(gsum(chi, l) ** 2 + gsum(ce, l) ** 2 - jac), N, abs(S),
                     max(abs(Bjp[u] - Bj[u]) for u in Bj)))
        check(abs(inner - rhs) < 1e-6 * l ** 2 and abs(gsum(chi, l) ** 2 + gsum(ce, l) ** 2 - jac) < 1e-6 * l ** 2
              and N == (l - 3) // 2 and N % 2 == 1 and abs(S) > 1e-6, f"2^b separation {j},{jp},{l}")
log("(j, j', l): |<chi^2, (l-1)(B^(j')-B^(j))> - (l-1)(g(chi)^2+g(chi eps)^2)|, |g(chi)^2+g(chi eps)^2 - 2 g(chi^2) S|, "
    "N = #{x: x(1-x) in squares} (= (l-3)/2, odd), |S|, max_u |B^(j') - B^(j)|:")
for r in rows:
    log(f"   ({r[0]:2d},{r[1]:2d},{r[2]:3d}): {r[3]:.1e}  {r[4]:.1e}  N={r[5]:3d}  |S|={r[6]:7.3f}  maxdiff={r[7]:.3f}")
log("   note: x(1-x) is a square, so chi(x(1-x)) is a 2^(b-1)-th root of unity; S lies in Z[zeta_(2^(b-1))].")

# dominant atoms: (c,m) = (3,1) at y = 9 on [8,10], (1,1) at y = 1 on [0.6,1.5]
QUOTED = {(1, "[8,10]"): 0.859, (3, "[8,10]"): 0.9225596, (5, "[8,10]"): 0.880120278,
          (1, "[0.6,1.5]"): 1.145, (3, "[0.6,1.5]"): 1.2132609, (5, "[0.6,1.5]"): 1.170735454}
for nm, (a, b, T), c in (("[8,10]", BUMPS["[8,10]"], 3), ("[0.6,1.5]", BUMPS["[0.6,1.5]"], 1)):
    out = []
    for j in range(1, 7):
        J0 = J_table(a, b, j, 0)[0]
        Bc = B_def(j, c)[1 if c > 1 else 0].real if c > 1 else 1.0
        Tc = Bc * (1 / (1 - c ** -2.0) if c > 1 else 1.0) / ZETA2
        atom = Tc * c ** -(1 - 2 / j) * float(Phi(np.array([c * c * 1.0]), a, b)[0]) / J0
        lamj = LAM.get((j, nm), QUOTED.get((j, nm)))
        out.append(f"j={j}: B={Bc:+.2f} atom {atom:+.4f} / Lambda {lamj:+.4f} ({100 * atom / lamj:.0f}%)")
    log(f"{nm}, atom (c,m) = ({c},1) at y = {c * c}: " + ";  ".join(out))

log(f"\n{'all checks passed' if not FAIL else 'FAILURES: ' + '; '.join(FAIL)}, {time.time() - T0:.0f} s")
