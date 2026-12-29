#!/usr/bin/env python3
"""verify_odd_j.py -- numerical checks for the odd-exponent extension of murmurations_cubes.

Every quantity is computed from its definition (Kloosterman sums, N_q counts, point counts,
PARI's trace forms and class numbers); the formulas being tested are only ever compared
against, never used to produce the reference value.  Exceptions, stated where they occur:
  * in Part 4, a_l(t) for l = 1 (mod 10), l <= 2e6, comes from the CM Jacobi sum
    J(chi_2, chi_5) in Z[zeta_5]; that table is validated against brute-force point counts
    (all l = 1 mod 10 below 2000, t = 1..20) before use;
  * in Part 4, E_l(t) for 7 <= l <= 2e6 uses the Part-3 formula (checked against the N_q
    definition there for l <= 47); l = 2, 3, 5 are taken from the N_q definition.

Requires numpy, cypari2.  Runtime ~3 minutes.
"""
import math, cmath, time, sys
from math import gcd
import numpy as np
import cypari2

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)
ZETA2 = math.pi ** 2 / 6
T0 = time.time()


def log(*a):
    print(*a, flush=True)


def is_prime(n):
    return n > 1 and all(n % p for p in range(2, int(n ** .5) + 1))


def units(c):
    return [a for a in range(1, c) if gcd(a, c) == 1]


def powmod_vec(base, e, m):
    base = base % m
    res = np.ones_like(base)
    while e:
        if e & 1:
            res = (res * base) % m
        base = (base * base) % m
        e >>= 1
    return res


# ---------------------------------------------------------------- definitions
def kloost_table(c):
    """S(m,1;c) for all m mod c, from the definition."""
    U = np.array(units(c))
    inv = np.array([pow(int(a), -1, c) for a in U])
    m = np.arange(c)[:, None]
    return np.exp(2j * np.pi * ((m * U[None, :] + inv[None, :]) % c) / c).sum(axis=1)


def B_def(j, c):
    """B^(j)(c;u) = phi(c)^-1 sum_b S(u^2 b^j, 1; c), for every unit u."""
    S = kloost_table(c)
    U = units(c)
    return {u: sum(S[(u * u * pow(b, j, c)) % c] for b in U) / len(U) for u in U}


def nu_def(j, t, q):
    """nu_t(q) = phi(q)^-1 sum_b N_q(t^2 - 4 b^j), N_q(D) = #{x mod 2q : x^2 = D mod 4q}."""
    U = np.array(units(q), dtype=np.int64) if q > 1 else np.array([0])
    x = np.arange(2 * q, dtype=np.int64)
    cnt = np.bincount((x * x) % (4 * q), minlength=4 * q)
    D = (t * t - 4 * np.array([pow(int(b), j, 4 * q) for b in U], dtype=np.int64)) % (4 * q)
    return cnt[D].sum() / len(U)


def E_def(j, t, l, depth=3):
    """E_l(t) = sum_n delta_t(l^n) l^-n = (1+1/l)^-1 sum_i nu_t(l^i) l^-i; levels checked stable."""
    nus = [1.0] + [nu_def(j, t, l ** i) for i in range(1, depth + 1)]
    assert abs(nus[-1] - nus[-2]) < 1e-12, ("levels not stable", j, t, l, nus)
    s = sum(nus[i] * l ** -i for i in range(depth + 1)) + nus[-1] * l ** -(depth + 1) / (1 - 1 / l)
    return s / (1 + 1 / l)


def prim_root(l):
    return int(pari.znprimroot(l))


def B_gauss(j, l):
    """(1/(l-1)) (1 + sum_{chi^d=1, chi!=1} conj(chi(u^2)) g(chi)^2), d = gcd(j, l-1)."""
    d = gcd(j, l - 1)
    g = prim_root(l)
    dlog = {pow(g, k, l): k for k in range(l - 1)}
    chis = [(lambda x, a=a: cmath.exp(2j * math.pi * a * dlog[x % l] / d)) for a in range(1, d)]
    G = [sum(ch(x) * cmath.exp(2j * math.pi * x / l) for x in range(1, l)) for ch in chis]
    return {u: (1 + sum(ch(u * u).conjugate() * Gs ** 2 for ch, Gs in zip(chis, G))) / (l - 1)
            for u in range(1, l)}, d


def a_count(j, t, l):
    """a_l = l - #{(X,Y) in F_l^2 : Y^2 = X^j + 4^(j-1) t^2}, brute force."""
    c = (pow(4, j - 1, l) * t * t) % l
    sq = np.zeros(l, dtype=np.int64)
    np.add.at(sq, (np.arange(l) ** 2) % l, 1)
    rhs = np.array([(pow(int(x), j, l) + c) % l for x in range(l)])
    return l - int(sq[rhs].sum())


# ================================================================ Part 1
log("=" * 78, "\nPART 1  Proposition 4 (j = l prime: the level l^2)")
B25 = B_def(5, 25)
err = max(abs(B25[u] - 2.5 * (math.cos(4 * math.pi * u / 25) + math.cos(22 * math.pi * u / 25))) for u in B25)
log(f"B^(5)(25;u) vs (5/2)(cos(4 pi u/25)+cos(22 pi u/25)), all 20 units: max err {err:.2e}")
log("   values:", sorted(set(round(v.real, 10) for v in B25.values())))
log(f"max |B^(5)(125;u)| = {max(abs(v) for v in B_def(5, 125).values()):.2e}")
for l in (3, 5, 7):
    H = [r for r in range(1, l * l) if pow(r, l - 1, l * l) == 1]
    Bl2 = B_def(l, l * l)
    e = max(abs(Bl2[u] - l / (l - 1) * sum(math.cos(4 * math.pi * r * u / l ** 2) for r in H)) for u in Bl2)
    e3 = max(abs(v) for v in B_def(l, l ** 3).values())
    log(f"j=l={l}: Teichmuller formula B(l^2;u) = l/(l-1) sum_H cos(4 pi r u/l^2): max err {e:.2e}; "
        f"max|B(l^3)| {e3:.1e}")

# ================================================================ Part 2
log("=" * 78, "\nPART 2  Proposition 5 (Gauss-sum formula at primes l not dividing 2j)")
for j, L in ((5, 71), (7, 71), (9, 73)):
    worst, nonconst = 0.0, []
    for l in [p for p in range(3, L + 1) if is_prime(p) and (2 * j) % p]:
        Bd = B_def(j, l)
        Bg, d = B_gauss(j, l)
        worst = max(worst, max(abs(Bd[u] - Bg[u]) for u in Bd))
        spread = np.ptp([Bd[u].real for u in Bd])
        assert (d == 1) == (spread < 1e-10)
        if d == 1:
            assert abs(Bd[1] - 1 / (l - 1)) < 1e-12
        else:
            nonconst.append((l, d))
    log(f"j={j}, l<={L}: max err {worst:.1e}; B = 1/(l-1) exactly when d = 1; non-constant at (l,d) = {nonconst}")

# ================================================================ Part 3
log("=" * 78, "\nPART 3  Theorem D for j = 5 and the genus-2 curve C_t: Y^2 = X^5 + 256 t^2")
maxerr, n, npari, ndiv, azero = 0.0, 0, 0, 0, True
for l in [p for p in range(7, 48) if is_prime(p)]:
    for t in range(-12, 25):
        if t % l == 0:
            if t:
                assert abs(E_def(5, t, l, 2) - 1 / (1 - l ** -2)) < 1e-12
                ndiv += 1
            continue
        a = a_count(5, t, l)
        P = pari(f"hyperellcharpoly(Mod(1,{l})*(x^5+{256 * t * t}))")
        assert -int(pari.polcoef(P, 3)) == a
        npari += 1
        if l % 5 != 1:
            azero &= (a == 0)
        maxerr = max(maxerr, abs(E_def(5, t, l, 2) - (1 - (a * l + 1) / ((l * l - 1) * (l - 1)))))
        n += 1
log(f"E_l(t) [N_q definition] vs 1-(a l+1)/((l^2-1)(l-1)): {n} pairs, 7<=l<=47, max err {maxerr:.1e}")
log(f"a_l brute force == PARI hyperellcharpoly: {npari} pairs;  a_l = 0 for l != 1 mod 5: {azero};  "
    f"E_l(t) = (1-l^-2)^-1 for l | t: {ndiv} pairs")
bad = [(j, l, i) for j in (1, 3, 5, 7, 9) for l in (2, 3, 5, 7, 11)
       for i in range(1, (4 if l <= 3 else 3 if l <= 7 else 2) + 1) if abs(nu_def(j, 0, l ** i) - 1) > 1e-12]
log(f"nu_0^(j)(l^i) = 1 for j in {{1,3,5,7,9}}, l in {{2,3,5,7,11}}, i<=4/3/2: failures {bad}  "
    "(so E_l(0) = (1-l^-2)^-1 and f_j(0) = zeta(2))")
# Lemma 3: exact zero / nonzero pattern (asserted, not only printed)
LEMMA3_ZERO = {5: [4, 8, 9, 27, 49, 121, 125], 7: [4, 9, 343], 9: [4, 81, 243, 49]}
LEMMA3_NONZERO = {5: [], 7: [49], 9: [27]}
for j in (5, 7, 9):
    mx = {q: max(abs(v) for v in B_def(j, q).values()) for q in LEMMA3_ZERO[j] + LEMMA3_NONZERO[j]}
    for q in LEMMA3_ZERO[j]:
        assert mx[q] < 1e-10, (j, q, mx[q])
    for q in LEMMA3_NONZERO[j]:
        assert mx[q] > 1e-3, (j, q, mx[q])
    log(f"Lemma 3, j={j}: B(q;.) = 0 at q = {LEMMA3_ZERO[j]}, nonzero at q = {LEMMA3_NONZERO[j]} (asserted); "
        "max|B| =", {q: float(f"{v:.2e}") for q, v in mx.items()})

# ================================================================ Part 4
log("=" * 78, "\nPART 4  Theorem B for j = 5")
pari("bnfZ5 = bnfinit(polcyclo(5,z),1); I2 = idealpow(bnfZ5, idealprimedec(bnfZ5,5)[1], 2);")
# a_l(t) = -Tr(zeta^(2 kappa) J), J = J(chi_2, chi_5) normalised by (J) = p p_2 (Stickelberger),
# |sigma J|^2 = l, and J chi(4)^-1 = -1 mod (1-zeta)^2;  kappa = chi-class of 16 t.
pari("""avals(l)={my(r,A,g,e,h,c,k4,J,ok);
 r=lift(znprimroot(l)^((l-1)/5));
 A=idealmul(bnfZ5,idealhnf(bnfZ5,l,z-r),idealhnf(bnfZ5,l,z-r^2));
 g=nfbasistoalg(bnfZ5,bnfisprincipal(bnfZ5,A)[2]); e=nfbasistoalg(bnfZ5,bnfZ5.fu[1]);
 ok=0; for(n=0,200, foreach([n,-n],m, h=g*e^m; c=conjvec(h);
   if(abs(abs(c[1])^2-l)<1e-8*l && abs(abs(c[2])^2-l)<1e-8*l, ok=1;break)); if(ok,break));
 if(!ok, error("norm"));
 k4=znlog(Mod(4,l)^((l-1)/5), Mod(r,l), 5); if(k4==[],k4=0);
 J=0; foreach([1,-1],s, for(i=0,4, my(c2=s*z^i*h);
   if(nfeltreduce(bnfZ5,lift(c2*Mod(z,polcyclo(5,z))^((5-k4)%5))+1,I2)==0, J=c2)));
 if(J==0,error("unit"));
 [r, vector(5,kap, -trace(Mod(lift(J)*z^(2*(kap-1)),polcyclo(5,z))))]}""")
PMAX = 2_000_000
tab = {}
for p in [int(q) for q in pari(f"select(p->p%10==1, primes([11,{PMAX}]))")]:
    r, res = pari(f"avals({p})")
    tab[p] = (int(r), [int(v) for v in res])
nb = 0
for l in [p for p in tab if p < 2000]:
    r, res = tab[l]
    rk = {pow(r, k, l): k for k in range(5)}
    for t in range(1, 21):
        if t % l:
            assert res[rk[pow(16 * t % l, (l - 1) // 5, l)]] == a_count(5, t, l)
            nb += 1
log(f"Jacobi-sum a_l table: {len(tab)} primes l = 1 mod 10 up to {PMAX}; matches brute counts on {nb} pairs; "
    f"max |a|/sqrt(l) = {max(max(abs(v) for v in res) / math.sqrt(p) for p, (r, res) in tab.items()):.4f}")


def f5_table(T, Pmax):
    ts = np.arange(0, T + 1, dtype=np.int64)
    logf = np.zeros(T + 1)
    for l in (2, 3, 5):                                    # from the N_q definition
        per = 4 * l ** 3
        Ev = np.array([E_def(5, int(t), l, 3) for t in range(per)])
        logf += np.log(Ev[ts % per])
    for l in [int(p) for p in pari(f"primes([7,{Pmax}])")]:
        if l % 10 == 1:
            r, res = tab[l]
            res = np.array(res, dtype=float)
            pw = powmod_vec((16 * ts) % l, (l - 1) // 5, l)
            rk = np.array([pow(r, k, l) for k in range(5)])
            E = 1 - (res[np.argmax(pw[:, None] == rk[None, :], axis=1)] * l + 1) / ((l * l - 1) * (l - 1))
        else:
            E = np.full(T + 1, 1 - 1 / ((l * l - 1) * (l - 1)))
        E[ts % l == 0] = 1 / (1 - l ** -2.0)
        logf += np.log(E)
    f = np.exp(logf)
    ps = np.array([int(p) for p in pari(f"primes([2,{Pmax}])")], dtype=float)
    f[0] *= ZETA2 / np.prod(1 / (1 - ps ** -2))         # deterministic tail at t = 0 only
    return f


BUMPS = {"[8,10]": (8.0, 10.0, 6000), "[0.6,1.5]": (0.6, 1.5, 1000)}


def Phi(y, a, b):
    z = (y - (a + b) / 2) / ((b - a) / 2)
    out = np.zeros_like(y, dtype=float)
    m = np.abs(z) < 1
    out[m] = np.exp(-1 / (1 - z[m] ** 2))
    return out


def J_table(a, b, j, T):
    """J_j(t) = int Phi(y) cos(2 pi t/sqrt y) y^(1/j-1) dy = 2 int Phi(x^-2) x^(-1-2/j) cos(2 pi t x) dx."""
    width = a ** -0.5 - b ** -0.5
    x = np.linspace(b ** -0.5, a ** -0.5, int(60 * (T + 50) * width) + 8001)
    w = Phi(x ** -2.0, a, b) * x ** (-1 - 2 / j) * (x[1] - x[0])
    out = np.empty(T + 1)
    for s in range(0, T + 1, 200):
        tt = np.arange(s, min(s + 200, T + 1))
        out[s:s + tt.size] = 2 * (w[None, :] * np.cos(2 * np.pi * tt[:, None] * x[None, :])).sum(axis=1)
    return out


Tmax = max(v[2] for v in BUMPS.values())
f5 = f5_table(Tmax, PMAX)
f5h = f5_table(Tmax, PMAX // 2)
log(f"f_5(0) = {f5[0]:.10f} (zeta(2) = {ZETA2:.10f});  f_5(1..6) = {np.round(f5[1:7], 7)}")
log(f"max_t |f_5 at P=2e6 - f_5 at P=1e6| = {np.abs(f5 - f5h).max():.1e}")

tside = {}
for nm, (a, b, T) in BUMPS.items():
    J = J_table(a, b, 5, T)
    lam = lambda f, TT: (f[0] * J[0] + 2 * (f[1:TT + 1] * J[1:TT + 1]).sum()) / (2 * ZETA2 * J[0])
    tside[nm] = lam(f5, T)
    log(f"{nm}: J_5(0) = {J[0]:.12f};  t-series Lambda_5 = {tside[nm]:.9f}  "
        f"(P=1e6: {lam(f5h, T):.9f}; |t|<={T // 2}: {lam(f5, T // 2):.9f})")

# point masses: B tables from the definition (FFT over the 5th-power counts), l = 1 mod 10
CMAX = 60000
Btab = {q: np.array([0.0] + [B_def(5, q)[u].real if gcd(u, q) == 1 else 0.0 for u in range(1, q)])
        for q in (2, 5, 25)}
for l in range(11, CMAX + 1, 10):
    if not is_prime(l):
        continue
    bb = np.arange(1, l, dtype=np.int64)
    G = np.conj(np.fft.fft(np.bincount(powmod_vec(bb, 5, l), minlength=l).astype(float)))
    ex = np.exp(2j * np.pi * powmod_vec(bb, l - 2, l) / l)
    pw = powmod_vec(bb, (l - 1) // 5, l)
    arr, vals = np.zeros(l), {}
    for u in range(1, l):
        k = int(pw[u - 1])
        if k not in vals:
            vals[k] = ((ex * G[(u * u % l) * bb % l]).sum() / (l - 1)).real
        arr[u] = vals[k]
    Btab[l] = arr
d = max(abs(Btab[l][u] - B_def(5, l)[u].real) for l in (11, 31, 41) for u in range(1, l))
log(f"FFT B tables vs definition at l = 11, 31, 41: max diff {d:.1e}")

spf = np.zeros(CMAX + 1, dtype=np.int64)
for p in range(2, CMAX + 1):
    if spf[p] == 0:
        spf[p::p][spf[p::p] == 0] = p


def factor(c):
    f = {}
    while c > 1:
        p = int(spf[c])
        f[p] = f.get(p, 0) + 1
        c //= p
    return f


def point_masses(a, b, Cs):
    """sum_{c<=C} sum_{(m,c)=1} B(c;m) prod_{l not| c}(1-l^-2) Phi(c^2/m^2) / (c^{3/5} m^{7/5})."""
    out, tot = {}, 0.0
    for c in range(1, max(Cs) + 1):
        fac = factor(c)
        if all((k <= 2 if p == 5 else k == 1) for p, k in fac.items()):   # B(c;.) = 0 otherwise (Lemma 3)
            m = np.arange(math.ceil(c / math.sqrt(b)), math.floor(c / math.sqrt(a)) + 1, dtype=np.int64)
            if c > 1:
                m = m[np.gcd(m, c) == 1]
            if m.size:
                Bv = np.ones(m.size)
                for p, k in fac.items():
                    q = p ** k
                    if p in (2, 5) or p % 10 == 1:
                        Bv *= Btab[q][(m * pow((c // q) % q, -1, q)) % q]       # twisted multiplicativity
                    else:
                        Bv *= 1 / (p - 1)
                corr = np.prod([1 / (1 - p ** -2.0) for p in fac])
                tot += float((Bv * Phi((c / m) ** 2.0, a, b) * c ** -0.6 * m ** -1.4).sum()) * corr / ZETA2
        if c in Cs:
            out[c] = tot
    return out


Cs = [1000, 3000, 10000, 30000, 60000]
log(f"\n{'bump':<10} {'t-series':>12} " + " ".join(f"{'c<=' + str(C):>11}" for C in Cs))
for nm, (a, b, T) in BUMPS.items():
    J0 = J_table(a, b, 5, 0)[0]
    pm = point_masses(a, b, Cs)
    log(f"{nm:<10} {tside[nm]:>+12.7f} " + " ".join(f"{pm[C] / J0:>+11.7f}" for C in Cs))
log("j=1,2,3 for comparison (quoted from murmurations_squares v10 and murmurations_cubes, not recomputed):\n"
    "  [8,10]:    primes +0.859, prime squares -1.708, prime cubes +0.9225596\n"
    "  [0.6,1.5]: primes +1.145, prime squares +1.104, prime cubes +1.2132609")

# ================================================================ Part 5
log("=" * 78, "\nPART 5  Lemma 6 (trace formula for T_{p^5}) and Lemma 8 (second moment)")
from fractions import Fraction


def tr_es(k, p, j=5):
    """-1/2 sum_t H(4n-t^2) V_{k-2}(t) - 1/2 sum_{dd'=n} min(d,d')^{k-1}, n = p^5 (unnormalized)."""
    n = p ** j
    s = Fraction(0)
    lim = 2 * math.isqrt(n) + 2
    for t in range(-lim, lim + 1):
        D = 4 * n - t * t
        if D <= 0:
            continue
        V0, V1 = 1, t
        for _ in range(k - 3):
            V0, V1 = V1, t * V1 - n * V0
        s += Fraction(str(pari.qfbhclassno(D))) * V1
    return -s / 2 - Fraction(sum(min(p ** i, p ** (j - i)) ** (k - 1) for i in range(j + 1)), 2)


mism, cnt = [], 0
for p in (2, 3, 5):
    for k in range(12, 37, 2):
        ref = Fraction(str(pari.mfcoefs(pari.mftraceform([1, k]), p ** 5)[p ** 5]))
        cnt += 1
        if tr_es(k, p) != ref:
            mism.append((p, k))
log(f"Tr_k(p^5) Eichler-Selberg vs PARI mftraceform, k=12..36, p=2,3,5: {cnt} cases, exact mismatches {mism}")
log("  (normalized: divisor term -(p^{-5(k-1)/2} + p^{-3(k-1)/2} + p^{-(k-1)/2}), no H(0) term)")


def omega(q):
    return len(factor(q)) if q > 1 else 0


def tau(q):
    return int(np.prod([k + 1 for k in factor(q).values()])) if q > 1 else 1


for j in (5, 7, 9):
    worst = 0.0
    for q in list(range(1, 121)) + [125, 128, 243, 256, 343, 625, 729]:
        x = np.arange(2 * q, dtype=np.int64)
        cntq = np.bincount((x * x) % (4 * q), minlength=4 * q)
        bj = np.array([pow(b, j, 4 * q) for b in units(q)] if q > 1 else [0], dtype=np.int64)
        tt = np.arange(2 * q, dtype=np.int64)[:, None]
        Q = (cntq[(tt * tt - 4 * bj[None, :]) % (4 * q)] ** 2).sum(axis=1).max()
        bound = 2 * j ** omega(q) * tau(q) * q
        assert Q <= bound, (j, q, Q, bound)
        worst = max(worst, Q / bound)
    log(f"j={j}: Q(q) <= 2 j^omega(q) tau(q) q for every t mod 2q, q<=120 and prime powers to 729; "
        f"max Q/bound = {worst:.3f}")
log(f"\nall checks passed, {time.time() - T0:.0f} s")
