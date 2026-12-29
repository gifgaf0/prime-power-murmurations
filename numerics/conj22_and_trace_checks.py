#!/usr/bin/env python3
"""
conj22_and_trace_checks.py  --  numerical checks for the odd-power murmurations paper
(Matthew Gifford).  Needs cypari2 (PARI/GP >= 2.15) and numpy.  Run:  python3 conj22_and_trace_checks.py

Part A  Hua-Mok eq. (2.6) for the level-one holomorphic weight family:
  A1  exact Eichler-Selberg Tr_k(P^2) vs Hecke matrices (mfheckemat) and PARI mftraceform
  A2  t = 0 term H(4P^2) = (P+1-chi_{-4}(P))/2 ;  Zagier H(N) = sqrt(N)/pi * L(1,-N) checked with PARI lfun ;
      cancellation identity H(4P^2-t^2) U_{k-2}(t/2P)/(2P) = (1/pi) L(1,Delta) sin((k-1)alpha_t)
  A3  explicit bounds used in the proof: |L(1,Delta)| <= (2+log|D0|)(1+log f)^2 ;
      sum_{0<|t|<2P} 1/|sin 2alpha_t| <= (4/sqrt3) P (3+log P)
  A4  |T_C(P^2)| against H + P log^4 P, and R_{>=2}/(M_C C^{1/2}) for K up to 10^4
Part B  TraceFormulaPj (normalized Eichler-Selberg at n = p^j, j odd) at j = 3, 5, 7
Part C  Parseval / sign spot checks for B^{(j)}(c;u) = phi(c)^{-1} sum_b S(u^2 b^j, 1; c)
Conventions: lambda_f(n) = a_f(n)/n^{(k-1)/2};  C = N(K) = ((K-1)/(4 pi))^2 (BBLD);  E = [a,b];
W = {(k,f): k = 2 delta mod 4, |k-K| <= H, f in H_k(1)};  H = floor(K^theta).
"""
import math, sys, time
from fractions import Fraction
import numpy as np
import cypari2

pari = cypari2.Pari()
pari.allocatemem(1 << 30)
FAIL = []
def check(cond, msg):
    print(("  PASS  " if cond else "  FAIL  ") + msg)
    if not cond: FAIL.append(msg)

# ---------------------------------------------------------------- class numbers
_HF, _Hf = {}, {}
def Hfrac(N):
    """Hurwitz class number H(N) as a Fraction, with H(0) = -1/12."""
    v = _HF.get(N)
    if v is None:
        if N == 0: v = Fraction(-1, 12)
        elif N % 4 in (1, 2): v = Fraction(0)
        else: v = Fraction(str(pari.qfbhclassno(N)))
        _HF[N] = v
    return v
def Hflt(N):
    v = _Hf.get(N)
    if v is None:
        v = float(Hfrac(N)); _Hf[N] = v
    return v

def isqrt(n): return math.isqrt(n)
def divisors(n): return [int(d) for d in pari.divisors(n)]

def trace_ES(k, n):
    """Exact Tr(T_n | S_k(1)), k >= 4 even, Eichler-Selberg (Zagier form, H(0) = -1/12)."""
    s = 0
    tm = isqrt(4 * n)
    for t in range(-tm, tm + 1):
        D = 4 * n - t * t
        u0, u1 = 0, 1                     # u_m = (rho^m - rhobar^m)/(rho - rhobar)
        for _ in range(k - 2): u0, u1 = u1, t * u1 - n * u0
        s += u1 * Hfrac(D)                # u1 = u_{k-1} = P_k(t, n)
    hyp = sum(min(d, n // d) ** (k - 1) for d in divisors(n))
    return -Fraction(s) / 2 - Fraction(hyp, 2)

def dimS(k):
    if k < 4 or k % 2: return 0
    return k // 12 + (0 if k % 12 == 2 else 1) - 1

_mf = {}
def hecke_trace_pj(k, p, j):
    """Tr T_{p^j} on S_k(1) from the Hecke matrix of T_p (no class numbers)."""
    if dimS(k) == 0: return 0
    if k not in _mf: _mf[k] = pari.mfinit([1, k], 1)
    Tp = pari.mfheckemat(_mf[k], p)
    I = pari.matid(dimS(k))
    a, b = I, Tp                          # T_{p^0}, T_{p^1}
    for _ in range(j - 1): a, b = b, Tp * b - (p ** (k - 1)) * a
    return int(pari.trace(b if j >= 1 else a))

def mftrace(k, n):
    return int(pari.mfcoef(pari.mftraceform([1, k]), n))

t0 = time.time()
print("PARI", pari.version(), " numpy", np.__version__, " python", sys.version.split()[0])

# ============================================================== A1
print("\n=== A1  Tr_k(P^2): Eichler-Selberg (exact) vs Hecke matrices vs mftraceform ===")
cnt = bad = 0
for P in [2, 3, 5, 7, 11, 13]:
    for k in range(4, 62, 2):
        es = trace_ES(k, P * P)
        hk = hecke_trace_pj(k, P, 2)
        mt = mftrace(k, P * P)
        cnt += 1
        if not (es == hk == mt): bad += 1; print("   mismatch P=%d k=%d: ES=%s hecke=%s mftrace=%s" % (P, k, es, hk, mt))
check(bad == 0, "Tr_k(P^2) exact agreement in %d cases (P in {2,3,5,7,11,13}, k = 4..60 even, incl. dim 0)" % cnt)
# normalized form used in the paper (P odd): identity + hyperbolic + elliptic
mx = 0.0
for P in [3, 5, 7, 11, 13, 101]:
    for k in [12, 16, 24, 38, 50]:
        tot = float(trace_ES(k, P * P)) / P ** (k - 1)
        ell = sum(Hflt(4*P*P - t*t) * math.sin((k-1)*math.acos(t/(2*P))) / math.sin(math.acos(t/(2*P)))
                  for t in range(-2*P + 1, 2*P))
        rhs = -ell / (2 * P) + (k - 1) / (12 * P) - 0.5 - P ** (1.0 - k)
        mx = max(mx, abs(tot - rhs))
check(mx < 1e-9, "normalized Lemma 1: Tr_k(P^2)/P^(k-1) = -(1/2P) sum H U_{k-2} + (k-1)/(12P) - 1/2 - P^(1-k)   (max err %.1e)" % mx)

# ============================================================== A2
print("\n=== A2  t = 0 term, Zagier L(1,Delta), cancellation identity ===")
ok = all(Hfrac(4*p*p) == Fraction(p + 1 - int(pari.kronecker(-4, p)), 2) for p in map(int, pari.primes(200)[1:]))
check(ok, "H(4P^2) = (P + 1 - chi_{-4}(P))/2 for the 199 odd primes P < 1225")
okU = all(round(math.sin((k-1)*math.pi/2)) == -(-1)**((k % 4)//2) for k in range(4, 400, 2))
check(okU, "U_{k-2}(0) = -(-1)^delta for k = 2 delta mod 4 (k = 4..398)")

_L0 = {}
def L1chi(D0):
    if D0 not in _L0: _L0[D0] = float(pari.lfun(pari.lfuncreate(D0), 1))
    return _L0[D0]
def L1Delta(Delta):
    """Zagier's L(1,Delta) for a (possibly non-fundamental) discriminant Delta < 0, from L(1,chi_D0)."""
    D0 = int(pari.coredisc(Delta)); f = isqrt(Delta // D0)
    B = 0.0
    for d in divisors(f):
        mu = int(pari.moebius(d))
        if mu == 0: continue
        B += mu * int(pari.kronecker(D0, d)) / d * float(pari.sigma(f // d, -1))
    return L1chi(D0) * B, D0, f
mxZ = mxC = 0.0; nZ = 0
for P in [3, 5, 7, 11, 31, 101]:
    for t in range(-2*P + 1, 2*P):
        Delta = t*t - 4*P*P
        L, D0, f = L1Delta(Delta)
        H = Hflt(-Delta)
        mxZ = max(mxZ, abs(H - math.sqrt(-Delta) / math.pi * L) / max(H, 1)); nZ += 1
        al = math.acos(t / (2*P))
        for k in [12, 30, 102, 1002]:
            lhs = H * (math.sin((k-1)*al) / math.sin(al)) / (2*P)
            rhs = L * math.sin((k-1)*al) / math.pi
            mxC = max(mxC, abs(lhs - rhs))
check(mxZ < 1e-10, "Zagier H(4P^2-t^2) = sqrt(4P^2-t^2)/pi * L(1,t^2-4P^2), L from PARI lfun x B_f(1): %d (P,t) pairs, max rel err %.1e" % (nZ, mxZ))
check(mxC < 1e-10, "cancellation H U_{k-2}/(2P) = (1/pi) L(1,Delta) sin((k-1)alpha_t), k in {12,30,102,1002}: max err %.1e" % mxC)

# ============================================================== A3
print("\n=== A3  explicit bounds used in the proof ===")
worst = 0.0; worstL = 0.0; n3 = 0
for P in [101, 499, 1009, 2003]:
    for t in range(-2*P + 1, 2*P):
        Delta = t*t - 4*P*P
        L = math.pi * Hflt(-Delta) / math.sqrt(-Delta)
        D0 = int(pari.coredisc(Delta)); f = isqrt(Delta // D0)
        bnd = (2 + math.log(abs(D0))) * (1 + math.log(f)) ** 2
        worst = max(worst, L / bnd); worstL = max(worstL, L / math.log(P) ** 3); n3 += 1
check(worst <= 1.0, "|L(1,Delta)| <= (2+log|D0|)(1+log f)^2 for all %d (P,t), P in {101,499,1009,2003}: max ratio %.3f" % (n3, worst))
print("        (max L(1,Delta)/(log P)^3 over the same set: %.3f)" % worstL)
worstD = 0.0
for P in map(int, pari.primes(400)[1:]):
    t = np.arange(1, 2*P); al = np.arccos(t / (2.0*P))
    s = 2 * np.sum(1.0 / np.abs(np.sin(2*al)))
    worstD = max(worstD, s / (4/math.sqrt(3) * P * (3 + math.log(P))))
check(worstD <= 1.0, "sum_{0<|t|<2P} 1/|sin 2 alpha_t| <= (4/sqrt3) P (3 + log P), odd primes P < 2750: max ratio %.3f" % worstD)

# ============================================================== A4
print("\n=== A4  T_C(P^2) and R_{>=2}/(M_C C^{1/2}) ===")
def window(K, H, delta):
    return np.array([k for k in range(max(4, K - H), K + H + 1) if k % 4 == (2*delta) % 4], dtype=np.int64)

def TC(n, ks, direct=False):
    """T_C(n) = sum_{k in window} Tr_k(n)/n^{(k-1)/2} from Eichler-Selberg; returns (total, pieces)."""
    rn = math.sqrt(n)
    # hyperbolic: -(1/2) sum_{dd'=n} (min(d,d')/sqrt n)^{k-1}
    hyp = 0.0
    for d in divisors(n):
        r = min(d, n // d) / rn
        hyp += -0.5 * np.sum(r ** (ks - 1.0))
    sq = isqrt(n) ** 2 == n
    ident = np.sum((ks - 1.0) / (12 * rn)) if sq else 0.0
    tm = isqrt(4*n - 1)
    ts = np.arange(-tm, tm + 1)
    Hs = np.array([Hflt(4*n - int(t)*int(t)) for t in ts])
    al = np.arccos(ts / (2*rn))
    M = len(ks); k0 = ks[0]
    if direct:
        S = np.sin(np.outer(ks - 1.0, al)).sum(axis=0)
    else:
        s2 = np.sin(2*al)
        S = np.where(np.abs(s2) > 1e-9,
                     np.sin((k0 - 1 + 2*(M - 1)) * al) * np.sin(2*M*al) / np.where(np.abs(s2) > 1e-9, s2, 1.0),
                     0.0)
        small = np.abs(s2) <= 1e-9
        if small.any():
            S[small] = np.sin(np.outer(ks - 1.0, al[small])).sum(axis=0)
    terms = -Hs * S / np.sin(al) / (2*rn)
    t0mask = ts == 0
    return ident + hyp + terms.sum(), dict(ident=ident, hyp=hyp, t0=terms[t0mask].sum(), ell=terms[~t0mask].sum(), S=S, al=al)

# self-test of the window sum against exact traces at small K
K, H, dl = 60, 30, 0
ks = window(K, H, dl)
for n in [9, 25, 49, 27, 32, 121]:
    ex = sum(float(trace_ES(int(k), n)) / n ** ((k - 1) / 2) for k in ks)
    a, _ = TC(n, ks); b, _ = TC(n, ks, direct=True)
    check(abs(a - ex) < 1e-8 and abs(b - ex) < 1e-8, "window sum T_C(%d) (K=60,H=30): closed form %.10f, direct %.10f, exact %.10f" % (n, a, b, ex))

E = (1.0, 2.0); THETA = 0.9
rows = []
print("\n  E = [%g,%g], H = floor(K^%.2f), C = ((K-1)/4pi)^2" % (E[0], E[1], THETA))
print("  %6s %2s %5s %9s %9s | %10s %10s %10s | %8s %8s | %8s %8s" % (
      "K", "d", "H", "M_C", "C", "R2/MvC", "R>=3/MvC", "R>=2/MvC", "K*R2/MvC", "K^1/3*R3", "max|TC|/", "triv m>=3"))
print("  %6s %2s %5s %9s %9s | %10s %10s %10s | %8s %8s | %8s %8s" % ("", "", "", "", "", "", "", "", "", "", "(H+Plog4)", "/MvC"))
for K in [200, 300, 500, 1000, 2000, 3000, 5000, 7000, 10000]:
    H = int(math.floor(K ** THETA))
    C = ((K - 1) / (4*math.pi)) ** 2
    lo, hi = E[0]*C, E[1]*C
    pm = []                                   # (P, m) with P^m/C in E, m >= 2
    m = 2
    while 2 ** m <= hi:
        for P in map(int, pari.primes([math.floor(lo ** (1/m)) - 1, math.ceil(hi ** (1/m)) + 1])):
            if lo <= P ** m <= hi: pm.append((P, m))
        m += 1
    for dl in (0, 1):
        ks = window(K, H, dl)
        MC = int(sum(dimS(int(k)) for k in ks))
        R2 = R3 = triv3 = 0.0; worstT = 0.0; worstS = 0.0
        for (P, m) in pm:
            n = P ** m
            v, pc = TC(n, ks)
            if m == 2:
                R2 += math.log(P) * v
                worstT = max(worstT, abs(v) / (H + P * math.log(P) ** 4))
                nz = pc["al"] != math.pi/2
                worstS = max(worstS, float(np.max(np.abs(pc["S"][nz]) / np.minimum(len(ks), 1/np.abs(np.sin(2*pc["al"][nz]))))))
            else:
                R3 += math.log(P) * v
                triv3 += (m + 1) * MC * math.log(P)
        den = MC * math.sqrt(C)
        r2, r3 = R2/den, R3/den
        rows.append((K, dl, H, MC, C, len([x for x in pm if x[1]==2]), len([x for x in pm if x[1]>2]), R2, R3, r2, r3, r2+r3, worstT, triv3/den, worstS))
        print("  %6d %2d %5d %9d %9.0f | %10.3e %10.3e %10.3e | %8.3f %8.3f | %8.4f %8.4f" % (
              K, dl, H, MC, C, r2, r3, r2+r3, K*r2, K**(1/3)*r3, worstT, triv3/den))
check(all(r[14] <= 1 + 1e-9 for r in rows), "Dirichlet-kernel step |sum_r sin((k0-1+4r)alpha_t)| <= min(M, 1/|sin 2alpha_t|) for every (K, delta, P, t) above")
check(all(r[12] < 1 for r in rows), "|T_C(P^2)| < H + P log^4 P for every P^2/C in E, every K and delta (max ratio %.4f)" % max(r[12] for r in rows))
big = [r for r in rows if r[0] >= 1000]
check(all(abs(r[11]) < 0.05 for r in big), "|R_{>=2}|/(M_C C^{1/2}) < 0.05 for all K >= 1000 (max %.2e at K=10^4: %.2e)" % (
      max(abs(r[11]) for r in big), max(abs(r[11]) for r in rows if r[0] == 10000)))
with open("conj22_ratios.csv", "w") as fh:
    fh.write("K,delta,H,M_C,C,n_P_m2,n_Pm_m3plus,R2,R3plus,R2_over_MCsqrtC,R3plus_over_MCsqrtC,R2plus_over_MCsqrtC,max_TC_over_H_plus_Plog4P,trivial_m3plus_bound_over_MCsqrtC\n")
    for r in rows: fh.write(",".join(str(x) for x in r[:14]) + "\n")

def Ucheb(n, x):
    """Chebyshev U_n(x) by the three-term recurrence U_{m+1} = 2x U_m - U_{m-1}."""
    a, b = 1.0, 2.0 * x
    if n == 0: return a
    for _ in range(n - 1): a, b = b, 2.0 * x * b - a
    return b

# ============================================================== B
print("\n=== B  TraceFormulaPj at n = p^j, j odd ===")
for j in (3, 5, 7):
    cnt = bad = 0; mxn = 0.0
    plist = [2, 3, 5, 7] if j == 3 else [2, 3, 5]
    for p in plist:
        n = p ** j
        for k in range(4, 42, 2):
            es = trace_ES(k, n); hk = hecke_trace_pj(k, p, j); mt = mftrace(k, n)
            cnt += 1
            if not (es == hk == mt): bad += 1; print("   mismatch j=%d p=%d k=%d" % (j, p, k))
            # the normalized Lean statement (Tr = normalized trace)
            Pj = math.sqrt(n)
            ell = sum(Hflt(4*n - t*t) * Ucheb(k - 2, t / (2*Pj))
                      for t in range(-isqrt(4*n - 1), isqrt(4*n - 1) + 1)) if n < 4000 else None
            if ell is not None:
                rhs = -ell / (2*Pj) - sum(p ** (-(j - 2*i) * (k - 1) / 2) for i in range((j + 1)//2))
                lhs = float(es) / n ** ((k - 1) / 2)
                mxn = max(mxn, abs(lhs - rhs) / max(1.0, abs(lhs)))
    check(bad == 0, "j=%d: exact Eichler-Selberg = Hecke-matrix trace = mftraceform coefficient, %d cases (p in %s, k = 4..40 even)" % (j, cnt, plist))
    check(mxn < 1e-8, "j=%d: normalized TraceFormulaPj RHS (Chebyshev U by recurrence, p^j < 4000) matches, max rel err %.1e" % (j, mxn))
check(trace_ES(2, 8) != 0, "k = 2 is excluded in TraceFormulaPj: the formula gives %s at (k,n) = (2,8) although S_2(1) = 0" % trace_ES(2, 8))

# ============================================================== C
print("\n=== C  Parseval / sign checks for B^{(j)}(c;u) ===")
def units(c): return [x for x in range(c) if math.gcd(x, c) == 1]
def Bvec(j, c):
    """B^{(j)}(c;u) for u = 0..c-1, as floats (imaginary part checked ~ 0)."""
    U = np.array(units(c)); inv = np.array([pow(int(x), -1, c) for x in U])
    out = np.zeros(c)
    for u in range(c):
        tot = 0j
        for b in U:
            m = (u*u*pow(int(b), j, c)) % c
            tot += np.exp(2j*np.pi*((m*U + inv) % c)/c).sum()
        assert abs(tot.imag) < 1e-8
        out[u] = tot.real / len(U)
    return out
def Gfac(c): return float(np.prod([1/(1 - q**-2.0) for q in map(int, pari.factor(c)[0])]))  # c^2 Gtc(c)

print("  Proof 3 (Teichmuller, c = l^2, j = l):")
for l in [3, 5, 7, 11, 13]:
    B = Bvec(l, l*l); Us = units(l*l)
    s2 = sum(B[u]**2 for u in Us); s1 = sum(B[u] for u in Us)
    check(abs(s2 - l**3) < 1e-6 and abs(s1) < 1e-8, "l=%2d: sum_units B^(l)(l^2;u)^2 = %.6f (l^3 = %d), sum_units B = %.1e, min_u B = %.4f" % (l, s2, l**3, s1, min(B[u] for u in Us)))
for l in [3, 5, 7]:
    others = [1] + [q for q in [3, 5, 7, 11] if q != l]
    z = max(np.max(np.abs(Bvec(q, l*l)[units(l*l)])) for q in others)
    check(z < 1e-9, "l=%d: B^(j)(l^2;u) = 0 for all units u, j in %s (max |B| %.1e)" % (l, others, z))
    nz = np.max(np.abs(Bvec(3*l if l != 3 else 9, l*l)[units(l*l)]))
    print("        but j = %d (divisible by l) has max_u |B^(j)(%d;u)| = %.4f  (not zero, as noted in the audit)" % (3*l if l != 3 else 9, l*l, nz))

print("  Proof 2 (prime level l, j odd, d = gcd(j, l-1)):")
nP = 0; badP = 0; negok = True
for j in (3, 5, 7):
    for l in map(int, pari.primes([3, 61])):
        if l == j: continue
        d = math.gcd(j, l - 1)
        y = Bvec(j, l) * (l - 1)                 # y_u = Bsum(u)
        Us = units(l)
        s1 = sum(y[u] for u in Us); s2 = sum((y[u] - 1)**2 for u in Us)
        nP += 1
        if not (abs(s1 - (l - 1)) < 1e-6 and abs(s2 - (l - 1)*(d - 1)*l*l) < 1e-5): badP += 1; print("   mismatch j=%d l=%d" % (j, l))
        mn = min(y[u] for u in Us)
        if d > 1 and not mn < 0: negok = False
        if d == 1 and not all(abs(y[u] - 1) < 1e-8 for u in Us): negok = False
check(badP == 0, "sum_units y_u = l-1 and sum_units (y_u-1)^2 = (l-1)(d-1)l^2 for j in {3,5,7}, primes 3 <= l <= 61, l != j (%d cases)" % nP)
check(negok, "min_u B^(j)(l;u) < 0 whenever d > 1, and y_u = 1 identically when d = 1 (same cases)")
print("  Witnesses B^(j)(c;m0) and T_j(c;m0) = B c^2 Gtc(c)/zeta(2):")
for (j, c, m0) in [(3, 7, 2), (3, 9, 2), (5, 11, 4), (5, 25, 6)]:
    B = Bvec(j, c)
    T = B[m0] * Gfac(c) / (math.pi**2/6)
    check(B[m0] < 0, "j=%d (c,m0)=(%d,%d): B = %.6f, T_j = %.6f, min_u B^(j)(%d;u) = %.6f" % (j, c, m0, B[m0], T, c, min(B[u] for u in units(c))))

print("\n%d failure(s).  total time %.1f s" % (len(FAIL), time.time() - t0))
sys.exit(1 if FAIL else 0)
