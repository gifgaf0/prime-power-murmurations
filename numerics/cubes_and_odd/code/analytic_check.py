"""End-to-end checks of the analytic side for prime cubes (Theorem A3).

Statistic (same normalization as the squares paper, p^2 -> p^3):
  M3(K) = sqrt(N) sum_p log p Phi(p^3/N) sum_k h(k) i^k Tr_k(p^3)  /  (sum_p log p Phi(p^3/N) * D_K)
Prop 1' (derived): for p^(3/2) ~ K,
  V3(p) = (K-1)/(K-7) / (2 zeta(2) Hhat0(0)) * sum_{|t|<2p^1.5} L(1, t^2-4p^3) cos((K-1) phi_t) Hhat0(sigma phi_t),
  phi_t = arcsin(t / 2p^1.5), L(1, D) = pi H(|D|) / sqrt|D|.
Main term (derived): (1/(2 zeta(2) Hhat0(0))) sum_t f3(t) J_K(t) / J(0),
  J_K(t) = 2 int psi3(x) cos(2 pi t x) Hhat0(kappa t x) dx,  kappa = 2 pi sigma/(K-1),  psi3(x) = Phi(x^-2) x^(-5/3).
"""
import sys, math, time, os
import numpy as np
sys.path.insert(0, '.')
from f3 import f3, pari
from poisson import Phi, psi3, BUMPS

ZETA2 = math.pi ** 2 / 6
V = np.linspace(-1, 1, 8001)[1:-1]
DV = V[1] - V[0]
H0V = np.exp(-1 / (1 - V ** 2))


def Hhat_direct(eta):
    eta = np.atleast_1d(np.asarray(eta, float))
    out = np.empty(eta.size)
    for s in range(0, eta.size, 2000):
        e = eta[s:s + 2000]
        out[s:s + 2000] = (H0V[None, :] * np.cos(e[:, None] * V[None, :])).sum(axis=1) * DV
    return out


ETA_MAX, STEP = 800.0, 0.01
_grid = np.arange(0, ETA_MAX + STEP, STEP)
_f, _d = [], []
for s in range(0, _grid.size, 1000):
    e = _grid[s:s + 1000]
    _f.append((H0V[None, :] * np.cos(e[:, None] * V[None, :])).sum(axis=1) * DV)
    _d.append(-(H0V[None, :] * V[None, :] * np.sin(e[:, None] * V[None, :])).sum(axis=1) * DV)
_f, _d = np.concatenate(_f), np.concatenate(_d)


def Hhat(eta):
    """Cubic Hermite interpolation of Hhat0 (even); 0 beyond ETA_MAX (|Hhat0| < 1e-15 there)."""
    e = np.abs(np.asarray(eta, float))
    out = np.zeros(e.shape)
    ok = e < ETA_MAX
    x = e[ok] / STEP
    i = np.floor(x).astype(int); u = x - i
    h00 = 2 * u**3 - 3 * u**2 + 1; h10 = u**3 - 2 * u**2 + u; h01 = -2 * u**3 + 3 * u**2; h11 = u**3 - u**2
    out[ok] = h00 * _f[i] + h10 * STEP * _d[i] + h01 * _f[i + 1] + h11 * STEP * _d[i + 1]
    return out


H0HAT0 = float(Hhat(0.0))


def h(k, K, sigma):
    z = (k - K) / sigma
    return np.where(np.abs(z) < 1, np.exp(-1 / np.maximum(1 - z * z, 1e-300)), 0.0)


def dimS(k):
    return (k // 12 - 1) if k % 12 == 2 else k // 12


def prop1_check(K=2000, theta=0.9, bump="[8,10]"):
    """Direct sum over even k of h(k) i^k Tr_k(p^3) against Prop 1'."""
    a, b = BUMPS[bump]
    sigma = K ** theta
    N = ((K - 1) / (4 * math.pi)) ** 2
    ks = np.arange(int(K - sigma) + 1, int(K + sigma) + 1)
    ks = ks[(ks % 2 == 0) & (ks >= 4)]
    hk = h(ks, K, sigma)
    DK = float((hk * np.array([dimS(int(k)) for k in ks])).sum())
    ik = np.where(ks % 4 == 0, 1.0, -1.0)
    ps = [int(p) for p in pari.primes([int((a * N) ** (1 / 3)) + 1, int((b * N) ** (1 / 3))])]
    worst = 0
    for p in ps:
        n = p ** 3; sq = p ** 1.5
        T = int(2 * sq)
        ts = np.arange(-T, T + 1)
        ts = ts[ts * ts < 4 * n]
        Hs = np.array([float(pari.qfbhclassno(4 * n - int(t) * int(t))) for t in ts])
        alpha = np.arccos(ts / (2 * sq))                       # U_{k-2}(cos alpha) = sin((k-1)alpha)/sin alpha
        U = np.sin((ks[:, None] - 1) * alpha[None, :]) / np.sin(alpha)[None, :]
        tr = -(U * Hs[None, :]).sum(axis=1) / (2 * sq)
        tr -= p ** (-1.5 * (ks - 1)) + p ** (-0.5 * (ks - 1))  # divisor terms, unitary normalization
        direct = math.sqrt(N) * float((hk * ik * tr).sum()) / DK
        phi = np.arcsin(ts / (2 * sq))
        L1 = math.pi * Hs / np.sqrt(4 * n - ts.astype(float) ** 2)
        formula = (K - 1) / (K - 7) / (2 * ZETA2 * H0HAT0) * float((L1 * np.cos((K - 1) * phi) * Hhat(sigma * phi)).sum())
        worst = max(worst, abs(direct - formula))
        print(f"   p={p}: direct {direct:+.12f}  Prop 1' {formula:+.12f}")
    return worst


_F3 = {}
def F3(t):
    t = abs(int(t))
    if t not in _F3: _F3[t] = f3(t, 5000)
    return _F3[t]


def JK_table(a, b, T, kappa):
    width = a ** -0.5 - b ** -0.5
    n = int(40 * (T + 50) * width) + 4001
    x = np.linspace(b ** -0.5, a ** -0.5, n)
    w = psi3(x, a, b) * (x[1] - x[0])
    out = np.empty(T + 1)
    for s in range(0, T + 1, 100):
        tt = np.arange(s, min(s + 100, T + 1))
        out[s:s + tt.size] = 2 * (w[None, :] * np.cos(2 * np.pi * tt[:, None] * x[None, :]) * Hhat(kappa * tt[:, None] * x[None, :])).sum(axis=1)
    return out


def main_term(a, b, kappa, T):
    J0 = JK_table(a, b, 0, 0.0)[0] / H0HAT0        # J(0) itself: JK_table at kappa = 0 carries a factor Hhat0(0)
    JK = JK_table(a, b, T, kappa)
    tot = F3(0) * JK[0] + 2 * sum(F3(t) * JK[t] for t in range(1, T + 1))
    return tot / (2 * ZETA2 * H0HAT0 * J0)


def statistic(K, theta=0.9, bump="[8,10]", every=1):
    a, b = BUMPS[bump]
    sigma = K ** theta
    N = ((K - 1) / (4 * math.pi)) ** 2
    ps = [int(p) for p in pari.primes([int((a * N) ** (1 / 3)) + 1, int((b * N) ** (1 / 3))])][::every]
    num_M = num_A = den = 0.0
    resid = []
    for p in ps:
        n = p ** 3; sq = p ** 1.5
        wgt = math.log(p) * float(Phi(np.array([n / N]), a, b)[0])
        tmax = min(int(2 * sq * math.sin(min(ETA_MAX / sigma, math.pi / 2))), int(2 * sq) - 1)
        ts = np.arange(-tmax, tmax + 1)
        ts = ts[ts * ts < 4 * n]
        phi = np.arcsin(ts / (2 * sq))
        hh = Hhat(sigma * phi)
        keep = np.abs(hh) > 1e-16
        ts, phi, hh = ts[keep], phi[keep], hh[keep]
        Hs = np.array([float(pari.qfbhclassno(4 * n - int(t) * int(t))) for t in ts])
        L1 = math.pi * Hs / np.sqrt(4 * n - ts.astype(float) ** 2)
        f = np.array([F3(t) for t in ts])
        c = (K - 1) / (K - 7) / (2 * ZETA2 * H0HAT0)
        osc = np.cos((K - 1) * phi) * hh
        Vp, Ap = c * float((L1 * osc).sum()), c * float((f * osc).sum())
        num_M += wgt * Vp; num_A += wgt * Ap; den += wgt
        resid.append((wgt, Vp - Ap))
    w = np.array([r[0] for r in resid]); d = np.array([r[1] for r in resid])
    Mv, Av = num_M / den, num_A / den
    dbar = float((w * d).sum() / w.sum())                                 # weighted mean (audit fix)
    se = math.sqrt(float((w ** 2 * (d - dbar) ** 2).sum())) / den        # scatter of per-prime residuals
    kappa = 2 * math.pi * sigma / (K - 1)
    T = int(min(4500, 3 * ETA_MAX / max(kappa * b ** -0.5, 1e-9)))
    mt = main_term(a, b, kappa, T)
    return len(ps), Mv, Av, se, mt, kappa


if __name__ == "__main__":
    what = sys.argv[1]
    if what == "prop1":
        print("Prop 1' against the direct weight sum, K = 2000, theta = 0.9, Phi on [8,10]")
        print("   max |difference|:", prop1_check())
    elif what == "table":
        theta = float(sys.argv[2]) if len(sys.argv) > 2 else 0.9      # e.g. "table 0.95"
        print(f"theta = {theta}, bump [8,10]")
        print("K, primes, M3(K), A3(K), M-A +- se (z), main term, A - main, kappa", flush=True)
        for K, every in [(10 ** 4, 1), (3 * 10 ** 4, 1), (10 ** 5, 1), (3 * 10 ** 5, 1), (10 ** 6, 1), (3 * 10 ** 6, 1)]:
            t0 = time.time()
            n, Mv, Av, se, mt, kappa = statistic(K, theta=theta, every=every)
            print(f"{K:>8} {n:>4} {Mv:+.4f} {Av:+.4f} {Mv-Av:+.4f} +- {se:.4f} ({(Mv-Av)/se if se else 0:+.1f}) "
                  f"{mt:+.4f} {Av-mt:+.4f} kappa={kappa:.2f}  [{time.time()-t0:.0f}s]", flush=True)
    elif what == "limit":
        a, b = BUMPS["[8,10]"]
        for kappa in [0.1, 0.03, 0.01, 0.003, 0.0]:
            print(f"kappa={kappa}: main term {main_term(a, b, kappa, 4500):+.9f}", flush=True)


def main_terms_for_table(Ks, theta=0.9, bump="[8,10]"):
    a, b = BUMPS[bump]
    for K in Ks:
        sigma = K ** theta
        kappa = 2 * math.pi * sigma / (K - 1)
        T = int(min(4500, 3 * ETA_MAX / max(kappa * b ** -0.5, 1e-9)))
        print(f"K={K}: kappa={kappa:.3f}  main term {main_term(a, b, kappa, T):+.5f}", flush=True)
    for kappa in [0.1, 0.03, 0.01, 0.003, 0.0]:
        print(f"kappa={kappa}: main term {main_term(a, b, kappa, 4500):+.9f}", flush=True)
