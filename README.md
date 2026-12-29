# Prime-Power Murmurations in the Weight Aspect (Lean 4 & Numerics)

Lean 4 + Mathlib formalization and numerical verification scripts for the manuscript *Murmurations of Hecke eigenvalues at prime powers in the weight aspect*, covering all exponents $j \ge 1$, the unconditional pairwise injectivity of $j \mapsto \nu_j$, and the holomorphic half of Hua–Mok Conjecture 2.2.

## Superseded Preprints (Zenodo)

| Exponent | Title | Zenodo DOI |
| :--- | :--- | :--- |
| $j = 2$ (squares) | *Murmurations of Hecke eigenvalues at prime squares in the weight aspect* | [doi:10.5281/zenodo.23932824](https://doi.org/10.5281/zenodo.23932824) ([separate Lean repo](https://github.com/gifgaf0/prime-square-murmurations), code [doi:10.5281/zenodo.23631453](https://doi.org/10.5281/zenodo.23631453)) |
| $j = 3$ (cubes) | *Murmurations of Hecke eigenvalues at prime cubes in the weight aspect* | [doi:10.5281/zenodo.24148262](https://doi.org/10.5281/zenodo.24148262) |
| Odd $j \ge 3$ | *Murmurations of Hecke eigenvalues at odd prime powers in the weight aspect* | [doi:10.5281/zenodo.25427612](https://doi.org/10.5281/zenodo.25427612) |
| Even $j \ge 4$ & all $j \ge 1$ | *Murmurations of Hecke eigenvalues at even prime powers in the weight aspect, and the injectivity of $j \mapsto \nu_j$* | [doi:10.5281/zenodo.25546872](https://doi.org/10.5281/zenodo.25546872) |

## Lean Libraries

Built with `leanprover/lean4:v4.36.0-rc1` and `mathlib4` at commit `64fa0ec729a582e831181e61b95941f69a967587`. Every verified declaration depends only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and contains zero `sorry`.

- **`PrimeCubeMurmurations/`** — Shared local arithmetic, Kloosterman/Gauss sums, stopping of levels (`Bsum_vanish_general`), second-moment bounds, and the $j = 3$ formalization (**105** declarations in `axioms.log`, **6** rate declarations in `axioms_rate.log`, **8** squares second-moment declarations in `axioms_squares.log`).
- **`OddPowerMurmurations/`** — Odd prime-power formalization: levels, Teichmüller top levels, point-mass identification, and conditional Theorem A with explicit GRH and trace-formula hypotheses (**140** declarations in `build_and_axioms_odd.log`; **259** total across Cube/Odd/Squares-second-moment).
- **`EvenPowerMurmurations/`** — Even prime powers, curve point counts, gcd collapse, self-contained $t = 0$ ordered $\pi/4$ limit, and complete weight separation (10 modules, **87** axiom-checked declarations in `AxiomsEven.lean` / `axioms_even.log`):
  - `TZero.lean`: $t = 0$ reduction of every even $j = 2m$ to $j = 2$.
  - `CyclotomicParity.lean`: prime-power cyclotomic non-vanishing lemma.
  - `PrimeSeparation.lean`: $\chi^2$ Fourier coefficient identity and $q = 2, b \ge 2$ separation.
  - `ExactValues.lean`: exact Kloosterman weights at levels $4$, $16$, and $\ell^2$.
  - `TopLevel.lean`: non-vanishing and support separation at level $\ell^2$ for odd $\ell$.
  - `Separation.lean`: odd-$q$ separation and the headline theorem `Bsum_separate_all` for all $j \ne j' \ge 1$.
  - `SecondMomentEven.lean`: local $2$-adic second-moment bound `Qlocj_le_all` for every $j \ge 1$.
  - `CurveFour.lean`: $\mathbb{F}_\ell$-point-count identity `card_quartic_eq` relating $Y^2 = t^2 - 4X^4$ to $y^2 = x^3 - 4t^2 x$.
  - `GcdCollapse.lean`: fibre counts, affine curve point counts, and parity equivalence for $d = \gcd(j, \ell - 1)$ (8 declarations).
  - `PiOverFour.lean`: self-contained Dirichlet-convolution proof of `Wj_two_zero_eq_wA` and `tendsto_sum_Wj_even_zero` ($\sum_{c \le C} W^{(2m)}(c, 0) \to \pi/4$ for every $m \ge 1$, 2 declarations).

See [`README_EVEN.md`](README_EVEN.md) for module-by-module details on `EvenPowerMurmurations`.

## Quick Verification

```bash
# Fetch precompiled Mathlib oleans (recommended)
lake exe cache get

# Build EvenPowerMurmurations, check all 87 axioms, and run plain-Python checks
./check.sh

# Build all three Lean libraries (PrimeCubeMurmurations, OddPowerMurmurations, EvenPowerMurmurations)
lake build
```

## Numerical Verification (`numerics/`)

- `numerics/verify_even_j.py` (PARI/GP via `cypari2`) & `numerics/verify_even_j.log`
- `numerics/verify_even_j_extra.py` (plain Python) & `numerics/verify_even_j_extra.log`
- `numerics/verify_structure.py` & `numerics/verify_structure.log` (Section 6 curve/trace identities)
- `numerics/conj22_and_trace_checks.py`, `numerics/conj22_decomposition.py`, `numerics/conj22_ratios.csv`, & logs (Theorem E / Appendix A)
- `numerics/j4_end_to_end_2026-12-28.md` ($j = 4$ end-to-end statistic table on $[0.5, 4]$)
- `numerics/cubes_and_odd/code/` & `numerics/cubes_and_odd/logs/` ($j = 3$ and odd-$j$ local, analytic, and point-mass checks)

## License

MIT License (see [`LICENSE`](LICENSE)).
