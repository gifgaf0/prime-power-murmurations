# Prime-Power Murmurations in the Weight Aspect (Lean 4)

Lean 4 + Mathlib formalization and numerical verification scripts for the prime-power murmuration series for level-one holomorphic cusp forms in the weight aspect, covering all exponents $j \ge 1$ and the unconditional pairwise injectivity of $j \mapsto \nu_j$.

## Preprints (Zenodo)

| Exponent | Title | Zenodo DOI |
| :--- | :--- | :--- |
| $j = 2$ (squares) | *Murmurations of Hecke eigenvalues at prime squares in the weight aspect* | [doi:10.5281/zenodo.23932824](https://doi.org/10.5281/zenodo.23932824) ([separate Lean repo](https://github.com/gifgaf0/prime-square-murmurations)) |
| $j = 3$ (cubes) | *Murmurations of Hecke eigenvalues at prime cubes in the weight aspect* | [doi:10.5281/zenodo.24148262](https://doi.org/10.5281/zenodo.24148262) |
| Odd $j \ge 3$ | *Murmurations of Hecke eigenvalues at odd prime powers in the weight aspect* | [doi:10.5281/zenodo.25427612](https://doi.org/10.5281/zenodo.25427612) |
| Even $j \ge 4$ & all $j \ge 1$ | *Murmurations of Hecke eigenvalues at even prime powers in the weight aspect, and the injectivity of $j \mapsto \nu_j$* | [doi:10.5281/zenodo.25546872](https://doi.org/10.5281/zenodo.25546872) |

## Lean Libraries

Built with `leanprover/lean4:v4.36.0-rc1` and `mathlib4` at commit `64fa0ec729a582e831181e61b95941f69a967587`.

- **`PrimeCubeMurmurations/`** — Shared local arithmetic, Kloosterman/Gauss sums, stopping of levels (`Bsum_vanish_general`), second-moment bounds, and the $j = 3$ formalization.
- **`OddPowerMurmurations/`** — Odd prime-power formalization (levels, Teichmüller top levels, conditional analytic framework with explicit GRH hypotheses).
- **`EvenPowerMurmurations/`** — Even prime powers and complete separation (8 modules, ~1,950 lines, **77 axiom-checked declarations** in `AxiomsEven.lean` depending only on `propext`, `Classical.choice`, and `Quot.sound`, zero `sorry`):
  - `TZero.lean`: $t = 0$ reduction of every even $j = 2m$ to $j = 2$.
  - `CyclotomicParity.lean`: prime-power cyclotomic non-vanishing lemma.
  - `PrimeSeparation.lean`: $\chi^2$ Fourier coefficient identity and $q = 2, b \ge 2$ separation.
  - `ExactValues.lean`: exact Kloosterman weights at levels $4$, $16$, and $\ell^2$.
  - `TopLevel.lean`: non-vanishing and support separation at level $\ell^2$ for odd $\ell$.
  - `Separation.lean`: odd-$q$ separation and the headline theorem `Bsum_separate_all` for all $j \ne j' \ge 1$.
  - `SecondMomentEven.lean`: local $2$-adic second-moment bound `Qlocj_le_all` for every $j \ge 1$.
  - `CurveFour.lean`: $\mathbb{F}_\ell$-point-count identity `card_quartic_eq` relating $Y^2 = t^2 - 4X^4$ to $y^2 = x^3 - 4t^2 x$.

See [`README_EVEN.md`](README_EVEN.md) for module-by-module details and [`axioms_even.log`](axioms_even.log) for the recorded axiom audit.

## Quick Verification

```bash
# Fetch precompiled Mathlib oleans (recommended)
lake exe cache get

# Build EvenPowerMurmurations, check all 77 axioms, and run plain-Python checks
./check.sh

# Optional: build all three Lean libraries
lake build
```

## Numerical Verification (`numerics/`)

- `numerics/verify_even_j.py` (PARI/GP via `cypari2`, ~12 min) and `numerics/verify_even_j.log`
- `numerics/verify_even_j_extra.py` (plain Python, a few seconds) and `numerics/verify_even_j_extra.log`

## License

MIT License (see [`LICENSE`](LICENSE)).
