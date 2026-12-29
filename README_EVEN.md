# EvenPowerMurmurations — the even-exponent layer (complete)

Drop these files into the merged archive (`murmurations_cubes/lean`, Lean v4.36.0-rc1,
Mathlib 64fa0ec): the folder `EvenPowerMurmurations/`, `EvenPowerMurmurations.lean`,
`AxiomsEven.lean`, and the `lakefile.toml` (it adds one `[[lean_lib]]`). Then

    lake build EvenPowerMurmurations
    lake env lean AxiomsEven.lean > axioms_even.log

**Status: all 10 files compile** (`TZero`, `CyclotomicParity`, `PrimeSeparation`, `ExactValues`,
`TopLevel`, `Separation`, `SecondMomentEven`, `CurveFour`, `GcdCollapse`, `PiOverFour`), and all
**87 declarations** listed in `AxiomsEven.lean` depend only on `propext`, `Classical.choice` and
`Quot.sound` (no `sorryAx`).

What stays outside this layer: the analytic pipeline (the odd-powers library's explicit-formula
hypotheses `PrimeSumsGRH` and `TruncationGRH` are kept as explicit hypotheses), the top levels `ℓⁿ`, `n ≥ 3` (Kloosterman sums mod `ℓⁿ`), the sharp `2`-adic root count, and the
`2`-isogeny between `y² = x³ − 4t²x` and `y² = x³ + 16t²x`.

## Step 1 (compiled)

| Lean name | Content |
|---|---|
| `card_zero_even`, `cnt_even_zero` | `cnt (2m) 0 = cnt 2 0` for every modulus (`α ↦ α (b^m)⁻¹`) |
| `ν_even_zero`, `δ_even_zero`, `Elocj_even_zero` | `ν, δ, E_p` at `t = 0` are those of `j = 2` |
| `sum_Bsum_even`, `Rsum_even_zero` | `Σ_u B^{(2m)}(c; u) = Σ_u B^{(2)}(c; u)` (`u ↦ u b^m`), any `c`, any character |
| `Rn_even_zero`, `Rcj_even_zero`, `Wj_even_zero`, `sum_Wj_even_zero` | `W^{(2m)}(c, 0) = W^{(2)}(c, 0)` for every `c` |
| `card_even_of_sum_pow_eq_zero` | a vanishing sum of `2^{b+1}`-th roots of unity has an even number of terms |

The identification `ν^{(2)}_0(q) = N_q(−4)`, `δ^{(2)}_0 = χ_{−4}` and the ordered limit
`Σ_{c ≤ C} W^{(2)}(c, 0) → π/4` are theorems of the prime-square formalization (`nuSum_two`,
`tendsto_sum_wA`), which is a separate Lean project, not in the merged archive. With
`sum_Wj_even_zero` they transfer to every even `j` once the two definitions of the `j = 2` weights are
linked (one lemma `Wj 2 0 c = G(c) φ(c)`, which needs that project in the same workspace).

## Step 2 (compiled) — prime-level separation

Setting: `ℓ` prime, `2^b ∣ ℓ − 1`, `b ≥ 2`, `χ` of exact order `2^b`, `ε = χ^{2^{b−1}}`.

| Lean name | Content |
|---|---|
| `sum_chi_kloost` | `Σ_z φ(z) S(zw, 1; ℓ) = φ⁻¹(w) g(φ)²`, every character `φ` |
| `sum_sq_fiber`, `sum_inv_pow` | `u ↦ u²` fibres; `Σ_b φ⁻¹(b^j) = (ℓ−1)[φ^j = 1]` |
| `inner_chiSq_Bsum` | `Σ_u χ(u)² Bsum(j; u) = (ℓ−1)([χ^j=1] g(χ)² + [(χε)^j=1] g(χε)²)`, any `χ`, any `ε` of order 2 |
| `low_val_ne_one`, `high_val_eq_one` | both indicators `0` if `2^b ∤ j`, both `1` if `2^b ∣ j'` |
| `gauss_sq_pair`, `jacobi_pair` | `g(χ)² + g(χε)² = g(χ²)(J(χ,χ) + J(χε,χε)) = 2 g(χ²) Σ_{x∈T} χ(x(1−x))` |
| `Tset_card_odd` | `#T` odd (`x ↦ 1 − x`, unique fixed point `1/2`) |
| `S_ne_zero` | the `T`-sum `≠ 0` (step 1 parity lemma) |
| `Bsum_separate` | `B^{(j)}(ℓ;·) ≠ B^{(j')}(ℓ;·)` when `2^b ∤ j`, `2^b ∣ j'` |
| `exists_prime_Bsum_separate`, `Bsum_separate_same_odd` | a separating prime exists; the case `2^a m` vs `2^b m` |

Two simplifications compared with the plan: the `χ²`-coefficient is computed with any character of
order 2 (no character group cyclicity, no choice of a character of order `gcd(j, ℓ−1)`), and the
parity of `#T` comes from the involution `x ↦ 1 − x` (no point count, no `ℓ ≡ 1 mod 4` needed).
Both identities were checked numerically at `ℓ = 13, 17, 29, 41, 97` (errors ≤ 3·10⁻⁷).

## Step 3 (compiled) — exact values at levels 4, 16 and ℓ²

`Bsum = φ(c) B`; `ψ` primitive, `ζ = ψ(1)`.

| Lean name | Content |
|---|---|
| `Bsum_four_even`, `Bsum_four_odd` | `B^{(j)}(4; u) = −2` (`j` even), `0` (`j` odd) |
| `Bsum_sixteen_sq_one`, `Bsum_sixteen_sq_nine` | `4 ∣ j`: `B^{(j)}(16; u) = ±4(ζ² + ζ¹⁴)` as `u² = 1` or `9` (`= 4√2 χ₈(u)` for `ψ = e(·/16)`) |
| `Bsum_sixteen_not_four_dvd` | `4 ∤ j`: `B^{(j)}(16; u) = 0` |
| `units16_sq_one_iff` | `u² = 1 ↔ u ≡ ±1 (mod 8)` |
| `kloost_zero_of_not_sq` | `S(m, 1; ℓ²) = 0` for non-squares `m` (`sq_of_local` + `kloost_local`) |
| `Bsum_two_l` | `B^{(2ℓ)}(ℓ²; u) = 2 B^{(ℓ)}(ℓ²; u)`, `ℓ` odd |

The 2-adic sums are evaluated by turning unit sums into sums over `{xy = 1}` and letting the kernel
compute the multiset of exponents of `ζ` (`decide +kernel`); the exponent multisets were checked
in Python first. `Bsum_two_l` uses that squaring is `2`-to-`1` onto the squares of the cyclic group
`(ZMod ℓ²)ˣ` and that non-squares contribute nothing.

## Step 4 (compiled) — top level `ℓ²` for `ℓ ∣ j`

| Lean name | Content |
|---|---|
| `kloost_teich`, `Bsum_mul_l` | `Σ_b S(u² b^{mℓ}, 1; ℓ²) = Σ_b Σ_v [(b^m v²)^ℓ = 1] ψ(2u (v^ℓ)⁻¹)` |
| `sum_units_psi_l2` | `Σ_{u unit} ψ(au) = 0` when `ℓa ≠ 0` |
| `fourier_top` | `Σ_u Bsum(mℓ; u) ψ(−2u) = φ(ℓ²) · #{(b,v) : (b^m v²)^ℓ = 1, v^ℓ = 1}` |
| `Bsum_top_l_ne_zero` | `B^{(mℓ)}(ℓ²; ·) ≢ 0` for every odd prime `ℓ` and every `m` |
| `Bsum_l_sq_separate` | `ℓ ∤ j`, `ℓ ∣ j'` ⟹ `B^{(j)}(ℓ²; ·) ≠ B^{(j')}(ℓ²; ·)` |

With `Bsum_vanish_general`, the `ℓ`-part of the support of `ν_j` stops exactly at `ℓ²` when
`v_ℓ(j) = 1`.

## Step 5 (compiled)

**Complete separation (`Separation.lean`).**

| Lean name | Content |
|---|---|
| `card_dvd_of_sum_pow_eq_zero` | vanishing sum of `q^{b+1}`-th roots of unity ⟹ `q ∣ #terms`, any prime `q` |
| `two_card_Tset`, `Tset_card_not_dvd` | `2#T + 1 = ℓ − 2` if `4 ∣ ℓ − 1` (from `J(ε,ε) = −1`), so `q ∤ #T` for odd `q ∣ ℓ − 1` |
| `Bsum_separate_odd` | odd prime `q`, `4q^b ∣ ℓ − 1`, `q^b ∤ j`, `q^b ∣ j'` ⟹ `B^{(j)}(ℓ;·) ≠ B^{(j')}(ℓ;·)` |
| `sep_core` | one separating level for each case `q = 2, b = 1` (`c = 4`), `q = 2, b ≥ 2`, `q` odd |
| **`Bsum_separate_all`** | `0 < j`, `0 < j'`, `j ≠ j'` ⟹ some level `c`, primitive `ψ`, unit `u` with `B^{(j)}(c;u) ≠ B^{(j')}(c;u)` |

**Second moment for every `j ≥ 1` (`SecondMomentEven.lean`).** `card_pow_two_pow_le` (`≤ 4^a` roots of
`x^{2^a} = 1` mod `2^k`), `card_unit_pow_one_le_all` (`≤ (j²)^{ω(q)}`), **`Qlocj_le_all`**:
`Q^{(j)}(q) ≤ (j²)^{ω(q)} · 2τ(q) q`. The constant is weaker than the sharp `2 · 2^{v₂(j)}` count at
`2^k`, but gives the same `≪_{j,ε} q^{1+ε}`.

**The `j = 4` curve (`CurveFour.lean`).** **`card_quartic_eq`**: for `t ≠ 0`,
`#{Y² = t² − 4X⁴} = #{y² = x³ − 4t²x} − ε(−1)`, i.e. `1 + χ_{−4}(ℓ)` points at infinity. The manuscript
uses this model, `y² = x³ − 4t²x`. It is `2`-isogenous to `y² = x³ + 16t²x` (equal point counts; not
formalized, checked numerically for `ℓ ≤ 53`).

## GcdCollapse and PiOverFour (10 declarations, compiled)

| Lean name | Content |
|---|---|
| `pow_eq_one_iff_gcd`, `exists_pow_eq_of_gcd`, `card_fibre_eq_card_ker`, `card_pow_eq_gcd`, `card_pow_units`, `card_pow_eq_gcd_zmod`, `card_curve_gcd`, `even_gcd_iff` | Proposition 6.2: fibre counts, affine point counts, and parity equivalence for `d = gcd(j, ℓ - 1)` |
| `Wj_two_zero_eq_wA`, `tendsto_sum_Wj_even_zero` | Proposition 5.1: self-contained ordered limit `Σ_{c≤C} W^{(2m)}(c, 0) → π/4` for every `m ≥ 1` |
