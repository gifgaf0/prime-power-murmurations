import OddPowerMurmurations.TheoremBOdd
import PrimeCubeMurmurations.PerPrime

/-!
# Proposition 7 at `p^j` for every odd `j` (per-prime identity), from the trace formula

The data and hypotheses are those of `PerPrime` (`j = 3`), with the trace formula at `p³` replaced by
the Eichler–Selberg trace formula at `p^d` for odd `d` (`TraceFormulaPj`):
`Tr_k(p^d) = −(1/2p^{d/2}) Σ_{t² < 4p^d} H(4p^d − t²) U_{k−2}(t/2p^{d/2}) − Σ_{i < (d+1)/2} p^{−(d−2i)(k−1)/2}`,
which is `TraceFormulaP3` at `d = 3`. With `√N = (K − 1)/4π` and `V_d(p) = √N Σ_k h(k) i^k Tr_k(p^d)/D_K`:
* `num_approxj`: the numerator equals `σ/(2π) Σ_t L(1, t²−4p^d) cos((K−1)φ_t) Ĥ₀(σφ_t)` up to the
  weight-sum error and the `(d+1)/2` divisor terms;
* `prop7j`: `V_d(p) = (2ζ(2) Ĥ₀(0))⁻¹ ((K−1)/(K−7)) Σ_t L(1, t²−4p^d) cos((K−1)φ_t) Ĥ₀(σφ_t) + O_A(K^{−A})`
  uniformly in primes `p` with `p^{d/2} ≤ c K`.
`D_K`, the weights and the Chebyshev identity are reused from `PerPrime` unchanged.
-/

open scoped ContDiff
open Finset MeasureTheory CubeMurmurations

namespace OddMurmurations

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false

/-! ## The data at `p^d` -/

/-- The integers `t` with `t² < 4p^d`. -/
def tsetj (d p : ℕ) : Finset ℤ :=
  (Finset.Icc (-(2 * (p : ℤ) ^ d)) (2 * (p : ℤ) ^ d)).filter (fun t => t ^ 2 < 4 * (p : ℤ) ^ d)

/-- `p^{d/2}`. -/
noncomputable def Pj (d p : ℕ) : ℝ := Real.sqrt ((p : ℝ) ^ d)

/-- **Hypothesis**: the Eichler–Selberg trace formula for `T_{p^d}`, `d` odd. -/
def TraceFormulaPj (d : ℕ) (Tr : ℕ → ℕ → ℝ) (Hc : ℕ → ℝ) : Prop :=
  ∀ k p : ℕ, Even k → 4 ≤ k → p.Prime →
    Tr k (p ^ d) = -(1 / (2 * Pj d p)) * ∑ t ∈ tsetj d p, Hc ((4 * (p : ℤ) ^ d - t ^ 2).toNat) *
        (Polynomial.Chebyshev.U ℝ ((k : ℤ) - 2)).eval ((t : ℝ) / (2 * Pj d p)) -
      ∑ i ∈ range ((d + 1) / 2), (p : ℝ) ^ (-(((d : ℝ) - 2 * i) * ((k : ℝ) - 1) / 2))

section Statistic

variable (d : ℕ) (H0 : ℝ → ℝ) (K : ℕ) (σ : ℝ)

/-- `Σ_{k even} h(k) i^k Tr_k(p^d)`. -/
noncomputable def Numj (Tr : ℕ → ℕ → ℝ) (p : ℕ) : ℝ :=
  ∑' j : ℤ, wt H0 K σ j * (-1 : ℝ) ^ j * Tr (2 * j).toNat (p ^ d)

/-- `V_d(p) = √N Σ_k h(k) i^k Tr_k(p^d)/D_K` with `√N = (K − 1)/4π`. -/
noncomputable def Vj (dimS : ℕ → ℝ) (Tr : ℕ → ℕ → ℝ) (p : ℕ) : ℝ :=
  ((K : ℝ) - 1) / (4 * Real.pi) * Numj d H0 K σ Tr p / DK H0 K σ dimS

/-- `φ_t = arcsin(t/2p^{d/2})`. -/
noncomputable def phitj (p : ℕ) (t : ℤ) : ℝ := Real.arcsin ((t : ℝ) / (2 * Pj d p))

/-- `Σ_{|t| < 2p^{d/2}} L(1, t² − 4p^d) cos((K − 1)φ_t) Ĥ₀(σφ_t)`. -/
noncomputable def Ssumj (Lv : ℤ → ℝ) (p : ℕ) : ℝ :=
  ∑ t ∈ tsetj d p, Lv (t ^ 2 - 4 * (p : ℤ) ^ d) * Real.cos (((K : ℝ) - 1) * phitj d p t) *
    Hr H0 (σ * phitj d p t)

end Statistic

variable {d : ℕ}

lemma tsetj_mem {p : ℕ} {t : ℤ} (ht : t ∈ tsetj d p) : t ^ 2 < 4 * (p : ℤ) ^ d := by
  simp only [tsetj, Finset.mem_filter] at ht; exact ht.2

lemma Pj_sq (p : ℕ) : Pj d p ^ 2 = (p : ℝ) ^ d := Real.sq_sqrt (by positivity)

lemma abs_y_ltj {p : ℕ} (hp : p.Prime) {t : ℤ} (ht : t ∈ tsetj d p) : |(t : ℝ) / (2 * Pj d p)| < 1 := by
  have hP : 0 < Pj d p := Real.sqrt_pos.mpr (by have := hp.pos; positivity)
  have h2P : 0 < 2 * Pj d p := by linarith
  rw [abs_div, abs_of_pos h2P, div_lt_one h2P]
  have h := tsetj_mem ht
  have h' : (t : ℝ) ^ 2 < (2 * Pj d p) ^ 2 := by
    rw [mul_pow, Pj_sq]; exact_mod_cast (by linarith : t ^ 2 < 4 * (p : ℤ) ^ d)
  exact abs_lt_of_sq_lt_sq h' h2P.le

lemma delta_mod4j (p : ℕ) (t : ℤ) :
    (t ^ 2 - 4 * (p : ℤ) ^ d) % 4 = 0 ∨ (t ^ 2 - 4 * (p : ℤ) ^ d) % 4 = 1 := by
  rcases Int.even_or_odd t with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left
    rw [show (m + m) ^ 2 - 4 * (p : ℤ) ^ d = 0 + 4 * (m ^ 2 - (p : ℤ) ^ d) by ring,
      Int.add_mul_emod_self_left]; rfl
  · right
    rw [show (2 * m + 1) ^ 2 - 4 * (p : ℤ) ^ d = 1 + 4 * (m ^ 2 + m - (p : ℤ) ^ d) by ring,
      Int.add_mul_emod_self_left]; rfl



section NumSec

variable {H0 : ℝ → ℝ} (hG : IsBump H0) (heven : ∀ v, H0 (-v) = H0 v)
  (K : ℕ) (σ : ℝ) (hσ1 : 1 ≤ σ) (hσK : σ ≤ K / 2) (hK : 8 ≤ K) (k : ℕ) (hk : 2 ≤ k)
include hG heven hσ1 hσK hK hk

/-- **The numerator**: `Num = Σ_t L(1, t² − 4p³) W_t/π − X`, so
`|Num − (σ/2π) S| ≤ π⁻¹ (Σ_t |L|) E_w + |X|` with the weight-sum error `E_w`. -/
theorem num_approxj (Tr : ℕ → ℕ → ℝ) (Hc : ℕ → ℝ) (Lv : ℤ → ℝ)
    (hTF : TraceFormulaPj d Tr Hc) (hCN : ClassNumberFormula Hc Lv) (p : ℕ) (hp : p.Prime) :
    |Numj d H0 K σ Tr p - σ / (2 * Real.pi) * Ssumj d H0 K σ Lv p| ≤
      (∑ t ∈ tsetj d p, |Lv (t ^ 2 - 4 * (p : ℤ) ^ d)|) / Real.pi *
          (6 * (σ / 2) * SG hG k * 4 ^ k / σ ^ k) +
        ∑' j : ℤ, |wt H0 K σ j| * ((((d + 1) / 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(((2 * j : ℝ)) - 1) / 2)) := by
  have hσ0 : 0 < σ := by linarith
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  set P := Pj d p with hPdef
  have hP : 0 < P := Real.sqrt_pos.mpr (by positivity)
  -- per `t` data
  set y : ℤ → ℝ := fun t => (t : ℝ) / (2 * P)
  have hy : ∀ t ∈ tsetj d p, |y t| < 1 := fun t ht => abs_y_ltj hp ht
  have hsin : ∀ t ∈ tsetj d p, Real.sin (phitj d p t) = y t := fun t ht => by
    have := hy t ht
    rw [abs_lt] at this
    exact Real.sin_arcsin (by linarith) (by linarith)
  have hcos : ∀ t ∈ tsetj d p, Real.cos (phitj d p t) = Real.sqrt (1 - y t ^ 2) := fun t _ =>
    Real.cos_arcsin _
  have hcos0 : ∀ t ∈ tsetj d p, 0 < Real.cos (phitj d p t) := fun t ht => by
    rw [hcos t ht]
    have := hy t ht
    exact Real.sqrt_pos.mpr (by nlinarith [abs_lt.mp this, sq_abs (y t)])
  have hHc : ∀ t ∈ tsetj d p, Hc ((4 * (p : ℤ) ^ d - t ^ 2).toNat) =
      2 * P * Real.cos (phitj d p t) / Real.pi * Lv (t ^ 2 - 4 * (p : ℤ) ^ d) := by
    intro t ht
    have hΔ : t ^ 2 - 4 * (p : ℤ) ^ d < 0 := by have := tsetj_mem ht; linarith
    have := hCN _ hΔ (delta_mod4j p t)
    rw [show -(t ^ 2 - 4 * (p : ℤ) ^ d) = 4 * (p : ℤ) ^ d - t ^ 2 by ring] at this
    rw [this, hcos t ht]
    congr 2
    have e : -(((t ^ 2 - 4 * (p : ℤ) ^ d : ℤ)) : ℝ) = (2 * P) ^ 2 * (1 - y t ^ 2) := by
      simp only [y]
      rw [div_pow, mul_pow, Pj_sq]
      push_cast
      field_simp
      ring
    rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  -- the weight sums
  set W : ℤ → ℝ := fun t => ∑' j : ℤ, wt H0 K σ j * Real.cos ((2 * j - 1) * phitj d p t)
  have hW : ∀ t ∈ tsetj d p, |W t - σ / 2 * Real.cos (((K : ℝ) - 1) * phitj d p t) * Hr H0 (σ * phitj d p t)| ≤
      6 * (σ / 2) * SG hG k * 4 ^ k / σ ^ k := by
    intro t ht
    have hφ : |phitj d p t| ≤ Real.pi / 2 := abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _,
      Real.arcsin_le_pi_div_two _⟩
    have := (weight_sum_cos hG (K : ℤ) σ hσ0 k hk heven (phitj d p t) hφ).2
    simpa only [Int.cast_natCast, W, wt] using this
  -- the `U`-sums
  have hU : ∀ t ∈ tsetj d p, ∑' j : ℤ, wt H0 K σ j * (-1 : ℝ) ^ j *
      (Polynomial.Chebyshev.U ℝ (2 * j - 2)).eval (y t) = -W t / Real.cos (phitj d p t) := by
    intro t ht
    have hc := (hcos0 t ht).ne'
    have hj : ∀ j : ℤ, wt H0 K σ j * (-1 : ℝ) ^ j * (Polynomial.Chebyshev.U ℝ (2 * j - 2)).eval (y t) =
        (wt H0 K σ j * Real.cos ((2 * j - 1) * phitj d p t)) * (-1 / Real.cos (phitj d p t)) := by
      intro j
      have := chebyshev_U_identity j (phitj d p t)
      rw [hsin t ht] at this
      field_simp
      linear_combination (wt H0 K σ j) * this
    rw [tsum_congr hj, tsum_mul_right]
    simp only [W]
    ring
  -- the trace formula, term by term
  set X : ℤ → ℝ := fun j => wt H0 K σ j * (-1 : ℝ) ^ j *
    ∑ i ∈ range ((d + 1) / 2), (p : ℝ) ^ (-(((d : ℝ) - 2 * i) * ((2 * j : ℝ) - 1) / 2))
  have hterm : ∀ j : ℤ, wt H0 K σ j * (-1 : ℝ) ^ j * Tr (2 * j).toNat (p ^ d) =
      ∑ t ∈ tsetj d p, (-(1 / (2 * P)) * Hc ((4 * (p : ℤ) ^ d - t ^ 2).toNat)) *
        (wt H0 K σ j * (-1 : ℝ) ^ j * (Polynomial.Chebyshev.U ℝ (2 * j - 2)).eval (y t)) - X j := by
    intro j
    by_cases h0 : wt H0 K σ j = 0
    · simp [X, h0]
    obtain ⟨hj2, -⟩ := wt_support hG K σ hσ1 hσK hK j h0
    have hk2 : ((2 * j).toNat : ℤ) = 2 * j := Int.toNat_of_nonneg (by omega)
    have hev : Even (2 * j).toNat := ⟨j.toNat, by omega⟩
    rw [hTF _ p hev (by omega) hp, ← hPdef]
    have hkR : (((2 * j).toNat : ℕ) : ℝ) = 2 * j := by exact_mod_cast hk2
    have hkZ : (((2 * j).toNat : ℕ) : ℤ) - 2 = 2 * j - 2 := by rw [hk2]
    rw [hkR, hkZ]
    simp only [X, y]
    have e : ∑ t ∈ tsetj d p, (-(1 / (2 * P)) * Hc ((4 * (p : ℤ) ^ d - t ^ 2).toNat)) *
        (wt H0 K σ j * (-1 : ℝ) ^ j * (Polynomial.Chebyshev.U ℝ (2 * j - 2)).eval ((t : ℝ) / (2 * P))) =
        wt H0 K σ j * (-1 : ℝ) ^ j * (-(1 / (2 * P)) * ∑ t ∈ tsetj d p,
          Hc ((4 * (p : ℤ) ^ d - t ^ 2).toNat) *
            (Polynomial.Chebyshev.U ℝ (2 * j - 2)).eval ((t : ℝ) / (2 * P))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [e]; ring
  have hsT : ∀ t ∈ tsetj d p, Summable (fun j : ℤ => (-(1 / (2 * P)) * Hc ((4 * (p : ℤ) ^ d - t ^ 2).toNat)) *
      (wt H0 K σ j * (-1 : ℝ) ^ j * (Polynomial.Chebyshev.U ℝ (2 * j - 2)).eval (y t))) := fun t _ =>
    (summable_wt_mul hG K σ hσ1 hσK hK (fun j => (-(1 / (2 * P)) *
      Hc ((4 * (p : ℤ) ^ d - t ^ 2).toNat)) *
        ((-1 : ℝ) ^ j * (Polynomial.Chebyshev.U ℝ (2 * j - 2)).eval (y t)))).congr
      (fun j => by ring)
  have hsX : Summable X := (summable_wt_mul hG K σ hσ1 hσK hK (fun j => (-1 : ℝ) ^ j *
    ∑ i ∈ range ((d + 1) / 2), (p : ℝ) ^ (-(((d : ℝ) - 2 * i) * ((2 * j : ℝ) - 1) / 2)))).congr
    (fun j => by simp only [X]; ring)
  have hNum : Numj d H0 K σ Tr p = ∑ t ∈ tsetj d p, Lv (t ^ 2 - 4 * (p : ℤ) ^ d) * W t / Real.pi -
      ∑' j, X j := by
    rw [Numj, tsum_congr hterm, (summable_sum hsT).tsum_sub hsX, Summable.tsum_finsetSum hsT]
    congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [tsum_mul_left, hU t ht, hHc t ht]
    have hc := (hcos0 t ht).ne'
    field_simp
  rw [hNum]
  have hsplit : ∑ t ∈ tsetj d p, Lv (t ^ 2 - 4 * (p : ℤ) ^ d) * W t / Real.pi - ∑' j, X j -
      σ / (2 * Real.pi) * Ssumj d H0 K σ Lv p =
      ∑ t ∈ tsetj d p, Lv (t ^ 2 - 4 * (p : ℤ) ^ d) / Real.pi *
        (W t - σ / 2 * Real.cos (((K : ℝ) - 1) * phitj d p t) * Hr H0 (σ * phitj d p t)) - ∑' j, X j := by
    rw [Ssumj, Finset.mul_sum, sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    field_simp
  rw [hsplit]
  have hA : |∑ t ∈ tsetj d p, Lv (t ^ 2 - 4 * (p : ℤ) ^ d) / Real.pi *
      (W t - σ / 2 * Real.cos (((K : ℝ) - 1) * phitj d p t) * Hr H0 (σ * phitj d p t))| ≤
      (∑ t ∈ tsetj d p, |Lv (t ^ 2 - 4 * (p : ℤ) ^ d)|) / Real.pi *
        (6 * (σ / 2) * SG hG k * 4 ^ k / σ ^ k) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_le_sum fun t ht => ?_
    rw [abs_mul, abs_div, abs_of_pos Real.pi_pos]
    exact mul_le_mul_of_nonneg_left (hW t ht) (by positivity)
  have hB : |∑' j, X j| ≤ ∑' j : ℤ, |wt H0 K σ j| * ((((d + 1) / 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(((2 * j : ℝ)) - 1) / 2)) := by
    have hbd : ∀ j : ℤ, |X j| ≤ |wt H0 K σ j| * ((((d + 1) / 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(((2 * j : ℝ)) - 1) / 2)) := by
      intro j
      by_cases h0 : wt H0 K σ j = 0
      · simp [X, h0]
      obtain ⟨hj2, -⟩ := wt_support hG K σ hσ1 hσK hK j h0
      have hx : 0 ≤ ((2 * j : ℝ) - 1) / 2 := by
        have : (2 : ℝ) ≤ j := by exact_mod_cast hj2
        linarith
      simp only [X]
      rw [abs_mul, abs_mul, abs_neg_one_zpow, mul_one]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [abs_of_nonneg (Finset.sum_nonneg (fun i _ => by positivity))]
      calc ∑ i ∈ range ((d + 1) / 2), (p : ℝ) ^ (-(((d : ℝ) - 2 * i) * ((2 * j : ℝ) - 1) / 2))
          ≤ ∑ _i ∈ range ((d + 1) / 2), (2 : ℝ) ^ (-(((2 * j : ℝ)) - 1) / 2) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi2 : 2 * i + 1 ≤ d := by have := mem_range.mp hi; omega
            have hi2' : 2 * (i : ℝ) + 1 ≤ d := by exact_mod_cast hi2
            have h1 : (p : ℝ) ^ (-(((d : ℝ) - 2 * i) * ((2 * j : ℝ) - 1) / 2)) ≤
                (p : ℝ) ^ (-(((2 * j : ℝ) - 1) / 2)) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
            have h2 : (p : ℝ) ^ (-(((2 * j : ℝ) - 1) / 2)) ≤ (2 : ℝ) ^ (-(((2 * j : ℝ)) - 1) / 2) := by
              rw [show -(((2 * j : ℝ)) - 1) / 2 = -(((2 * j : ℝ) - 1) / 2) by ring]
              exact Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
            linarith
        _ = (((d + 1) / 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(((2 * j : ℝ)) - 1) / 2) := by
            rw [sum_const, card_range, nsmul_eq_mul]
    calc |∑' j, X j| ≤ ∑' j, |X j| := by
          have := norm_tsum_le_tsum_norm (f := X) (by simpa [Real.norm_eq_abs] using hsX.abs)
          simpa [Real.norm_eq_abs] using this
      _ ≤ _ := hsX.abs.tsum_le_tsum hbd (summable_abs_wt_mul hG K σ hσ1 hσK hK _)
  calc |∑ t ∈ tsetj d p, Lv (t ^ 2 - 4 * (p : ℤ) ^ d) / Real.pi *
        (W t - σ / 2 * Real.cos (((K : ℝ) - 1) * phitj d p t) * Hr H0 (σ * phitj d p t)) - ∑' j, X j|
      ≤ |∑ t ∈ tsetj d p, Lv (t ^ 2 - 4 * (p : ℤ) ^ d) / Real.pi *
        (W t - σ / 2 * Real.cos (((K : ℝ) - 1) * phitj d p t) * Hr H0 (σ * phitj d p t))| +
          |∑' j, X j| := abs_sub _ _
    _ ≤ _ := add_le_add hA hB

end NumSec

/-! ## Proposition 7, explicit form -/

/-- The target of Proposition 7: `(2ζ(2) Ĥ₀(0))⁻¹ ((K−1)/(K−7)) S`, with `2ζ(2) = π²/3`. -/
noncomputable def target7j (d : ℕ) (H0 : ℝ → ℝ) (K : ℕ) (σ : ℝ) (Lv : ℤ → ℝ) (p : ℕ) : ℝ :=
  3 / (Real.pi ^ 2 * ∫ v, H0 v) * (((K : ℝ) - 1) / ((K : ℝ) - 7)) * Ssumj d H0 K σ Lv p

section P7

variable {H0 : ℝ → ℝ} (hG : IsBump H0) (heven : ∀ v, H0 (-v) = H0 v) (hI0 : ∫ v, H0 v ≠ 0)
  (K : ℕ) (σ : ℝ) (hσ1 : 1 ≤ σ) (hσK : σ ≤ K / 2) (hK : 14 ≤ K) (k : ℕ) (hk : 2 ≤ k)
include hG heven hI0 hσ1 hσK hK hk

/-- **Proposition 7, explicit form.** With `E_D` the error of `DK_asymp`, `E_N` that of `num_approxj`
and `D_m = σ(K−7)Ĥ₀(0)/24`, if `E_D ≤ |D_m|/2` then
`|V₃(p) − target| ≤ ((K−1)/4π) (2E_N/|D_m| + 2 (σ/2π)(Σ_t |L|)(∫|H₀|) E_D/|D_m|²)`. -/
theorem prop7j_explicit (dimS : ℕ → ℝ) (hdim : DimFormula dimS) (Tr : ℕ → ℕ → ℝ) (Hc : ℕ → ℝ)
    (Lv : ℤ → ℝ) (hTF : TraceFormulaPj d Tr Hc) (hCN : ClassNumberFormula Hc Lv)
    (p : ℕ) (hp : p.Prime)
    (hgap : σ / 12 * (6 * (σ / 2) * SG (isBump_mul_id hG) k * 4 ^ k / σ ^ k) +
        (K : ℝ) / 12 * (6 * (σ / 2) * SG hG k * 4 ^ k / σ ^ k) +
        2 * (6 * (σ / 12) * SG hG k * 24 ^ k / σ ^ k) ≤
      |σ * ((K : ℝ) - 7) / 24 * ∫ v, H0 v| / 2) :
    |Vj d H0 K σ dimS Tr p - target7j d H0 K σ Lv p| ≤
      ((K : ℝ) - 1) / (4 * Real.pi) *
        (2 * ((∑ t ∈ tsetj d p, |Lv (t ^ 2 - 4 * (p : ℤ) ^ d)|) / Real.pi *
              (6 * (σ / 2) * SG hG k * 4 ^ k / σ ^ k) +
            ∑' j : ℤ, |wt H0 K σ j| * ((((d + 1) / 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(((2 * j : ℝ)) - 1) / 2))) /
            |σ * ((K : ℝ) - 7) / 24 * ∫ v, H0 v| +
          2 * (σ / (2 * Real.pi) * (∑ t ∈ tsetj d p, |Lv (t ^ 2 - 4 * (p : ℤ) ^ d)|) * ∫ v, |H0 v|) *
            (σ / 12 * (6 * (σ / 2) * SG (isBump_mul_id hG) k * 4 ^ k / σ ^ k) +
              (K : ℝ) / 12 * (6 * (σ / 2) * SG hG k * 4 ^ k / σ ^ k) +
              2 * (6 * (σ / 12) * SG hG k * 24 ^ k / σ ^ k)) /
            |σ * ((K : ℝ) - 7) / 24 * ∫ v, H0 v| ^ 2) := by
  have hK8 : 8 ≤ K := by omega
  have hσ0 : 0 < σ := by linarith
  have hKR : (14 : ℝ) ≤ K := by exact_mod_cast hK
  set Dm := σ * ((K : ℝ) - 7) / 24 * ∫ v, H0 v with hDm
  set ED := σ / 12 * (6 * (σ / 2) * SG (isBump_mul_id hG) k * 4 ^ k / σ ^ k) +
        (K : ℝ) / 12 * (6 * (σ / 2) * SG hG k * 4 ^ k / σ ^ k) +
        2 * (6 * (σ / 12) * SG hG k * 24 ^ k / σ ^ k) with hED
  set EN := (∑ t ∈ tsetj d p, |Lv (t ^ 2 - 4 * (p : ℤ) ^ d)|) / Real.pi *
              (6 * (σ / 2) * SG hG k * 4 ^ k / σ ^ k) +
            ∑' j : ℤ, |wt H0 K σ j| * ((((d + 1) / 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(((2 * j : ℝ)) - 1) / 2)) with hEN
  set Ls := ∑ t ∈ tsetj d p, |Lv (t ^ 2 - 4 * (p : ℤ) ^ d)|
  set DKv := DK H0 K σ dimS
  set Nv := Numj d H0 K σ Tr p
  set Mn := σ / (2 * Real.pi) * Ssumj d H0 K σ Lv p
  have hDm0 : Dm ≠ 0 := by
    simp only [hDm]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero hσ0.ne' (by linarith)) (by norm_num)) hI0
  have hDmpos : 0 < |Dm| := abs_pos.mpr hDm0
  have hDK := DK_asymp hG heven K σ hσ1 hσK hK8 k hk dimS hdim
  have hDKdiff : |DKv - Dm| ≤ ED := hDK
  have hDKlow : |Dm| / 2 ≤ |DKv| := by
    have := abs_sub_abs_le_abs_sub Dm DKv
    rw [abs_sub_comm] at this
    linarith
  have hDK0 : DKv ≠ 0 := fun h => by rw [h, abs_zero] at hDKlow; linarith
  have hN := num_approxj hG heven K σ hσ1 hσK hK8 k hk Tr Hc Lv hTF hCN p hp
  have hNv : |Nv - Mn| ≤ EN := hN
  have hMn : |Mn| ≤ σ / (2 * Real.pi) * Ls * ∫ v, |H0 v| := by
    simp only [Mn]
    rw [abs_mul, abs_of_pos (by positivity), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold Ssumj
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [abs_mul, abs_mul]
    have h1 := Real.abs_cos_le_one (((K : ℝ) - 1) * phitj d p t)
    have h2 := abs_Hr_le hG heven (σ * phitj d p t)
    have h3 : 0 ≤ ∫ v, |H0 v| := integral_nonneg (fun _ => abs_nonneg _)
    calc |Lv (t ^ 2 - 4 * (p : ℤ) ^ d)| * |Real.cos (((K : ℝ) - 1) * phitj d p t)| *
          |Hr H0 (σ * phitj d p t)| ≤ |Lv (t ^ 2 - 4 * (p : ℤ) ^ d)| * 1 * ∫ v, |H0 v| := by
          gcongr
      _ = _ := by ring
  -- the target in terms of `Mn` and `Dm`
  have htarget : target7j d H0 K σ Lv p = ((K : ℝ) - 1) / (4 * Real.pi) * (Mn / Dm) := by
    simp only [target7j, Mn, hDm]
    have hK7 : (K : ℝ) - 7 ≠ 0 := by linarith
    field_simp
    ring
  have hV : Vj d H0 K σ dimS Tr p = ((K : ℝ) - 1) / (4 * Real.pi) * (Nv / DKv) := by
    simp only [Vj, Nv, DKv]; ring
  rw [hV, htarget, ← mul_sub]
  have hc0 : 0 ≤ ((K : ℝ) - 1) / (4 * Real.pi) := by
    apply div_nonneg (by linarith) (by positivity)
  rw [abs_mul, abs_of_nonneg hc0]
  apply mul_le_mul_of_nonneg_left _ hc0
  have hsplit : Nv / DKv - Mn / Dm = (Nv - Mn) / DKv + Mn * (Dm - DKv) / (DKv * Dm) := by
    field_simp; ring
  rw [hsplit]
  have hEN0 : 0 ≤ EN := le_trans (abs_nonneg _) hNv
  have hED0 : 0 ≤ ED := le_trans (abs_nonneg _) hDKdiff
  have t1 : |(Nv - Mn) / DKv| ≤ 2 * EN / |Dm| := by
    rw [abs_div, div_le_div_iff₀ (abs_pos.mpr hDK0) hDmpos]
    nlinarith [abs_nonneg (Nv - Mn)]
  have t2 : |Mn * (Dm - DKv) / (DKv * Dm)| ≤
      2 * (σ / (2 * Real.pi) * Ls * ∫ v, |H0 v|) * ED / |Dm| ^ 2 := by
    rw [abs_div, abs_mul Mn, abs_mul DKv, abs_sub_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have hM0 : 0 ≤ σ / (2 * Real.pi) * Ls * ∫ v, |H0 v| := le_trans (abs_nonneg _) hMn
    have a1 : |Mn| * |DKv - Dm| ≤ (σ / (2 * Real.pi) * Ls * ∫ v, |H0 v|) * ED :=
      mul_le_mul hMn hDKdiff (abs_nonneg _) hM0
    have a2 : |Dm| ^ 2 ≤ 2 * (|DKv| * |Dm|) := by nlinarith
    calc |Mn| * |DKv - Dm| * |Dm| ^ 2 ≤ (σ / (2 * Real.pi) * Ls * ∫ v, |H0 v|) * ED * |Dm| ^ 2 :=
          mul_le_mul_of_nonneg_right a1 (by positivity)
      _ ≤ (σ / (2 * Real.pi) * Ls * ∫ v, |H0 v|) * ED * (2 * (|DKv| * |Dm|)) :=
          mul_le_mul_of_nonneg_left a2 (by positivity)
      _ = _ := by ring
  calc |(Nv - Mn) / DKv + Mn * (Dm - DKv) / (DKv * Dm)|
      ≤ |(Nv - Mn) / DKv| + |Mn * (Dm - DKv) / (DKv * Dm)| := abs_add_le _ _
    _ ≤ _ := add_le_add t1 t2

end P7

/-! ## Proposition 7, asymptotic form -/

lemma card_tsetj_le (p : ℕ) (hp : p.Prime) : (#(tsetj d p) : ℝ) ≤ 4 * Pj d p + 1 := by
  have hP : 0 < Pj d p := Real.sqrt_pos.mpr (by have := hp.pos; positivity)
  set n := ⌊2 * Pj d p⌋₊
  have hsub : tsetj d p ⊆ Finset.Icc (-(n : ℤ)) n := by
    intro t ht
    have h := abs_y_ltj hp ht
    have h2P : 0 < 2 * Pj d p := by linarith
    rw [abs_div, abs_of_pos h2P, div_lt_one h2P] at h
    have h2 : |t| ≤ (n : ℤ) := by
      have : ((|t| : ℤ) : ℝ) ≤ 2 * Pj d p := by push_cast; linarith
      have := Nat.le_floor (show (((|t|).toNat : ℕ) : ℝ) ≤ 2 * Pj d p by
        rw [show (((|t|).toNat : ℕ) : ℝ) = ((|t| : ℤ) : ℝ) by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg (abs_nonneg t)]]; exact this)
      have e : ((|t|).toNat : ℤ) = |t| := Int.toNat_of_nonneg (abs_nonneg t)
      omega
    rw [Finset.mem_Icc]; constructor <;> [linarith [neg_abs_le t]; linarith [le_abs_self t]]
  calc (#(tsetj d p) : ℝ) ≤ #(Finset.Icc (-(n : ℤ)) n) := by exact_mod_cast Finset.card_le_card hsub
    _ = 2 * n + 1 := by
        rw [Int.card_Icc]; push_cast
        rw [show ((n : ℤ) + 1 - -(n : ℤ)) = 2 * n + 1 by ring]
        norm_cast
    _ ≤ 4 * Pj d p + 1 := by
        have := Nat.floor_le (show 0 ≤ 2 * Pj d p by positivity)
        linarith

lemma Ls_lej (Lv : ℤ → ℝ) (CL : ℝ) (hCL0 : 0 ≤ CL) (hCL : ∀ Δ : ℤ, Δ < 0 → |Lv Δ| ≤ CL * |(Δ : ℝ)|)
    (p : ℕ) (hp : p.Prime) :
    ∑ t ∈ tsetj d p, |Lv (t ^ 2 - 4 * (p : ℤ) ^ d)| ≤ CL * (4 * Pj d p ^ 2) * (4 * Pj d p + 1) := by
  calc ∑ t ∈ tsetj d p, |Lv (t ^ 2 - 4 * (p : ℤ) ^ d)| ≤ ∑ _t ∈ tsetj d p, CL * (4 * Pj d p ^ 2) := by
        refine Finset.sum_le_sum fun t ht => ?_
        have hΔ : t ^ 2 - 4 * (p : ℤ) ^ d < 0 := by have := tsetj_mem ht; linarith
        refine (hCL _ hΔ).trans (mul_le_mul_of_nonneg_left ?_ hCL0)
        rw [Pj_sq, abs_of_neg (by exact_mod_cast hΔ)]
        push_cast
        nlinarith [sq_nonneg (t : ℝ)]
    _ = #(tsetj d p) * (CL * (4 * Pj d p ^ 2)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (4 * Pj d p + 1) * (CL * (4 * Pj d p ^ 2)) :=
        mul_le_mul_of_nonneg_right (card_tsetj_le p hp) (by positivity)
    _ = _ := by ring

lemma Xterm_lej (d : ℕ) {H0 : ℝ → ℝ} (hG : IsBump H0) (K : ℕ) (σ : ℝ) (hσ1 : 1 ≤ σ) (hσK : σ ≤ K / 2)
    (hK : 8 ≤ K) (M0 : ℝ) (hM0 : ∀ v, |H0 v| ≤ M0) :
    ∑' j : ℤ, |wt H0 K σ j| * ((((d + 1) / 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(((2 * j : ℝ)) - 1) / 2)) ≤
      ((K : ℝ) + 1) * (M0 * ((((d + 1) / 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-((K : ℝ) - 2) / 4))) := by
  have hσ0 : 0 < σ := by linarith
  have hM00 : 0 ≤ M0 := le_trans (abs_nonneg _) (hM0 0)
  rw [tsum_eq_sum (s := Finset.Icc 2 (K : ℤ)) (fun j hj => by
    by_contra h
    have h' : wt H0 K σ j ≠ 0 := fun h0 => h (by rw [h0, abs_zero, zero_mul])
    exact hj (Finset.mem_Icc.mpr (wt_support hG K σ hσ1 hσK hK j h')))]
  have hterm : ∀ j ∈ Finset.Icc 2 (K : ℤ), |wt H0 K σ j| * ((((d + 1) / 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(((2 * j : ℝ)) - 1) / 2)) ≤
      M0 * ((((d + 1) / 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-((K : ℝ) - 2) / 4)) := by
    intro j _
    by_cases h0 : wt H0 K σ j = 0
    · rw [h0, abs_zero, zero_mul]; positivity
    have h := hG.2 _ h0
    rw [abs_le, le_div_iff₀ hσ0] at h
    have hj : ((K : ℝ) - 2) / 4 ≤ ((2 * j : ℝ) - 1) / 2 := by linarith [h.1]
    apply mul_le_mul (hM0 _) _ (by positivity) hM00
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  calc ∑ j ∈ Finset.Icc 2 (K : ℤ), |wt H0 K σ j| * ((((d + 1) / 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(((2 * j : ℝ)) - 1) / 2))
      ≤ ∑ _j ∈ Finset.Icc 2 (K : ℤ), M0 * ((((d + 1) / 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-((K : ℝ) - 2) / 4)) :=
        Finset.sum_le_sum hterm
    _ = #(Finset.Icc 2 (K : ℤ)) * (M0 * ((((d + 1) / 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-((K : ℝ) - 2) / 4))) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ((K : ℝ) + 1) * (M0 * ((((d + 1) / 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-((K : ℝ) - 2) / 4))) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [Int.card_Icc]
        have : ((K : ℤ) + 1 - 2).toNat ≤ K + 1 := by omega
        exact_mod_cast this

set_option maxHeartbeats 4000000 in
/-- **Proposition 7** (per-prime identity), from the trace formula and the class-number formula:
for `0 < θ < 1`, `σ = K^θ` and every `A`, uniformly in primes `p` with `p^{3/2} ≤ c K`,
`V₃(p) = (2ζ(2)Ĥ₀(0))⁻¹ ((K−1)/(K−7)) Σ_t L(1, t²−4p³) cos((K−1)φ_t) Ĥ₀(σφ_t) + O_A(K^{−A})`. -/
theorem prop7j (d : ℕ) {H0 : ℝ → ℝ} (hG : IsBump H0) (heven : ∀ v, H0 (-v) = H0 v) (hI0 : ∫ v, H0 v ≠ 0)
    (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (c : ℝ) (hc : 0 < c)
    (dimS : ℕ → ℝ) (hdim : DimFormula dimS) (Tr : ℕ → ℕ → ℝ) (Hc : ℕ → ℝ) (Lv : ℤ → ℝ)
    (hTF : TraceFormulaPj d Tr Hc) (hCN : ClassNumberFormula Hc Lv) (hLv : LvPolyBound Lv)
    (A : ℕ) :
    ∃ C K₀ : ℝ, ∀ K : ℕ, K₀ ≤ K → ∀ p : ℕ, p.Prime → Pj d p ≤ c * K →
      |Vj d H0 K ((K : ℝ) ^ θ) dimS Tr p - target7j d H0 K ((K : ℝ) ^ θ) Lv p| ≤ C / (K : ℝ) ^ A := by
  obtain ⟨CL, hCL0, hCL⟩ := hLv
  have hG1 := isBump_mul_id hG
  set M0 : ℝ := SchwartzMap.seminorm ℝ 0 0 (GS hG)
  have hM0 : ∀ v, |H0 v| ≤ M0 := fun v => by
    have := SchwartzMap.norm_le_seminorm ℝ (GS hG) v
    rwa [GS_apply, Complex.norm_real, Real.norm_eq_abs] at this
  have hM00 : 0 ≤ M0 := le_trans (abs_nonneg _) (hM0 0)
  set k : ℕ := ⌈((A : ℝ) + 6) / θ⌉₊ + 2
  have hk2 : 2 ≤ k := by omega
  have hθk : (A : ℝ) + 6 ≤ θ * k := by
    have h := Nat.le_ceil (((A : ℝ) + 6) / θ)
    have : ((A : ℝ) + 6) / θ ≤ k := by simp only [k]; push_cast; linarith
    rw [div_le_iff₀ hθ0] at this; linarith
  set S := SG hG k
  set S1 := SG hG1 k
  have hS := SG_nonneg hG k
  have hS1 := SG_nonneg hG1 k
  set cD : ℝ := S1 * 4 ^ k + S * 4 ^ k + S * 24 ^ k
  have hcD : 0 ≤ cD := by positivity
  set IH : ℝ := ∫ v, |H0 v|
  have hIH : 0 ≤ IH := integral_nonneg (fun _ => abs_nonneg _)
  set Ia : ℝ := |∫ v, H0 v|
  have hIa : 0 < Ia := abs_pos.mpr hI0
  set cL : ℝ := CL * 4 * c ^ 2 * (4 * c + 1)
  have hcL : 0 ≤ cL := by positivity
  set m : ℕ := A + 1
  set cX : ℝ := 4 * (((d + 1) / 2 : ℕ) : ℝ) * M0 * (m.factorial * (4 / Real.log 2) ^ m)
  have hcX : 0 ≤ cX := by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  refine ⟨96 / Ia * (2 * cL * S * 4 ^ k + cX) + 4608 * cL * IH * cD / Ia ^ 2,
    max (max 14 ((2 : ℝ) ^ (1 / (1 - θ)))) (96 * cD / Ia + 1), ?_⟩
  intro K hK p hp hPc
  have hK14 : (14 : ℝ) ≤ K := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hK)
  have hK2 : (2 : ℝ) ^ (1 / (1 - θ)) ≤ K := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hK)
  have hKD : 96 * cD / Ia + 1 ≤ K := le_trans (le_max_right _ _) hK
  have hK14n : 14 ≤ K := by exact_mod_cast hK14
  have hK1 : (1 : ℝ) ≤ K := by linarith
  have hK0 : (0 : ℝ) < K := by linarith
  set σ : ℝ := (K : ℝ) ^ θ
  have hσ1 : 1 ≤ σ := Real.one_le_rpow hK1 hθ0.le
  have hσ0 : 0 < σ := by linarith
  have hσK : σ ≤ K / 2 := by
    have h1 : (2 : ℝ) ≤ (K : ℝ) ^ (1 - θ) := by
      have := Real.rpow_le_rpow (by positivity) hK2 (by linarith : 0 ≤ 1 - θ)
      rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel (by linarith), Real.rpow_one] at this
    have h2 : σ * (K : ℝ) ^ (1 - θ) = K := by
      simp only [σ]; rw [← Real.rpow_add hK0]; simp
    have : 0 < (K : ℝ) ^ (1 - θ) := by positivity
    nlinarith
  have hσKle : σ ≤ K := by linarith
  -- `σ^k ≥ K^{A+6}`
  have hσk : (K : ℝ) ^ (A + 6) ≤ σ ^ k := by
    have e1 : σ ^ k = (K : ℝ) ^ (θ * k) := by
      simp only [σ]; rw [← Real.rpow_natCast ((K : ℝ) ^ θ) k, ← Real.rpow_mul hK0.le]
    have e2 : (K : ℝ) ^ (A + 6) = (K : ℝ) ^ (((A + 6 : ℕ) : ℝ)) := (Real.rpow_natCast _ _).symm
    rw [e1, e2]
    apply Real.rpow_le_rpow_of_exponent_le hK1
    push_cast; linarith
  have hσk0 : 0 < σ ^ k := by positivity
  -- the error of `D_K`
  set ED := σ / 12 * (6 * (σ / 2) * S1 * 4 ^ k / σ ^ k) +
        (K : ℝ) / 12 * (6 * (σ / 2) * S * 4 ^ k / σ ^ k) +
        2 * (6 * (σ / 12) * S * 24 ^ k / σ ^ k)
  have hED : ED ≤ cD * K ^ 2 / σ ^ k := by
    simp only [ED, cD]
    have e : (σ / 12 * (6 * (σ / 2) * S1 * 4 ^ k / σ ^ k) + (K : ℝ) / 12 * (6 * (σ / 2) * S * 4 ^ k / σ ^ k) +
        2 * (6 * (σ / 12) * S * 24 ^ k / σ ^ k)) =
        (σ ^ 2 / 4 * S1 * 4 ^ k + K * σ / 4 * S * 4 ^ k + σ * S * 24 ^ k) / σ ^ k := by
      field_simp; ring
    rw [e, div_le_div_iff_of_pos_right hσk0]
    have a1 : σ ^ 2 / 4 ≤ (K : ℝ) ^ 2 := by nlinarith
    have a2 : (K : ℝ) * σ / 4 ≤ (K : ℝ) ^ 2 := by nlinarith
    have a3 : σ ≤ (K : ℝ) ^ 2 := by nlinarith
    have b1 : 0 ≤ S1 * 4 ^ k := by positivity
    have b2 : 0 ≤ S * 4 ^ k := by positivity
    have b3 : 0 ≤ S * 24 ^ k := by positivity
    nlinarith [mul_le_mul_of_nonneg_right a1 b1, mul_le_mul_of_nonneg_right a2 b2,
      mul_le_mul_of_nonneg_right a3 b3]
  set Dm := σ * ((K : ℝ) - 7) / 24 * ∫ v, H0 v
  have hDm : σ * K * Ia / 48 ≤ |Dm| := by
    have eD : |Dm| = ((K : ℝ) - 7) / 24 * (σ * Ia) := by
      simp only [Dm, Ia]
      rw [abs_mul, abs_div, abs_mul, abs_of_pos hσ0, abs_of_pos (by linarith : (0 : ℝ) < K - 7),
        abs_of_pos (by norm_num : (0 : ℝ) < 24)]; ring
    have h0 : 0 ≤ σ * Ia := by positivity
    have hK7 : (K : ℝ) / 48 ≤ ((K : ℝ) - 7) / 24 := by linarith
    rw [eD]
    calc σ * K * Ia / 48 = (K : ℝ) / 48 * (σ * Ia) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hK7 h0
  -- the gap condition
  have hgap : ED ≤ |Dm| / 2 := by
    refine hED.trans ?_
    have hKA : (K : ℝ) ^ 2 * K ≤ (K : ℝ) ^ (A + 6) := by
      rw [← pow_succ]; exact pow_le_pow_right₀ hK1 (by omega)
    have h96 : 96 * cD ≤ Ia * K := by
      have := hKD; rw [div_add_one hIa.ne', div_le_iff₀ hIa] at this; nlinarith
    rw [div_le_iff₀ hσk0]
    calc cD * K ^ 2 ≤ (Ia * K / 96) * K ^ 2 := by nlinarith
      _ = Ia / 96 * ((K : ℝ) ^ 2 * K) := by ring
      _ ≤ Ia / 96 * σ ^ k := by
          apply mul_le_mul_of_nonneg_left (hKA.trans hσk) (by positivity)
      _ ≤ σ * K * Ia / 48 / 2 * σ ^ k := by
          apply mul_le_mul_of_nonneg_right _ hσk0.le
          have : Ia ≤ σ * K * Ia := by nlinarith [mul_le_mul hσ1 hK1 zero_le_one hσ0.le]
          linarith
      _ ≤ |Dm| / 2 * σ ^ k := by
          apply mul_le_mul_of_nonneg_right _ hσk0.le; linarith
  -- apply the explicit form
  have hP := prop7j_explicit hG heven hI0 K σ hσ1 hσK hK14n k hk2 dimS hdim Tr Hc Lv hTF hCN p hp hgap
  refine hP.trans ?_
  -- bound the pieces
  set Ls := ∑ t ∈ tsetj d p, |Lv (t ^ 2 - 4 * (p : ℤ) ^ d)|
  have hP0 : 0 ≤ Pj d p := Real.sqrt_nonneg _
  have hLs : Ls ≤ cL * K ^ 3 := by
    refine (Ls_lej Lv CL hCL0 hCL p hp).trans ?_
    simp only [cL]
    have h1 : Pj d p ^ 2 ≤ c ^ 2 * K ^ 2 := by nlinarith
    have h2 : 4 * Pj d p + 1 ≤ (4 * c + 1) * K := by nlinarith
    calc CL * (4 * Pj d p ^ 2) * (4 * Pj d p + 1) ≤ CL * (4 * (c ^ 2 * K ^ 2)) * ((4 * c + 1) * K) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hCL0) h2 (by positivity)
            (by positivity)
      _ = _ := by ring
  have hLs0 : 0 ≤ Ls := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hX := Xterm_lej d hG K σ hσ1 hσK (by omega) M0 hM0
  have hXb : ((K : ℝ) + 1) * (M0 * ((((d + 1) / 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-((K : ℝ) - 2) / 4))) ≤ cX / K ^ A := by
    have h2 := two_rpow_neg_le K hK1 m
    simp only [cX, m]
    rw [le_div_iff₀ (by positivity)]
    have hKm : (K : ℝ) ^ (A + 1) = K ^ A * K := pow_succ _ _
    have hpos : 0 < (K : ℝ) ^ (A + 1) := by positivity
    rw [le_div_iff₀ hpos] at h2
    have hc0 : 0 ≤ ((A + 1).factorial : ℝ) * (4 / Real.log 2) ^ (A + 1) := by
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
    calc ((K : ℝ) + 1) * (M0 * ((((d + 1) / 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-((K : ℝ) - 2) / 4))) * K ^ A
        ≤ (2 * K) * (M0 * ((((d + 1) / 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-((K : ℝ) - 2) / 4))) * K ^ A := by
          gcongr; linarith
      _ = 2 * (((d + 1) / 2 : ℕ) : ℝ) * M0 * ((2 : ℝ) ^ (-((K : ℝ) - 2) / 4) * K ^ (A + 1)) := by
          rw [hKm]; ring
      _ ≤ 2 * (((d + 1) / 2 : ℕ) : ℝ) * M0 *
            (2 * (((A + 1).factorial : ℝ) * (4 / Real.log 2) ^ (A + 1))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  -- `K⁴/σ^k ≤ K^{−A}`
  have hK4 : (K : ℝ) ^ 4 / σ ^ k ≤ 1 / (K : ℝ) ^ A := by
    rw [div_le_div_iff₀ hσk0 (by positivity), one_mul]
    calc (K : ℝ) ^ 4 * K ^ A = K ^ (A + 4) := by rw [← pow_add]; ring_nf
      _ ≤ K ^ (A + 6) := pow_le_pow_right₀ hK1 (by omega)
      _ ≤ σ ^ k := hσk
  -- the final estimate
  set EN := Ls / Real.pi * (6 * (σ / 2) * S * 4 ^ k / σ ^ k) +
    ∑' j : ℤ, |wt H0 K σ j| * ((((d + 1) / 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(((2 * j : ℝ)) - 1) / 2))
  have hEN : EN ≤ 2 * cL * S * 4 ^ k * (K ^ 4 / σ ^ k) + cX / K ^ A := by
    simp only [EN]
    apply add_le_add _ (hX.trans hXb)
    have e : Ls / Real.pi * (6 * (σ / 2) * S * 4 ^ k / σ ^ k) = (3 / Real.pi) * σ * Ls * S * 4 ^ k / σ ^ k := by
      ring
    rw [e]
    have h3 : 3 / Real.pi ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    have : (3 / Real.pi) * σ * Ls * S * 4 ^ k ≤ 2 * cL * S * 4 ^ k * K ^ 4 := by
      have hσL : σ * Ls ≤ K * (cL * K ^ 3) := mul_le_mul hσKle hLs hLs0 hK0.le
      have hS4 : 0 ≤ S * 4 ^ k := by positivity
      have hσL0 : 0 ≤ σ * Ls := by positivity
      calc (3 / Real.pi) * σ * Ls * S * 4 ^ k = (3 / Real.pi) * (σ * Ls) * (S * 4 ^ k) := by ring
        _ ≤ 2 * (K * (cL * K ^ 3)) * (S * 4 ^ k) :=
            mul_le_mul_of_nonneg_right (mul_le_mul h3 hσL hσL0 (by norm_num)) hS4
        _ = 2 * cL * S * 4 ^ k * K ^ 4 := by ring
    calc (3 / Real.pi) * σ * Ls * S * 4 ^ k / σ ^ k ≤ 2 * cL * S * 4 ^ k * K ^ 4 / σ ^ k :=
          div_le_div_of_nonneg_right this hσk0.le
      _ = _ := by ring
  have hEN0 : 0 ≤ EN := by simp only [EN]; positivity
  have hDmpos : 0 < |Dm| := lt_of_lt_of_le (by positivity) hDm
  have hED0 : 0 ≤ ED := by simp only [ED]; positivity
  have hc4 : ((K : ℝ) - 1) / (4 * Real.pi) ≤ K := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hc40 : 0 ≤ ((K : ℝ) - 1) / (4 * Real.pi) := div_nonneg (by linarith) (by positivity)
  have t1 : 2 * EN / |Dm| ≤ 96 * EN / (K * Ia) := by
    rw [div_le_div_iff₀ hDmpos (by positivity)]
    have hKI : (0 : ℝ) ≤ K * Ia := by positivity
    have hm := mul_le_mul_of_nonneg_right hσ1 hKI
    have : σ * K * Ia / 48 * 96 ≥ 2 * (K * Ia) := by nlinarith
    nlinarith
  have t2 : 2 * (σ / (2 * Real.pi) * Ls * IH) * ED / |Dm| ^ 2 ≤
      4608 * Ls * IH * ED / (K ^ 2 * Ia ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hD2 : (σ * K * Ia / 48) ^ 2 ≤ |Dm| ^ 2 := pow_le_pow_left₀ (by positivity) hDm 2
    have hpi2 : σ / (2 * Real.pi) ≤ σ := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hσσ : σ ≤ σ ^ 2 := by nlinarith
    have h0 : 0 ≤ Ls * IH * ED := by positivity
    calc 2 * (σ / (2 * Real.pi) * Ls * IH) * ED * (K ^ 2 * Ia ^ 2)
        ≤ 2 * (σ * Ls * IH) * ED * (K ^ 2 * Ia ^ 2) := by gcongr
      _ = 2 * σ * (Ls * IH * ED) * (K ^ 2 * Ia ^ 2) := by ring
      _ ≤ 2 * σ ^ 2 * (Ls * IH * ED) * (K ^ 2 * Ia ^ 2) := by gcongr
      _ = 4608 * (Ls * IH * ED) * ((σ * K * Ia / 48) ^ 2) := by ring
      _ ≤ 4608 * (Ls * IH * ED) * |Dm| ^ 2 := by gcongr
      _ = _ := by ring
  have hfinal1 : (K : ℝ) * (96 * EN / (K * Ia)) ≤ 96 / Ia * (2 * cL * S * 4 ^ k / K ^ A + cX / K ^ A) := by
    rw [show (K : ℝ) * (96 * EN / (K * Ia)) = 96 / Ia * EN by field_simp]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine hEN.trans (add_le_add ?_ le_rfl)
    calc 2 * cL * S * 4 ^ k * (K ^ 4 / σ ^ k) ≤ 2 * cL * S * 4 ^ k * (1 / K ^ A) :=
          mul_le_mul_of_nonneg_left hK4 (by positivity)
      _ = _ := by ring
  have hfinal2 : (K : ℝ) * (4608 * Ls * IH * ED / (K ^ 2 * Ia ^ 2)) ≤
      4608 * cL * IH * cD / Ia ^ 2 / K ^ A := by
    have hLE : Ls * ED ≤ cL * K ^ 3 * (cD * K ^ 2 / σ ^ k) := mul_le_mul hLs hED hED0 (by positivity)
    have e1 : (K : ℝ) * (4608 * Ls * IH * ED / (K ^ 2 * Ia ^ 2)) =
        4608 * IH / Ia ^ 2 * (Ls * ED) / K := by field_simp
    rw [e1]
    calc 4608 * IH / Ia ^ 2 * (Ls * ED) / K ≤ 4608 * IH / Ia ^ 2 * (cL * K ^ 3 * (cD * K ^ 2 / σ ^ k)) / K := by
          gcongr
      _ = 4608 * cL * IH * cD / Ia ^ 2 * (K ^ 4 / σ ^ k) := by field_simp
      _ ≤ 4608 * cL * IH * cD / Ia ^ 2 * (1 / K ^ A) := mul_le_mul_of_nonneg_left hK4 (by positivity)
      _ = _ := by ring
  calc ((K : ℝ) - 1) / (4 * Real.pi) * (2 * EN / |Dm| + 2 * (σ / (2 * Real.pi) * Ls * IH) * ED / |Dm| ^ 2)
      ≤ K * (96 * EN / (K * Ia) + 4608 * Ls * IH * ED / (K ^ 2 * Ia ^ 2)) := by
        apply mul_le_mul hc4 (add_le_add t1 t2) (by positivity) hK0.le
    _ = K * (96 * EN / (K * Ia)) + K * (4608 * Ls * IH * ED / (K ^ 2 * Ia ^ 2)) := by ring
    _ ≤ 96 / Ia * (2 * cL * S * 4 ^ k / K ^ A + cX / K ^ A) + 4608 * cL * IH * cD / Ia ^ 2 / K ^ A :=
        add_le_add hfinal1 hfinal2
    _ = _ := by ring

end OddMurmurations
