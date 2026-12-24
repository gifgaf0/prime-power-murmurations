import PrimeCubeMurmurations.PrimeAverage
import PrimeCubeMurmurations.Exponents

/-!
# Stage 3c: the finite-`K` form of Theorem A

* `integral_gsub_eq`, `integral_den_eq`: after `y = x³/N`, the integrals of the prime average are
  `(N^{1/3}/3) J_K(t)` and `(N^{1/3}/3) J(0)`, with
  `J_K(t) = ∫_a^b Φ(y) cos(2πt y^{−1/2}) Ĥ₀(κt y^{−1/2}) y^{−2/3} dy`, `κ = 2πσ/(K−1)`
  (this uses `√N = (K−1)/4π`).
* `ratio_bound`: the algebra of `num/den` against `L/J(0)`.
* `finiteK_explicit`: `M₃(K) − (2ζ(2)Ĥ₀(0))⁻¹ Σ_{|t|≤T} f₃(t) J_K(t)/J(0)` bounded by the errors of
  `prime_average`, `denominator` and Lemma 10.
-/

open scoped ContDiff Topology
open Finset MeasureTheory Filter Asymptotics

namespace CubeMurmurations

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-- `κ = 2πσ/(K − 1)`. -/
noncomputable def κK (θ : ℝ) (K : ℕ) : ℝ := 2 * Real.pi * (K : ℝ) ^ θ / ((K : ℝ) - 1)

/-- `J_K(t) = ∫_a^b Φ(y) cos(2πt y^{−1/2}) Ĥ₀(κt y^{−1/2}) y^{−2/3} dy`. -/
noncomputable def JK (Φ H0 : ℝ → ℝ) (a b κ : ℝ) (t : ℤ) : ℝ :=
  ∫ y in a..b, Φ y * Real.cos (2 * Real.pi * t * y ^ (-(1 / 2 : ℝ))) *
    Hr H0 (κ * t * y ^ (-(1 / 2 : ℝ))) * y ^ (-(2 / 3 : ℝ))

/-- `J(0) = ∫_a^b Φ(y) y^{−2/3} dy`. -/
noncomputable def J0 (Φ : ℝ → ℝ) (a b : ℝ) : ℝ := ∫ y in a..b, Φ y * y ^ (-(2 / 3 : ℝ))

/-- The statistic `M₃(K)` (the primes `p > Y₂` have `Φ(p³/N) = 0`). -/
noncomputable def M3 (Φ H0 : ℝ → ℝ) (θ : ℝ) (dimS : ℕ → ℝ) (Tr : ℕ → ℕ → ℝ) (b : ℝ) (K : ℕ) : ℝ :=
  (∑ p ∈ primesUpTo (YK b K), Real.log p * Φ ((p : ℝ) ^ 3 / NK K) *
      V3 H0 K ((K : ℝ) ^ θ) dimS Tr p) /
    ∑ p ∈ primesUpTo (YK b K), Real.log p * Φ ((p : ℝ) ^ 3 / NK K)

lemma rpow_neg_half_NK {K : ℕ} (hK : 2 ≤ K) :
    NK K ^ (-(1 / 2 : ℝ)) = 4 * Real.pi / ((K : ℝ) - 1) := by
  have h1 : (1 : ℝ) < K := by exact_mod_cast hK
  rw [Real.rpow_neg (NK_pos hK).le, ← Real.sqrt_eq_rpow, sqrt_NK (by omega)]
  rw [inv_div]

lemma NK_div_rpow {K : ℕ} (hK : 2 ≤ K) :
    NK K / NK K ^ (2 / 3 : ℝ) = NK K ^ (1 / 3 : ℝ) := by
  have hN := NK_pos hK
  rw [div_eq_iff (Real.rpow_pos_of_pos hN _).ne', ← Real.rpow_add hN]; norm_num

lemma gsub_eq_JK_integrand (Φ H0 : ℝ → ℝ) (θ : ℝ) {K : ℕ} (hK : 2 ≤ K) (t : ℤ) (y : ℝ)
    (hy : 0 < y) :
    gsub Φ H0 (NK K) (((K : ℝ) - 1) * t / 2) ((K : ℝ) ^ θ * t / 2) y =
      NK K ^ (1 / 3 : ℝ) / 3 * (Φ y * Real.cos (2 * Real.pi * t * y ^ (-(1 / 2 : ℝ))) *
        Hr H0 (κK θ K * t * y ^ (-(1 / 2 : ℝ))) * y ^ (-(2 / 3 : ℝ))) := by
  have hN := NK_pos hK
  have h1 : (1 : ℝ) < K := by exact_mod_cast hK
  have hK1 : (K : ℝ) - 1 ≠ 0 := by linarith
  have e1 : (y * NK K) ^ (-(1 / 2 : ℝ)) = y ^ (-(1 / 2 : ℝ)) * (4 * Real.pi / ((K : ℝ) - 1)) := by
    rw [Real.mul_rpow hy.le hN.le, rpow_neg_half_NK hK]
  have e2 : NK K / (3 * (y * NK K) ^ (2 / 3 : ℝ)) = NK K ^ (1 / 3 : ℝ) / 3 * y ^ (-(2 / 3 : ℝ)) := by
    rw [Real.mul_rpow hy.le hN.le, Real.rpow_neg hy.le, ← NK_div_rpow hK]
    have := Real.rpow_pos_of_pos hy (2 / 3 : ℝ)
    have := Real.rpow_pos_of_pos hN (2 / 3 : ℝ)
    field_simp
  have e3 : ((K : ℝ) - 1) * t / 2 * (y ^ (-(1 / 2 : ℝ)) * (4 * Real.pi / ((K : ℝ) - 1))) =
      2 * Real.pi * t * y ^ (-(1 / 2 : ℝ)) := by field_simp; ring
  have e4 : (K : ℝ) ^ θ * t / 2 * (y ^ (-(1 / 2 : ℝ)) * (4 * Real.pi / ((K : ℝ) - 1))) =
      κK θ K * t * y ^ (-(1 / 2 : ℝ)) := by simp only [κK]; field_simp; ring
  rw [gsub, e1, e2, e3, e4]; ring

/-- `∫_a^b gsub = (N^{1/3}/3) J_K(t)`. -/
theorem integral_gsub_eq (Φ H0 : ℝ → ℝ) (θ : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {K : ℕ} (hK : 2 ≤ K) (t : ℤ) :
    ∫ y in a..b, gsub Φ H0 (NK K) (((K : ℝ) - 1) * t / 2) ((K : ℝ) ^ θ * t / 2) y =
      NK K ^ (1 / 3 : ℝ) / 3 * JK Φ H0 a b (κK θ K) t := by
  rw [JK, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun y hy => ?_)
  rw [Set.uIcc_of_le hab] at hy
  exact gsub_eq_JK_integrand Φ H0 θ hK t y (lt_of_lt_of_le ha hy.1)

/-- `∫_a^b Φ(y) N/(3(yN)^{2/3}) dy = (N^{1/3}/3) J(0)`. -/
theorem integral_den_eq (Φ : ℝ → ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {K : ℕ} (hK : 2 ≤ K) :
    ∫ y in a..b, Φ y * (NK K / (3 * (y * NK K) ^ (2 / 3 : ℝ))) =
      NK K ^ (1 / 3 : ℝ) / 3 * J0 Φ a b := by
  rw [J0, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun y hy => ?_)
  rw [Set.uIcc_of_le hab] at hy
  have hy0 : 0 < y := lt_of_lt_of_le ha hy.1
  have hN := NK_pos hK
  rw [Real.mul_rpow hy0.le hN.le, Real.rpow_neg hy0.le, ← NK_div_rpow hK]
  have := Real.rpow_pos_of_pos hy0 (2 / 3 : ℝ)
  have := Real.rpow_pos_of_pos hN (2 / 3 : ℝ)
  field_simp

/-- `|J_K(t)| ≤ ∫_a^b |Φ(y)| y^{−2/3} dy · ∫|H₀|`. -/
lemma abs_JK_le {Φ H0 : ℝ → ℝ} (hΦ : Continuous Φ) (hG : IsBump H0) (heven : ∀ v, H0 (-v) = H0 v)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (κ : ℝ) (t : ℤ) :
    |JK Φ H0 a b κ t| ≤ (∫ y in a..b, |Φ y| * y ^ (-(2 / 3 : ℝ))) * ∫ v, |H0 v| := by
  rw [JK, ← intervalIntegral.integral_mul_const]
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  have hcont : ContinuousOn (fun y => |Φ y| * y ^ (-(2 / 3 : ℝ)) * ∫ v, |H0 v|) (Set.uIcc a b) := by
    intro y hy
    rw [Set.uIcc_of_le hab] at hy
    have hy0 : 0 < y := lt_of_lt_of_le ha hy.1
    exact (((hΦ.abs.continuousAt).mul (Real.continuousAt_rpow_const _ _ (Or.inl hy0.ne'))).mul
      continuousAt_const).continuousWithinAt
  apply intervalIntegral.integral_mono_on hab _ (hcont.intervalIntegrable)
  · intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le ha hy.1
    have hr : 0 < y ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos hy0 _
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hr]
    have h1 := abs_Hr_le hG heven (κ * t * y ^ (-(1 / 2 : ℝ)))
    have h2 := Real.abs_cos_le_one (2 * Real.pi * t * y ^ (-(1 / 2 : ℝ)))
    have hI : 0 ≤ ∫ v, |H0 v| := integral_nonneg (fun _ => abs_nonneg _)
    calc |Φ y| * |Real.cos (2 * Real.pi * t * y ^ (-(1 / 2 : ℝ)))| *
          |Hr H0 (κ * t * y ^ (-(1 / 2 : ℝ)))| * y ^ (-(2 / 3 : ℝ))
        ≤ |Φ y| * 1 * (∫ v, |H0 v|) * y ^ (-(2 / 3 : ℝ)) := by gcongr
      _ = _ := by ring
  · -- integrability of the absolute value of the integrand
    have hc : ContinuousOn (fun y => |Φ y * Real.cos (2 * Real.pi * t * y ^ (-(1 / 2 : ℝ))) *
        Hr H0 (κ * t * y ^ (-(1 / 2 : ℝ))) * y ^ (-(2 / 3 : ℝ))|) (Set.uIcc a b) := by
      intro y hy
      rw [Set.uIcc_of_le hab] at hy
      have hy0 : 0 < y := lt_of_lt_of_le ha hy.1
      have hr := Real.continuousAt_rpow_const y (-(1 / 2 : ℝ)) (Or.inl hy0.ne')
      have hr2 := Real.continuousAt_rpow_const y (-(2 / 3 : ℝ)) (Or.inl hy0.ne')
      have hHr := (Hr_contDiff hG heven).continuous
      exact ((((hΦ.continuousAt.mul (Real.continuous_cos.continuousAt.comp
        (continuousAt_const.mul hr))).mul (hHr.continuousAt.comp (continuousAt_const.mul hr))).mul
        hr2).abs).continuousWithinAt
    exact hc.intervalIntegrable

/-! ## The ratio -/

/-- If `num = D₀L + E₁`, `den = D₀J + E₂`, `D₀ > 0`, `J ≠ 0` and `|E₂| ≤ D₀|J|/2`, then
`‖num/den − L/J‖ ≤ 2(|J|‖E₁‖ + ‖L‖|E₂|)/(D₀J²)`. -/
lemma ratio_bound (num den D0 J : ℝ) (L : ℂ) (hD0 : 0 < D0) (hJ : J ≠ 0)
    (hden : |den - D0 * J| ≤ D0 * |J| / 2) :
    ‖(num : ℂ) / (den : ℂ) - L / (J : ℂ)‖ ≤
      2 * (|J| * ‖(num : ℂ) - (D0 : ℂ) * L‖ + ‖L‖ * |den - D0 * J|) / (D0 * J ^ 2) := by
  have hJ0 : 0 < |J| := abs_pos.mpr hJ
  have hden0 : D0 * |J| / 2 ≤ |den| := by
    have := abs_sub_abs_le_abs_sub (D0 * J) den
    rw [abs_sub_comm, abs_mul, abs_of_pos hD0] at this
    linarith
  have hd : den ≠ 0 := by intro h; rw [h, abs_zero] at hden0; nlinarith
  have e : (num : ℂ) / (den : ℂ) - L / (J : ℂ) =
      ((J : ℂ) * ((num : ℂ) - (D0 : ℂ) * L) - L * ((den : ℂ) - (D0 : ℂ) * J)) /
        ((J : ℂ) * (den : ℂ)) := by
    have hJc : (J : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hJ
    have hdc : (den : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
    field_simp; ring
  rw [e, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  have hnum : ‖(J : ℂ) * ((num : ℂ) - (D0 : ℂ) * L) - L * ((den : ℂ) - (D0 : ℂ) * J)‖ ≤
      |J| * ‖(num : ℂ) - (D0 : ℂ) * L‖ + ‖L‖ * |den - D0 * J| := by
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show (den : ℂ) - (D0 : ℂ) * J = ((den - D0 * J : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
  have hpos : 0 < |J| * |den| := by positivity
  rw [div_le_div_iff₀ hpos (by positivity)]
  have hX : 0 ≤ |J| * ‖(num : ℂ) - (D0 : ℂ) * L‖ + ‖L‖ * |den - D0 * J| := by positivity
  calc ‖(J : ℂ) * ((num : ℂ) - (D0 : ℂ) * L) - L * ((den : ℂ) - (D0 : ℂ) * J)‖ * (D0 * J ^ 2)
      ≤ (|J| * ‖(num : ℂ) - (D0 : ℂ) * L‖ + ‖L‖ * |den - D0 * J|) * (D0 * J ^ 2) :=
        mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = (|J| * ‖(num : ℂ) - (D0 : ℂ) * L‖ + ‖L‖ * |den - D0 * J|) * (2 * (|J| * (D0 * |J| / 2))) := by
        rw [← sq_abs J]; ring
    _ ≤ 2 * (|J| * ‖(num : ℂ) - (D0 : ℂ) * L‖ + ‖L‖ * |den - D0 * J|) * (|J| * |den|) := by
        nlinarith [mul_le_mul_of_nonneg_left hden0 (le_of_lt hJ0)]

/-! ## Power bookkeeping along `K → ∞` -/

/-- `P_e(K) = K^e`. -/
noncomputable def P (e : ℝ) : ℕ → ℝ := fun K => (K : ℝ) ^ e

lemma eventually_one_le : ∀ᶠ K : ℕ in atTop, (1 : ℝ) ≤ K := by
  filter_upwards [eventually_ge_atTop 1] with K hK; exact_mod_cast hK

lemma P_pos_ev (e : ℝ) : ∀ᶠ K : ℕ in atTop, 0 < P e K := by
  filter_upwards [eventually_one_le] with K hK
  exact Real.rpow_pos_of_pos (by linarith) e

lemma P_tendsto {e : ℝ} (he : e < 0) : Tendsto (P e) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (y := -e) (by linarith)).comp tendsto_natCast_atTop_atTop
  simp only [Function.comp_def, neg_neg] at h; exact h

lemma P_tendsto_atTop {e : ℝ} (he : 0 < e) : Tendsto (P e) atTop atTop :=
  (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop

lemma P_mul_ev (a b : ℝ) : (fun K => P a K * P b K) =ᶠ[atTop] P (a + b) := by
  filter_upwards [eventually_one_le] with K hK
  simp only [P]; rw [Real.rpow_add (by linarith)]

lemma isBigO_P_mono {a b : ℝ} (hab : a ≤ b) : P a =O[atTop] P b := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_one_le] with K hK
  simp only [P, Real.norm_eq_abs, one_mul]
  rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _), abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  exact Real.rpow_le_rpow_of_exponent_le hK hab

lemma isBigO_mulP {f g : ℕ → ℝ} {a b : ℝ} (hf : f =O[atTop] P a) (hg : g =O[atTop] P b) :
    (fun K => f K * g K) =O[atTop] P (a + b) :=
  (hf.mul hg).trans_eventuallyEq (P_mul_ev a b)

lemma isBigO_addP {f g : ℕ → ℝ} {a b c : ℝ} (hf : f =O[atTop] P a) (hg : g =O[atTop] P b)
    (hac : a ≤ c) (hbc : b ≤ c) : (fun K => f K + g K) =O[atTop] P c :=
  (hf.trans (isBigO_P_mono hac)).add (hg.trans (isBigO_P_mono hbc))

lemma isBigO_const_P (c : ℝ) {e : ℝ} (he : 0 ≤ e) : (fun _ : ℕ => c) =O[atTop] P e := by
  refine IsBigO.of_bound |c| ?_
  filter_upwards [eventually_one_le] with K hK
  simp only [P, Real.norm_eq_abs]
  rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  have := Real.one_le_rpow hK he
  nlinarith [abs_nonneg c]

lemma isBigO_of_le_P {f : ℕ → ℝ} {e : ℝ} (C : ℝ) (h : ∀ᶠ K : ℕ in atTop, |f K| ≤ C * P e K) :
    f =O[atTop] P e := by
  refine IsBigO.of_bound C ?_
  filter_upwards [h, eventually_one_le] with K hK h1
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ P e K from Real.rpow_nonneg (by linarith) _)]
  exact hK

lemma isBigO_log_P {δ : ℝ} (hδ : 0 < δ) : (fun K : ℕ => Real.log K) =O[atTop] P δ :=
  ((isLittleO_log_rpow_atTop hδ).isBigO).comp_tendsto tendsto_natCast_atTop_atTop

/-! ## Growth of the parameters -/

lemma NK_bounds {K : ℕ} (hK : 2 ≤ K) :
    ((K : ℝ) / (8 * Real.pi)) ^ 2 ≤ NK K ∧ NK K ≤ ((K : ℝ) / (4 * Real.pi)) ^ 2 := by
  have h1 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hpi := Real.pi_pos
  unfold NK
  constructor
  · apply pow_le_pow_left₀ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  · apply pow_le_pow_left₀ (by apply div_nonneg <;> linarith)
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

lemma rpow_sq_div (x c : ℝ) (hx : 0 ≤ x) (hc : 0 < c) (r : ℝ) :
    ((x / c) ^ 2) ^ r = c ^ (-(2 * r)) * x ^ (2 * r) := by
  rw [div_pow, Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast x 2,
    ← Real.rpow_natCast c 2, ← Real.rpow_mul hx, ← Real.rpow_mul hc.le, Real.rpow_neg hc.le]
  push_cast; ring

/-- `Y_c ≍ K^{2/3}`: upper bound. -/
lemma isBigO_YK (c : ℝ) (hc : 0 ≤ c) : (fun K => YK c K) =O[atTop] P (2 / 3) := by
  refine isBigO_of_le_P (c ^ (1 / 3 : ℝ) * (4 * Real.pi) ^ (-(2 * (1 / 3 : ℝ)))) ?_
  filter_upwards [eventually_ge_atTop 2] with K hK
  have hN := NK_pos hK
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  rw [abs_of_nonneg (show 0 ≤ YK c K from Real.rpow_nonneg (mul_nonneg hc hN.le) _)]
  calc YK c K ≤ (c * ((K : ℝ) / (4 * Real.pi)) ^ 2) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (mul_nonneg hc hN.le)
          (mul_le_mul_of_nonneg_left (NK_bounds hK).2 hc) (by norm_num)
    _ = _ := by
        rw [Real.mul_rpow hc (by positivity), rpow_sq_div _ _ hK0 (by positivity)]
        simp only [P]; norm_num; ring

/-- `Y_c ≍ K^{2/3}`: lower bound. -/
lemma YK_ge (c : ℝ) (hc : 0 ≤ c) {K : ℕ} (hK : 2 ≤ K) :
    c ^ (1 / 3 : ℝ) * (8 * Real.pi) ^ (-(2 * (1 / 3 : ℝ))) * P (2 / 3) K ≤ YK c K := by
  have hN := NK_pos hK
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  calc c ^ (1 / 3 : ℝ) * (8 * Real.pi) ^ (-(2 * (1 / 3 : ℝ))) * P (2 / 3) K
      = (c * ((K : ℝ) / (8 * Real.pi)) ^ 2) ^ (1 / 3 : ℝ) := by
        rw [Real.mul_rpow hc (by positivity), rpow_sq_div _ _ hK0 (by positivity)]
        simp only [P]; norm_num; ring
    _ ≤ YK c K := Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_left (NK_bounds hK).1 hc) (by norm_num)

/-- `D₀ = N^{1/3}/3 ≫ K^{2/3}`. -/
lemma D0_ge {K : ℕ} (hK : 2 ≤ K) :
    (8 * Real.pi) ^ (-(2 * (1 / 3 : ℝ))) / 3 * P (2 / 3) K ≤ NK K ^ (1 / 3 : ℝ) / 3 := by
  have h := YK_ge 1 zero_le_one hK
  simp only [YK, one_mul, Real.one_rpow] at h
  linarith

/-- `Y_c → ∞`. -/
lemma YK_ev_ge (c : ℝ) (hc : 0 < c) (B : ℝ) : ∀ᶠ K : ℕ in atTop, B ≤ YK c K := by
  set c' := c ^ (1 / 3 : ℝ) * (8 * Real.pi) ^ (-(2 * (1 / 3 : ℝ)))
  have hc' : 0 < c' := by have := Real.pi_pos; positivity
  have ht := (P_tendsto_atTop (e := 2 / 3) (by norm_num)).eventually_ge_atTop (B / c')
  filter_upwards [ht, eventually_ge_atTop 2] with K hK hK2
  have h2 : c' * P (2 / 3) K ≤ YK c K := YK_ge c hc.le hK2
  rw [div_le_iff₀ hc'] at hK
  linarith [mul_comm (P (2 / 3) K) c']

/-- `log Y = O(K^δ)`. -/
lemma isBigO_log_YK (c : ℝ) (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ) :
    (fun K => Real.log (YK c K)) =O[atTop] P δ := by
  obtain ⟨C, hC⟩ := (isBigO_YK c hc.le).bound
  refine isBigO_of_le_P ((max C 1) ^ (3 / 2 * δ) / (3 / 2 * δ)) ?_
  filter_upwards [hC, eventually_ge_atTop 2, YK_ev_ge c hc 1] with K hK hK2 hY1
  have hY0 : 0 ≤ YK c K := by linarith
  have hd : 0 < 3 / 2 * δ := by positivity
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  have hP : 0 ≤ P (2 / 3) K := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hY0, abs_of_nonneg hP] at hK
  rw [abs_of_nonneg (Real.log_nonneg hY1)]
  refine (Real.log_le_rpow_div hY0 hd).trans ?_
  have : YK c K ^ (3 / 2 * δ) ≤ (max C 1) ^ (3 / 2 * δ) * P δ K := by
    calc YK c K ^ (3 / 2 * δ) ≤ (max C 1 * P (2 / 3) K) ^ (3 / 2 * δ) :=
          Real.rpow_le_rpow hY0 (hK.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hP)) hd.le
      _ = _ := by
          rw [Real.mul_rpow (by positivity) hP]; simp only [P]
          rw [← Real.rpow_mul (by linarith)]; congr 2; ring
  calc YK c K ^ (3 / 2 * δ) / (3 / 2 * δ) ≤ (max C 1) ^ (3 / 2 * δ) * P δ K / (3 / 2 * δ) :=
        div_le_div_of_nonneg_right this hd.le
    _ = _ := by ring

lemma YK_rel {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {K : ℕ} (hK : 2 ≤ K) :
    YK a K ≤ YK b K ∧ YK b K ≤ b / a * YK a K := by
  have hY₁3 := YK_cube a ha.le hK
  have hY₂3 := YK_cube b (by linarith) hK
  have hN := NK_pos hK
  have hY₁0 := YK_pos a ha hK
  have hm3 := (Odd.strictMono_pow (R := ℝ) (n := 3) (by decide))
  have hba : 1 ≤ b / a := by rw [le_div_iff₀ ha]; linarith
  refine ⟨hm3.le_iff_le.mp (by rw [hY₁3, hY₂3]; nlinarith), ?_⟩
  apply hm3.le_iff_le.mp
  rw [mul_pow, hY₂3, hY₁3]
  have hq : b / a ≤ (b / a) ^ 3 := by nlinarith [mul_le_mul hba hba zero_le_one (by linarith)]
  have : b * NK K = b / a * (a * NK K) := by field_simp
  rw [this]; exact mul_le_mul_of_nonneg_right hq (by positivity)

/-- `Y₁^{−5/2} Y₂ ≤ (b/a) a^{−1/2} · 4π/(K−1)`. -/
lemma YK_rpow_mul_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {K : ℕ} (hK : 2 ≤ K) :
    YK a K ^ (-(3 / 2 : ℝ) - 1) * YK b K ≤ b / a * (a ^ (-(1 / 2 : ℝ)) * (4 * Real.pi / ((K : ℝ) - 1))) := by
  have hY₁0 := YK_pos a ha hK
  have hN := NK_pos hK
  obtain ⟨-, h2⟩ := YK_rel ha hab hK
  have e1 : YK a K ^ (-(3 / 2 : ℝ) - 1) = YK a K ^ (-(3 / 2 : ℝ)) * (YK a K)⁻¹ := by
    rw [Real.rpow_sub hY₁0, Real.rpow_one, div_eq_mul_inv]
  have e2 : YK a K ^ (-(3 / 2 : ℝ)) = a ^ (-(1 / 2 : ℝ)) * (4 * Real.pi / ((K : ℝ) - 1)) := by
    have : YK a K ^ (-(3 / 2 : ℝ)) = (YK a K ^ 3) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hY₁0.le]; norm_num
    rw [this, YK_cube a ha.le hK, Real.mul_rpow ha.le hN.le, rpow_neg_half_NK hK]
  rw [e1, e2, mul_assoc, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by
    have : (1 : ℝ) < K := by exact_mod_cast hK
    have := Real.pi_pos
    have := Real.rpow_nonneg ha.le (-(1 / 2 : ℝ))
    apply mul_nonneg this; apply div_nonneg <;> linarith)
  rw [inv_mul_le_iff₀ hY₁0]; linarith [mul_comm (b / a) (YK a K)]

/-- **The test-function constant is linear in `T`**: `B ≤ C_{B,0} + C_{B,1} X` when `α₀ + β₀ ≤ KX`. -/
lemma Bg_le {MΦ DΦ IH : ℝ} (hM : 0 ≤ MΦ) (hD : 0 ≤ DΦ) (hI : 0 ≤ IH) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) {K : ℕ} (hK : 2 ≤ K) {α₀ β₀ X : ℝ} (hα : 0 ≤ α₀) (hβ : 0 ≤ β₀)
    (hX0 : 0 ≤ X) (hαβ : α₀ + β₀ ≤ K * X) :
    Bg MΦ DΦ IH (NK K) (YK a K) (YK b K) α₀ β₀ ≤
      MΦ * IH + 3 * DΦ * IH * b + MΦ * IH * (12 * Real.pi * (b / a) * a ^ (-(1 / 2 : ℝ))) * X := by
  have hN := NK_pos hK
  have hY₁0 := YK_pos a ha hK
  obtain ⟨h12, -⟩ := YK_rel ha hab hK
  have hY₂3 := YK_cube b (by linarith) hK
  have hK1 : (1 : ℝ) < K := by exact_mod_cast hK
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hpi := Real.pi_pos
  set Y₁ := YK a K
  set Y₂ := YK b K
  set N := NK K
  set S := (3 / 2 : ℝ) * Y₁ ^ (-(3 / 2 : ℝ) - 1)
  have hS0 : 0 ≤ S := by have := Real.rpow_pos_of_pos hY₁0 (-(3 / 2 : ℝ) - 1); positivity
  have hSY := YK_rpow_mul_le ha hab hK
  have hY21 : Y₂ - Y₁ ≤ Y₂ := by linarith
  have hd : 0 ≤ Y₂ - Y₁ := by linarith
  set inner := (DΦ * (3 * Y₂ ^ 2 / N) * IH + MΦ * (α₀ * S) * IH + MΦ * (IH * (β₀ * S))) * (Y₂ - Y₁)
  have hin0 : 0 ≤ inner := by positivity
  have h1 : DΦ * (3 * Y₂ ^ 2 / N) * IH * Y₂ = 3 * DΦ * IH * b := by
    have : Y₂ ^ 2 / N * Y₂ = b := by rw [div_mul_eq_mul_div, ← pow_succ, hY₂3]; field_simp
    calc DΦ * (3 * Y₂ ^ 2 / N) * IH * Y₂ = 3 * DΦ * IH * (Y₂ ^ 2 / N * Y₂) := by ring
      _ = _ := by rw [this]
  have hKK : (K : ℝ) * (4 * Real.pi / ((K : ℝ) - 1)) ≤ 8 * Real.pi := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  have h2 : (MΦ * (α₀ * S) * IH + MΦ * (IH * (β₀ * S))) * Y₂ ≤
      MΦ * IH * (12 * Real.pi * (b / a) * a ^ (-(1 / 2 : ℝ))) * X := by
    have hA : 0 ≤ a ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg ha.le _
    have hba : 0 ≤ b / a := div_nonneg (by linarith) ha.le
    have e : (MΦ * (α₀ * S) * IH + MΦ * (IH * (β₀ * S))) * Y₂ =
        MΦ * IH * (α₀ + β₀) * (3 / 2 * (Y₁ ^ (-(3 / 2 : ℝ) - 1) * Y₂)) := by simp only [S]; ring
    rw [e]
    calc MΦ * IH * (α₀ + β₀) * (3 / 2 * (Y₁ ^ (-(3 / 2 : ℝ) - 1) * Y₂))
        ≤ MΦ * IH * ((K : ℝ) * X) *
            (3 / 2 * (b / a * (a ^ (-(1 / 2 : ℝ)) * (4 * Real.pi / ((K : ℝ) - 1))))) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hαβ (by positivity))
            (mul_le_mul_of_nonneg_left hSY (by norm_num)) (by
              have := Real.rpow_pos_of_pos hY₁0 (-(3 / 2 : ℝ) - 1)
              have : 0 ≤ YK b K := (YK_pos b (by linarith) hK).le
              positivity) (by positivity)
      _ = MΦ * IH * X * (3 / 2 * (b / a) * a ^ (-(1 / 2 : ℝ))) *
            ((K : ℝ) * (4 * Real.pi / ((K : ℝ) - 1))) := by ring
      _ ≤ MΦ * IH * X * (3 / 2 * (b / a) * a ^ (-(1 / 2 : ℝ))) * (8 * Real.pi) :=
          mul_le_mul_of_nonneg_left hKK (by positivity)
      _ = _ := by ring
  have hinner : inner ≤ 3 * DΦ * IH * b + MΦ * IH * (12 * Real.pi * (b / a) * a ^ (-(1 / 2 : ℝ))) * X := by
    have hp : 0 ≤ DΦ * (3 * Y₂ ^ 2 / N) * IH + MΦ * (α₀ * S) * IH + MΦ * (IH * (β₀ * S)) := by
      positivity
    calc inner ≤ (DΦ * (3 * Y₂ ^ 2 / N) * IH + MΦ * (α₀ * S) * IH + MΦ * (IH * (β₀ * S))) * Y₂ :=
          mul_le_mul_of_nonneg_left hY21 hp
      _ = DΦ * (3 * Y₂ ^ 2 / N) * IH * Y₂ + (MΦ * (α₀ * S) * IH + MΦ * (IH * (β₀ * S))) * Y₂ := by ring
      _ ≤ _ := by rw [h1]; linarith
  unfold Bg
  calc max (MΦ * IH) inner ≤ MΦ * IH + inner := max_le_add_of_nonneg (by positivity) hin0
    _ ≤ _ := by linarith

/-- `T_K = ⌈K^{1−θ+ε}⌉`. -/
noncomputable def Tk (θ ε : ℝ) (K : ℕ) : ℕ := ⌈(K : ℝ) ^ (1 - θ + ε)⌉₊

lemma Tk_bounds (θ ε : ℝ) (hτ : 0 ≤ 1 - θ + ε) {K : ℕ} (hK : 1 ≤ K) :
    (K : ℝ) ^ (1 - θ + ε) ≤ Tk θ ε K ∧ (Tk θ ε K : ℝ) ≤ 2 * P (1 - θ + ε) K := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h1 : 1 ≤ (K : ℝ) ^ (1 - θ + ε) := Real.one_le_rpow hK1 hτ
  refine ⟨Nat.le_ceil _, ?_⟩
  have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ (K : ℝ) ^ (1 - θ + ε))
  simp only [P, Tk]; linarith

lemma isBigO_Tk (θ ε : ℝ) (hτ : 0 ≤ 1 - θ + ε) :
    (fun K => (Tk θ ε K : ℝ)) =O[atTop] P (1 - θ + ε) := by
  refine isBigO_of_le_P 2 ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact (Tk_bounds θ ε hτ hK).2

/-! ## Big-O combinators -/

lemma bo_constMul {f : ℕ → ℝ} {e : ℝ} (c : ℝ) (hf : f =O[atTop] P e) :
    (fun K => c * f K) =O[atTop] P e := hf.const_mul_left c

lemma bo_div {f g : ℕ → ℝ} {a b : ℝ} (hf : f =O[atTop] P a) (hg : (fun K => 1 / g K) =O[atTop] P b) :
    (fun K => f K / g K) =O[atTop] P (a + b) :=
  (isBigO_mulP hf hg).congr_left (fun K => by rw [mul_one_div])

lemma bo_pow {f : ℕ → ℝ} {a : ℝ} (hf : f =O[atTop] P a) (n : ℕ) :
    (fun K => f K ^ n) =O[atTop] P (n * a) := by
  refine (hf.pow n).trans_eventuallyEq ?_
  filter_upwards [eventually_one_le] with K hK
  simp only [P]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), mul_comm]

lemma bo_rpow_P (a x : ℝ) : (fun K : ℕ => ((K : ℝ) ^ a) ^ x) =O[atTop] P (a * x) := by
  refine (isBigO_refl (P (a * x)) atTop).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_one_le] with K hK
  simp only [P]; rw [← Real.rpow_mul (by linarith)]

lemma bo_npow_P (a : ℝ) (n : ℕ) : (fun K : ℕ => ((K : ℝ) ^ a) ^ n) =O[atTop] P (n * a) :=
  bo_pow (isBigO_refl (P a) atTop) n

lemma bo_inv_natpow (n : ℕ) : (fun K : ℕ => 1 / (K : ℝ) ^ n) =O[atTop] P (-(n : ℝ)) := by
  refine (isBigO_refl (P (-(n : ℝ))) atTop).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_one_le] with K hK
  simp only [P]
  rw [Real.rpow_neg (by linarith), Real.rpow_natCast, one_div]

lemma bo_tendsto {f : ℕ → ℝ} {e : ℝ} (hf : f =O[atTop] P e) (he : e < 0) :
    Tendsto f atTop (𝓝 0) := hf.trans_tendsto (P_tendsto he)

lemma isBigO_sqrt_YK (c : ℝ) (hc : 0 ≤ c) : (fun K => Real.sqrt (YK c K)) =O[atTop] P (1 / 3) := by
  obtain ⟨C, hC⟩ := (isBigO_YK c hc).bound
  refine isBigO_of_le_P (Real.sqrt (max C 0)) ?_
  filter_upwards [hC, eventually_one_le] with K hK h1
  have hP : 0 ≤ P (2 / 3) K := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hP] at hK
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  calc Real.sqrt (YK c K) ≤ Real.sqrt (max C 0 * P (2 / 3) K) :=
        Real.sqrt_le_sqrt ((le_abs_self _).trans (hK.trans (mul_le_mul_of_nonneg_right
          (le_max_left _ _) hP)))
    _ = Real.sqrt (max C 0) * P (1 / 3) K := by
        rw [Real.sqrt_mul (le_max_right _ _)]; congr 1
        simp only [P]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]; norm_num

lemma isBigO_invD0 : (fun K => 1 / (NK K ^ (1 / 3 : ℝ) / 3)) =O[atTop] P (-(2 / 3)) := by
  set c := (8 * Real.pi) ^ (-(2 * (1 / 3 : ℝ))) / 3
  have hc : 0 < c := by have := Real.pi_pos; positivity
  refine isBigO_of_le_P c⁻¹ ?_
  filter_upwards [eventually_ge_atTop 2] with K hK
  have h := D0_ge hK
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hP : 0 < P (2 / 3) K := Real.rpow_pos_of_pos (by linarith) _
  have hD : 0 < NK K ^ (1 / 3 : ℝ) / 3 := by have := Real.rpow_pos_of_pos (NK_pos hK) (1 / 3 : ℝ); positivity
  rw [abs_of_pos (by positivity)]
  have e : P (-(2 / 3)) K = (P (2 / 3) K)⁻¹ := by
    simp only [P]; rw [Real.rpow_neg (by linarith)]
  rw [e, one_div, ← mul_inv]
  exact inv_anti₀ (by positivity) h

lemma isBigO_invY12 (c : ℝ) (hc : 0 < c) (n : ℕ) :
    (fun K => 1 / YK c K ^ n) =O[atTop] P (-(n * (2 / 3))) := by
  set c' := c ^ (1 / 3 : ℝ) * (8 * Real.pi) ^ (-(2 * (1 / 3 : ℝ)))
  have hc' : 0 < c' := by have := Real.pi_pos; positivity
  refine isBigO_of_le_P (c' ^ n)⁻¹ ?_
  filter_upwards [eventually_ge_atTop 2] with K hK
  have h := YK_ge c hc.le hK
  have hK1 : (1 : ℝ) < K := by exact_mod_cast hK
  have hP : 0 < P (2 / 3) K := Real.rpow_pos_of_pos (by linarith) _
  have hY : 0 < YK c K := YK_pos c hc hK
  rw [abs_of_pos (by positivity)]
  have e : P (-(n * (2 / 3))) K = ((P (2 / 3) K) ^ n)⁻¹ := by
    simp only [P]; rw [Real.rpow_neg (by linarith), ← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
      mul_comm]
  rw [e, one_div, ← mul_inv, ← mul_pow]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h n)

/-! ## The finite-`K` theorem -/

lemma norm_f3_le (t : ℤ) : ‖f3 t‖ ≤ C0 :=
  (norm_tsum_le_tsum_norm (theoremD t).1).trans (theoremD t).2.1

lemma card_Icc_T (T : ℕ) : ((Icc (-(T : ℤ)) T).card : ℝ) = 2 * T + 1 := by
  rw [Int.card_Icc]
  rw [show ((T : ℤ) + 1 - -(T : ℤ)) = ((2 * T + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  push_cast; ring

set_option maxHeartbeats 16000000 in
/-- **Theorem A, finite-`K` form** (with the `t`-sum cut at `T_K = ⌈K^{1−θ+ε}⌉`): assuming
`TraceFormulaP3`, `ClassNumberFormula`, `DimFormula`, `TruncationGRH` and `PrimeSumsGRH`, for
`8/9 < θ < 1` and all small `ε > 0`,
`M₃(K) − (2ζ(2)Ĥ₀(0))⁻¹ Σ_{|t|≤T_K} f₃(t) J_K(t)/J(0) → 0` as `K → ∞`. -/
theorem theoremA_finiteK {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hΦs : ∀ y, Φ y ≠ 0 → a ≤ y ∧ y ≤ b) (hJ0 : J0 Φ a b ≠ 0)
    {H0 : ℝ → ℝ} (hG : IsBump H0) (heven : ∀ v, H0 (-v) = H0 v) (hI0 : ∫ v, H0 v ≠ 0)
    (θ : ℝ) (hθ1 : 8 / 9 < θ) (hθ2 : θ < 1) (dimS : ℕ → ℝ) (hdim : DimFormula dimS)
    (Tr : ℕ → ℕ → ℝ) (Hc : ℕ → ℝ) (Lv : ℤ → ℝ) (hTF : TraceFormulaP3 Tr Hc)
    (hCN : ClassNumberFormula Hc Lv) (hTG : TruncationGRH Lv) (hyp : PrimeSumsGRH) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      Tendsto (fun K : ℕ => ‖(M3 Φ H0 θ dimS Tr b K : ℂ) -
        ((3 / (Real.pi ^ 2 * ∫ v, H0 v) : ℝ) : ℂ) * ∑ t ∈ Icc (-(Tk θ ε K : ℤ)) (Tk θ ε K),
          f3 t * (JK Φ H0 a b (κK θ K) t : ℂ) / (J0 Φ a b : ℂ)‖) atTop (𝓝 0) := by
  obtain ⟨ε₁, hε₁, hex⟩ := exponents_negative θ hθ1 hθ2
  refine ⟨min ε₁ (1 / 100), lt_min hε₁ (by norm_num), fun ε hε hεlt => ?_⟩
  have hεa : ε < ε₁ := lt_of_lt_of_le hεlt (min_le_left _ _)
  have hεb : ε < 1 / 100 := lt_of_lt_of_le hεlt (min_le_right _ _)
  obtain ⟨-, -, he3, he4, hμ⟩ := hex ε hε hεa
  set τ : ℝ := 1 - θ + ε with hτdef
  set μ : ℝ := 2 * (1 - θ) + 8 * ε with hμdef
  have hτ0 : 0 ≤ τ := by linarith
  have hμ0 : 0 ≤ μ := by linarith
  set e3' : ℝ := τ + 2 * ε + μ * (-(1 / 2) + ε)
  set e4' : ℝ := 2 * τ + 1 / 3 + μ * (1 / 2 + ε) - 2 / 3
  have he3' : e3' < 0 := by
    have : e3 θ ε = e3' := by unfold e3; simp only [e3', τ, μ]; ring
    linarith
  have he4' : e4' < 0 := by
    have : e4 θ ε = e4' := by unfold e4; simp only [e4', τ, μ]; ring
    linarith
  have hμe : -(1 / 6) ≤ μ * (-(1 / 2) + ε) := by nlinarith
  have he3def : e3' = τ + 2 * ε + μ * (-(1 / 2) + ε) := rfl
  have he4def : e4' = 2 * τ + 1 / 3 + μ * (1 / 2 + ε) - 2 / 3 := rfl
  set δ : ℝ := min (min (-e3') (-e4')) (1 / 30) / 4
  have hδ : 0 < δ := by
    simp only [δ]; apply div_pos _ (by norm_num); exact lt_min (lt_min (by linarith) (by linarith)) (by norm_num)
  have hδ3 : δ ≤ -e3' / 4 := by
    simp only [δ]; apply div_le_div_of_nonneg_right _ (by norm_num)
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hδ4 : δ ≤ -e4' / 4 := by
    simp only [δ]; apply div_le_div_of_nonneg_right _ (by norm_num)
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hδ30 : δ ≤ 1 / 120 := by
    simp only [δ]
    have : min (min (-e3') (-e4')) (1 / 30) ≤ 1 / 30 := min_le_right _ _
    linarith
  -- `Φ`
  have hΦ1 : ContDiff ℝ 1 Φ := hΦ.of_le (by exact_mod_cast le_top)
  have hΦc : HasCompactSupport Φ := HasCompactSupport.intro (isCompact_Icc (a := a) (b := b))
    (fun y hy => by by_contra h; exact hy (Set.mem_Icc.mpr (hΦs y h)))
  obtain ⟨MΦ, hMΦ⟩ := hΦ1.continuous.bounded_above_of_compact_support hΦc
  obtain ⟨DΦ, hDΦ⟩ := (hΦ1.continuous_deriv le_rfl).bounded_above_of_compact_support hΦc.deriv
  have hMΦ' : ∀ y, |Φ y| ≤ MΦ := fun y => by simpa [Real.norm_eq_abs] using hMΦ y
  have hDΦ' : ∀ y, |deriv Φ y| ≤ DΦ := fun y => by simpa [Real.norm_eq_abs] using hDΦ y
  have hM0 : 0 ≤ MΦ := le_trans (abs_nonneg _) (hMΦ' 0)
  have hD0 : 0 ≤ DΦ := le_trans (abs_nonneg _) (hDΦ' 0)
  -- the constants
  obtain ⟨C₇, C₉, K₀, hPA⟩ := prime_average hΦ1 ha hab hΦs MΦ DΦ hMΦ' hDΦ' hG heven hI0 θ
    (by linarith) hθ2 dimS hdim Tr Hc Lv hTF hCN hTG hyp ε hε (by linarith) 1 15 (by norm_num)
  obtain ⟨Cd, hCd, hDen⟩ := denominator hΦ1 ha hab hΦs MΦ DΦ hMΦ' hDΦ' hG heven hI0 hyp
  obtain ⟨C10, hC10, hL10⟩ := lemma10 ε hε (by linarith)
  have hC0 : 0 ≤ C0 := le_trans (norm_nonneg _) (norm_f3_le 0)
  set c : ℝ := 3 / (Real.pi ^ 2 * ∫ v, H0 v)
  set IH : ℝ := ∫ v, |H0 v|
  have hIH : 0 ≤ IH := integral_nonneg (fun _ => abs_nonneg _)
  set Jz : ℝ := J0 Φ a b
  have hJz : 0 < |Jz| := abs_pos.mpr hJ0
  set Jabs : ℝ := (∫ y in a..b, |Φ y| * y ^ (-(2 / 3 : ℝ))) * IH
  have hJabs : 0 ≤ Jabs := by
    apply mul_nonneg _ hIH
    apply intervalIntegral.integral_nonneg hab (fun y hy => ?_)
    have : 0 < y := lt_of_lt_of_le ha hy.1
    exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg this.le _)
  set CB0 : ℝ := MΦ * IH + 3 * DΦ * IH * b
  set CB1 : ℝ := MΦ * IH * (12 * Real.pi * (b / a) * a ^ (-(1 / 2 : ℝ)))
  have hCB0 : 0 ≤ CB0 := by have : 0 ≤ b := by linarith
                            positivity
  have hCB1 : 0 ≤ CB1 := by have := Real.rpow_nonneg ha.le (-(1 / 2 : ℝ))
                            have : 0 ≤ b / a := div_nonneg (by linarith) ha.le
                            have := Real.pi_pos; positivity
  -- the functions of `K`
  set Tf : ℕ → ℝ := fun K => (Tk θ ε K : ℝ)
  set Mf : ℕ → ℝ := fun K => (K : ℝ) ^ μ
  set B1 : ℕ → ℝ := fun K => Bg MΦ DΦ IH (NK K) (YK a K) (YK b K) (((K : ℝ) - 1) * Tf K / 2)
    ((K : ℝ) ^ θ * Tf K / 2)
  set B0 : ℕ → ℝ := fun K => Bg MΦ DΦ IH (NK K) (YK a K) (YK b K) 0 0
  set X : ℕ → ℝ := fun K => (Tf K + 1) * (K : ℝ) ^ (2 * ε) *
    (Tf K ^ 3 / (K : ℝ) ^ 2 + 1 / K + Mf K ^ (-(1 / 2 : ℝ) + ε)) + 1 / (K : ℝ) ^ 1
  set p1 : ℕ → ℝ := fun K => MΦ * ((YK b K + 1) * Real.log (YK b K)) * (|C₇| * X K)
  set q1 : ℕ → ℝ := fun K => C₉ * B1 K * Real.sqrt (YK b K) * Real.log (YK b K) ^ 2 *
    Mf K ^ (1 / 2 + ε)
  set q2 : ℕ → ℝ := fun K => 12 * (Nat.factorial 15 : ℝ) * B1 K * Mf K ^ 15 * YK b K *
    (Real.log (YK b K) + 1) / YK a K ^ (15 - 3)
  set p2 : ℕ → ℝ := fun K => |c| * ((2 * Tf K + 1) * (q1 K + q2 K))
  set E1 : ℕ → ℝ := fun K => p1 K + p2 K
  set E2 : ℕ → ℝ := fun K => Cd * B0 K * Real.sqrt (YK b K) * Real.log (YK b K) ^ 2 /
    |∫ v, H0 v|
  set D0 : ℕ → ℝ := fun K => NK K ^ (1 / 3 : ℝ) / 3
  set Lb : ℕ → ℝ := fun K => |c| * ((2 * Tf K + 1) * ((C0 + C10) * Jabs))
  set F : ℕ → ℝ := fun K => |c| * ((2 * Tf K + 1) * (C10 * Mf K ^ (-(1 / 2 : ℝ) + ε) * Jabs)) / |Jz|
  -- big-O facts
  have hT : Tf =O[atTop] P τ := isBigO_Tk θ ε hτ0
  have hT1 : (fun K => Tf K + 1) =O[atTop] P τ := isBigO_addP hT (isBigO_const_P 1 hτ0) le_rfl le_rfl
  have h2T1 : (fun K => 2 * Tf K + 1) =O[atTop] P τ :=
    isBigO_addP (bo_constMul 2 hT) (isBigO_const_P 1 hτ0) le_rfl le_rfl
  have hBle : ∀ᶠ K : ℕ in atTop, 0 ≤ B1 K ∧ B1 K ≤ CB0 + CB1 * Tf K := by
    filter_upwards [eventually_ge_atTop 2] with K hK
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
    have hT0 : 0 ≤ Tf K := Nat.cast_nonneg _
    have hσK : (K : ℝ) ^ θ ≤ K := by
      calc (K : ℝ) ^ θ ≤ (K : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK1 hθ2.le
        _ = K := Real.rpow_one _
    have hσ0 : 0 ≤ (K : ℝ) ^ θ := Real.rpow_nonneg (by linarith) _
    refine ⟨le_trans (by positivity) (le_max_left _ _), ?_⟩
    exact Bg_le hM0 hD0 hIH ha hab hK (by have : 0 ≤ (K : ℝ) - 1 := by linarith
                                          positivity) (by positivity) hT0
      (by nlinarith)
  have hB1 : B1 =O[atTop] P τ := by
    refine (IsBigO.of_bound 1 ?_).trans (isBigO_addP (isBigO_const_P CB0 hτ0) (bo_constMul CB1 hT)
      le_rfl le_rfl)
    filter_upwards [hBle, eventually_ge_atTop 1] with K hK _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg hK.1,
      abs_of_nonneg (by have : 0 ≤ Tf K := Nat.cast_nonneg _; positivity)]
    exact hK.2
  have hB0 : B0 =O[atTop] P 0 := by
    refine (IsBigO.of_bound 1 ?_).trans (isBigO_const_P CB0 le_rfl)
    filter_upwards [eventually_ge_atTop 2] with K hK
    have h := Bg_le hM0 hD0 hIH ha hab hK le_rfl le_rfl le_rfl (by simp)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (le_trans (by positivity) (le_max_left _ _)),
      abs_of_nonneg hCB0]
    simpa using h
  have hY2 := isBigO_YK b (by linarith)
  have hY21 : (fun K => YK b K + 1) =O[atTop] P (2 / 3) :=
    isBigO_addP hY2 (isBigO_const_P 1 (by norm_num)) le_rfl le_rfl
  have hb0 : 0 < b := by linarith
  have hlog := isBigO_log_YK b hb0 hδ
  have hlog1 : (fun K => Real.log (YK b K) + 1) =O[atTop] P δ :=
    isBigO_addP hlog (isBigO_const_P 1 hδ.le) le_rfl le_rfl
  have hlog2 : (fun K => Real.log (YK b K) ^ 2) =O[atTop] P (2 * δ) :=
    (bo_pow hlog 2).trans (isBigO_P_mono (le_of_eq (by push_cast; ring)))
  have hsq := isBigO_sqrt_YK b hb0.le
  have hinvD := isBigO_invD0
  -- `X = O(K^{e₃})`
  have hX : X =O[atTop] P e3' := by
    have hq : (fun K => Tf K ^ 3 / (K : ℝ) ^ 2) =O[atTop] P ((3 : ℕ) * τ + -((2 : ℕ) : ℝ)) :=
      bo_div (bo_pow hT 3) (bo_inv_natpow 2)
    have hinvK : (fun K : ℕ => 1 / (K : ℝ)) =O[atTop] P (-((1 : ℕ) : ℝ)) :=
      (bo_inv_natpow 1).congr_left (fun K => by rw [pow_one])
    have hMe : (fun K => Mf K ^ (-(1 / 2 : ℝ) + ε)) =O[atTop] P (μ * (-(1 / 2) + ε)) :=
      bo_rpow_P μ _
    have hs : (fun K => Tf K ^ 3 / (K : ℝ) ^ 2 + 1 / K + Mf K ^ (-(1 / 2 : ℝ) + ε)) =O[atTop]
        P (μ * (-(1 / 2) + ε)) :=
      isBigO_addP (isBigO_addP hq hinvK (by push_cast; linarith) (by push_cast; linarith)) hMe
        le_rfl le_rfl
    have hX1 : (fun K => (Tf K + 1) * (K : ℝ) ^ (2 * ε)) =O[atTop] P (τ + 2 * ε) :=
      isBigO_mulP hT1 (isBigO_refl (P (2 * ε)) atTop)
    exact isBigO_addP (isBigO_mulP hX1 hs) (bo_inv_natpow 1) le_rfl (by push_cast; linarith [he3def])
  -- the five pieces tend to `0`
  have t1 : Tendsto (fun K => p1 K * (1 / D0 K)) atTop (𝓝 0) := by
    have h : p1 =O[atTop] P (2 / 3 + δ + e3') :=
      isBigO_mulP (bo_constMul MΦ (isBigO_mulP hY21 hlog)) (bo_constMul |C₇| hX)
    exact bo_tendsto (isBigO_mulP h hinvD) (by linarith)
  have hq1 : q1 =O[atTop] P (τ + 1 / 3 + 2 * δ + μ * (1 / 2 + ε)) :=
    isBigO_mulP (isBigO_mulP (isBigO_mulP (bo_constMul C₉ hB1) hsq) hlog2) (bo_rpow_P μ _)
  have hq2 : q2 =O[atTop] P (τ + (15 : ℕ) * μ + 2 / 3 + δ + -(((15 - 3 : ℕ) : ℝ) * (2 / 3))) :=
    bo_div (isBigO_mulP (isBigO_mulP (isBigO_mulP (bo_constMul _ hB1) (bo_npow_P μ 15)) hY2) hlog1)
      (isBigO_invY12 a ha (15 - 3))
  have t2 : Tendsto (fun K => p2 K * (1 / D0 K)) atTop (𝓝 0) := by
    have h : p2 =O[atTop] P (τ + (τ + 1 / 3 + 2 * δ + μ * (1 / 2 + ε))) :=
      bo_constMul |c| (isBigO_mulP h2T1 (isBigO_addP hq1 hq2 le_rfl (by push_cast; nlinarith)))
    exact bo_tendsto (isBigO_mulP h hinvD) (by linarith [he4def])
  have tE1 : Tendsto (fun K => E1 K / D0 K) atTop (𝓝 0) := by
    have := t1.add t2
    rw [add_zero] at this
    exact this.congr (fun K => by simp only [E1]; ring)
  have hE2 : E2 =O[atTop] P (0 + 1 / 3 + 2 * δ) :=
    (bo_constMul (1 / |∫ v, H0 v|) (isBigO_mulP (isBigO_mulP (bo_constMul Cd hB0) hsq) hlog2)).congr_left
      (fun K => by simp only [E2]; ring)
  have tE2 : Tendsto (fun K => E2 K / D0 K) atTop (𝓝 0) :=
    (bo_tendsto (isBigO_mulP hE2 hinvD) (by linarith)).congr (fun K => by ring)
  have hLb : Lb =O[atTop] P (τ + 0) :=
    bo_constMul |c| (isBigO_mulP h2T1 (isBigO_const_P _ le_rfl))
  have tLE : Tendsto (fun K => Lb K * E2 K / D0 K) atTop (𝓝 0) :=
    (bo_tendsto (isBigO_mulP hLb (isBigO_mulP hE2 hinvD)) (by linarith)).congr (fun K => by ring)
  have tF : Tendsto F atTop (𝓝 0) := by
    have h : F =O[atTop] P (τ + (μ * (-(1 / 2) + ε) + 0)) :=
      (bo_constMul (|c| / |Jz|) (isBigO_mulP h2T1 (isBigO_mulP (bo_constMul C10 (bo_rpow_P μ _))
        (isBigO_const_P Jabs le_rfl)))).congr_left (fun K => by simp only [F]; ring)
    exact bo_tendsto h (by linarith [he3def])
  set g : ℕ → ℝ := fun K => 2 * (|Jz| * E1 K + Lb K * E2 K) / (D0 K * Jz ^ 2) + F K
  have tg : Tendsto g atTop (𝓝 0) := by
    have := ((tE1.const_mul (2 * |Jz| / Jz ^ 2)).add (tLE.const_mul (2 / Jz ^ 2))).add tF
    simp only [mul_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with K hK
    have hD : D0 K ≠ 0 := by
      have := Real.rpow_pos_of_pos (NK_pos hK) (1 / 3 : ℝ); simp only [D0]; positivity
    have hJ2 : Jz ^ 2 ≠ 0 := by positivity
    simp only [g]; field_simp
  -- the eventual bound
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ tg
  have ev4 : ∀ᶠ K : ℕ in atTop, Tf K ≤ Real.sqrt a / (8 * Real.pi) * K := by
    have h := bo_tendsto (bo_div hT ((bo_inv_natpow 1).congr_left (fun K => by rw [pow_one])))
      (show τ + -((1 : ℕ) : ℝ) < 0 by push_cast; linarith)
    have hc1 : 0 < Real.sqrt a / (8 * Real.pi) := by
      have := Real.sqrt_pos.mpr ha; have := Real.pi_pos; positivity
    filter_upwards [h.eventually (ge_mem_nhds hc1), eventually_ge_atTop 1] with K hK hK1
    have : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    rwa [div_le_iff₀ this] at hK
  have ev5 : ∀ᶠ K : ℕ in atTop, E2 K ≤ D0 K * |Jz| / 2 := by
    filter_upwards [tE2.eventually (ge_mem_nhds (half_pos hJz)), eventually_ge_atTop 2] with K hK hK2
    have hD : 0 < D0 K := by
      have := Real.rpow_pos_of_pos (NK_pos hK2) (1 / 3 : ℝ); simp only [D0]; positivity
    rw [div_le_iff₀ hD] at hK; linarith
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop K₀, eventually_ge_atTop 2,
    YK_ev_ge a ha 2, ev4, ev5] with K hK₀ hK2 hY1 hT2 hgap
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  obtain ⟨hTlow, -⟩ := Tk_bounds θ ε hτ0 (by omega : 1 ≤ K)
  have hM1 : 1 ≤ Mf K := Real.one_le_rpow hK1 hμ0
  have hD0p : 0 < D0 K := by
    have := Real.rpow_pos_of_pos (NK_pos hK2) (1 / 3 : ℝ); simp only [D0]; positivity
  have hPAK := hPA K hK₀ hY1 (Tk θ ε K) hTlow hT2 (Mf K) hM1
  -- the integrals
  have hint : ∀ t : ℤ, ∫ x in YK a K..YK b K, gK Φ H0 θ K t x = D0 K * JK Φ H0 a b (κK θ K) t := by
    intro t
    obtain ⟨h12, -⟩ := YK_rel ha hab hK2
    rw [show gK Φ H0 θ K t = gfun Φ H0 (NK K) (((K : ℝ) - 1) * t / 2) ((K : ℝ) ^ θ * t / 2) from rfl,
      integral_gfun hΦ1.continuous ha hG heven (NK_pos hK2) _ _ (YK_pos a ha hK2) h12
        (YK_cube a ha.le hK2) (YK_cube b (by linarith) hK2), integral_gsub_eq Φ H0 θ ha hab hK2 t]
  set num : ℝ := ∑ p ∈ primesUpTo (YK b K), Real.log p * Φ ((p : ℝ) ^ 3 / NK K) *
      V3 H0 K ((K : ℝ) ^ θ) dimS Tr p
  set den : ℝ := ∑ p ∈ primesUpTo (YK b K), Real.log p * Φ ((p : ℝ) ^ 3 / NK K)
  set L : ℂ := (c : ℂ) * ∑ t ∈ Icc (-(Tk θ ε K : ℤ)) (Tk θ ε K),
    FM t (Mf K) * (JK Φ H0 a b (κK θ K) t : ℂ)
  have hnum : ‖(num : ℂ) - (D0 K : ℂ) * L‖ ≤ E1 K := by
    have e : (c : ℂ) * ∑ t ∈ Icc (-(Tk θ ε K : ℤ)) (Tk θ ε K),
        FM t (Mf K) * ((∫ x in YK a K..YK b K, gK Φ H0 θ K t x : ℝ) : ℂ) = (D0 K : ℂ) * L := by
      simp only [hint, L, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      push_cast; ring
    rw [← e, show ((num : ℝ) : ℂ) = ∑ p ∈ primesUpTo (YK b K), ((Real.log p * Φ ((p : ℝ) ^ 3 / NK K) *
      V3 H0 K ((K : ℝ) ^ θ) dimS Tr p : ℝ) : ℂ) from Complex.ofReal_sum _ _]
    exact hPAK
  have hden : |den - D0 K * Jz| ≤ E2 K := by
    have h := hDen K hK2 hY1
    rw [integral_den_eq Φ ha hab hK2] at h
    exact h
  -- `‖L‖ ≤ Lb`
  have hFM : ∀ t : ℤ, ‖FM t (Mf K)‖ ≤ C0 + C10 := by
    intro t
    have h1 := hL10 t (Mf K) (by linarith)
    have h2 : Mf K ^ (-(1 / 2 : ℝ) + ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM1 (by linarith)
    calc ‖FM t (Mf K)‖ ≤ ‖f3 t‖ + ‖FM t (Mf K) - f3 t‖ := by
          have := norm_add_le (f3 t) (FM t (Mf K) - f3 t); simpa using this
      _ ≤ C0 + C10 * 1 := add_le_add (norm_f3_le t)
          (h1.trans (mul_le_mul_of_nonneg_left h2 hC10.le))
      _ = _ := by ring
  have hJKb : ∀ t : ℤ, |JK Φ H0 a b (κK θ K) t| ≤ Jabs := fun t =>
    abs_JK_le hΦ1.continuous hG heven ha hab _ t
  have hL : ‖L‖ ≤ Lb K := by
    simp only [L, Lb]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (norm_sum_le _ _).trans ?_
    rw [← card_Icc_T, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ (fun t _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hFM t) (hJKb t) (abs_nonneg _) (by linarith [hC10])
  -- the ratio
  have hr := ratio_bound num den (D0 K) Jz L hD0p hJ0 (hden.trans hgap)
  have hr' : ‖(num : ℂ) / (den : ℂ) - L / (Jz : ℂ)‖ ≤
      2 * (|Jz| * E1 K + Lb K * E2 K) / (D0 K * Jz ^ 2) := by
    refine hr.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact add_le_add (mul_le_mul_of_nonneg_left hnum (abs_nonneg _))
      (mul_le_mul hL hden (abs_nonneg _) (le_trans (norm_nonneg _) hL))
  -- replacing `F_M` by `f₃`
  have hJzc : (Jz : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hJ0
  have e2 : L / (Jz : ℂ) - (c : ℂ) * ∑ t ∈ Icc (-(Tk θ ε K : ℤ)) (Tk θ ε K),
      f3 t * (JK Φ H0 a b (κK θ K) t : ℂ) / (Jz : ℂ) =
      (c : ℂ) * (∑ t ∈ Icc (-(Tk θ ε K : ℤ)) (Tk θ ε K),
        (FM t (Mf K) - f3 t) * (JK Φ H0 a b (κK θ K) t : ℂ)) / (Jz : ℂ) := by
    simp only [L]
    rw [eq_div_iff hJzc, sub_mul, div_mul_cancel₀ _ hJzc, Finset.mul_sum, Finset.mul_sum,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    field_simp
  have hF : ‖(c : ℂ) * (∑ t ∈ Icc (-(Tk θ ε K : ℤ)) (Tk θ ε K),
        (FM t (Mf K) - f3 t) * (JK Φ H0 a b (κK θ K) t : ℂ)) / (Jz : ℂ)‖ ≤ F K := by
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [F]
    rw [mul_div_assoc, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply div_le_div_of_nonneg_right _ hJz.le
    refine (norm_sum_le _ _).trans ?_
    rw [← card_Icc_T, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ (fun t _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hL10 t (Mf K) (by linarith)) (hJKb t) (abs_nonneg _)
      (mul_nonneg hC10.le (Real.rpow_nonneg (le_trans zero_le_one hM1) _))
  -- conclusion
  have hM3 : (M3 Φ H0 θ dimS Tr b K : ℂ) = (num : ℂ) / (den : ℂ) := by
    rw [M3, Complex.ofReal_div]
  rw [hM3]
  calc _ = ‖((num : ℂ) / (den : ℂ) - L / (Jz : ℂ)) + (L / (Jz : ℂ) - (c : ℂ) *
        ∑ t ∈ Icc (-(Tk θ ε K : ℤ)) (Tk θ ε K), f3 t * (JK Φ H0 a b (κK θ K) t : ℂ) / (Jz : ℂ))‖ := by
        congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ g K := by rw [e2]; exact add_le_add hr' hF

end CubeMurmurations
