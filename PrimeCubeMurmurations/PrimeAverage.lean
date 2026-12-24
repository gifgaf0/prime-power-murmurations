import PrimeCubeMurmurations.Reductions

/-!
# Stage 3b: the prime average (Section 6, items 4–6)

For each `t`, the per-prime factor of `prop7_reduced` is the value at `x = p` of the test function
`g_t(x) = Φ(x³/N) cos(α x^{−3/2}) Ĥ₀(β x^{−3/2})`, `α = (K−1)t/2`, `β = σt/2`.
This file
* shows that `Ĥ₀` is `C¹` with `|Ĥ₀′| ≤ ∫|H₀|` (`Hr_contDiff`, `abs_deriv_Hr_le`);
* proves the `TestFn` property of `g_t` with explicit constants (`gfun_testFn`), so that Lemma 9
  applies to it;
* evaluates `∫ g_t` by the substitution `y = x³/N` (`integral_gfun`).
-/

open scoped ContDiff FourierTransform SchwartzMap
open Finset MeasureTheory

namespace CubeMurmurations

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! ## Smoothness of `Ĥ₀` -/

section HrSmooth

variable {H0 : ℝ → ℝ} (hG : IsBump H0) (heven : ∀ v, H0 (-v) = H0 v)
include hG heven

lemma Hr_eq_re : Hr H0 = fun η => (𝓕 (GS hG) (-η / (2 * Real.pi))).re := by
  funext η
  rw [← Gh_eq_fourier hG, Gh_eq_Hr hG heven, Complex.ofReal_re]

lemma Hr_contDiff : ContDiff ℝ 1 (Hr H0) := by
  rw [Hr_eq_re hG heven]
  exact Complex.reCLM.contDiff.comp (((𝓕 (GS hG)).smooth 1).comp (contDiff_id.neg.div_const _))

lemma Hr_differentiable : Differentiable ℝ (Hr H0) :=
  (Hr_contDiff hG heven).differentiable one_ne_zero

lemma abs_deriv_Hr_le (η : ℝ) : |deriv (Hr H0) η| ≤ ∫ v, |H0 v| := by
  have hI : 0 ≤ ∫ v, |H0 v| := integral_nonneg (fun _ => abs_nonneg _)
  have hlip : LipschitzWith (Real.toNNReal (∫ v, |H0 v|)) (Hr H0) := by
    refine LipschitzWith.of_dist_le_mul (fun a b => ?_)
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hI, mul_comm]
    exact Hr_lip hG a b
  have := norm_deriv_le_of_lipschitz (x₀ := η) hlip
  rwa [Real.norm_eq_abs, Real.coe_toNNReal _ hI] at this

end HrSmooth

/-! ## A criterion for test functions -/

/-- A `C¹` function supported in `[Y₁, Y₂]` with `|g| ≤ M` and `|g′| ≤ D` on `[Y₁, Y₂]` is a test
function with constant `max M (D(Y₂ − Y₁))`. -/
lemma testFn_of_bounds (g : ℝ → ℝ) (Y₁ Y₂ : ℝ) (h12 : Y₁ ≤ Y₂) (hc : ContDiff ℝ 1 g)
    (hs : ∀ x, g x ≠ 0 → Y₁ ≤ x ∧ x ≤ Y₂) (M D : ℝ) (hM : ∀ x, |g x| ≤ M)
    (hD : ∀ x ∈ Set.Icc Y₁ Y₂, |deriv g x| ≤ D) :
    TestFn g Y₁ Y₂ (max M (D * (Y₂ - Y₁))) := by
  refine ⟨hc, hs, fun x => (hM x).trans (le_max_left _ _), ?_⟩
  have hcont : Continuous (fun x => |deriv g x|) := (hc.continuous_deriv le_rfl).abs
  have h := intervalIntegral.integral_mono_on h12 (hcont.intervalIntegrable _ _)
    (intervalIntegrable_const (μ := volume) (c := D)) hD
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  exact h.trans (by rw [mul_comm]; exact le_max_right _ _)

/-- The product-rule bound used for `g_t′`. -/
lemma prod3_deriv_bound (d1 c f1 d2 h d3 B1 Bf B2 Bh B3 : ℝ) (hB1 : 0 ≤ B1) (hBf : 0 ≤ Bf)
    (h1 : |d1| ≤ B1) (hc : |c| ≤ 1) (hf : |f1| ≤ Bf) (h2 : |d2| ≤ B2) (hh : |h| ≤ Bh)
    (h3 : |d3| ≤ B3) :
    |(d1 * c + f1 * d2) * h + f1 * c * d3| ≤ B1 * Bh + Bf * B2 * Bh + Bf * B3 := by
  have hBh : 0 ≤ Bh := le_trans (abs_nonneg _) hh
  have hB2 : 0 ≤ B2 := le_trans (abs_nonneg _) h2
  have e1 : |d1 * c + f1 * d2| ≤ B1 + Bf * B2 := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; nlinarith [abs_nonneg d1, abs_nonneg c]
    · rw [abs_mul]; exact mul_le_mul hf h2 (abs_nonneg _) hBf
  have e2 : |f1 * c * d3| ≤ Bf * B3 := by
    rw [abs_mul, abs_mul]
    have : |f1| * |c| ≤ Bf := by nlinarith [abs_nonneg f1, abs_nonneg c]
    exact mul_le_mul this h3 (abs_nonneg _) hBf
  calc _ ≤ |(d1 * c + f1 * d2) * h| + |f1 * c * d3| := abs_add_le _ _
    _ ≤ (B1 + Bf * B2) * Bh + Bf * B3 := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul e1 hh (abs_nonneg _) (by positivity)) e2
    _ = _ := by ring

/-! ## The test functions `g_t` -/

/-- `g(x) = Φ(x³/N) cos(α x^{−3/2}) Ĥ₀(β x^{−3/2})`. -/
noncomputable def gfun (Φ H0 : ℝ → ℝ) (N α β : ℝ) (x : ℝ) : ℝ :=
  Φ (x ^ 3 / N) * Real.cos (α * x ^ (-(3 / 2 : ℝ))) * Hr H0 (β * x ^ (-(3 / 2 : ℝ)))

section Gfun

variable {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ) {a b : ℝ} (ha : 0 < a)
  (hΦs : ∀ y, Φ y ≠ 0 → a ≤ y ∧ y ≤ b)
  {H0 : ℝ → ℝ} (hG : IsBump H0) (heven : ∀ v, H0 (-v) = H0 v) {N : ℝ} (hN : 0 < N) (α β : ℝ)

include ha hΦs hN in
lemma gfun_eq_zero_of_lt (y : ℝ) (hy : y < min 1 (a * N)) : gfun Φ H0 N α β y = 0 := by
  have hy3 : y ^ 3 < a * N := by
    rcases le_or_gt y 0 with h | h
    · have : y ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) h
      have : 0 < a * N := by positivity
      linarith
    · have h1 : y < 1 := lt_of_lt_of_le hy (min_le_left _ _)
      have h2 : y < a * N := lt_of_lt_of_le hy (min_le_right _ _)
      nlinarith [mul_pos h h]
  have : Φ (y ^ 3 / N) = 0 := by
    by_contra h
    have := (hΦs _ h).1
    rw [le_div_iff₀ hN] at this; linarith
  simp [gfun, this]

include hΦ ha hΦs hG heven hN in
lemma gfun_contDiff : ContDiff ℝ 1 (gfun Φ H0 N α β) := by
  refine contDiff_iff_contDiffAt.mpr (fun x => ?_)
  rcases lt_or_ge 0 x with hx | hx
  · have hr : ContDiffAt ℝ 1 (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) x :=
      Real.contDiffAt_rpow_const_of_ne hx.ne'
    have h1 : ContDiffAt ℝ 1 (fun x : ℝ => Φ (x ^ 3 / N)) x :=
      hΦ.contDiffAt.comp x ((contDiffAt_id.pow 3).div_const N)
    have h2 : ContDiffAt ℝ 1 (fun x : ℝ => Real.cos (α * x ^ (-(3 / 2 : ℝ)))) x :=
      Real.contDiff_cos.contDiffAt.comp x (contDiffAt_const.mul hr)
    have h3 : ContDiffAt ℝ 1 (fun x : ℝ => Hr H0 (β * x ^ (-(3 / 2 : ℝ)))) x :=
      (Hr_contDiff hG heven).contDiffAt.comp x (contDiffAt_const.mul hr)
    exact (h1.mul h2).mul h3
  · have hδ : 0 < min 1 (a * N) := lt_min one_pos (by positivity)
    have hev : gfun Φ H0 N α β =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds (lt_of_le_of_lt hx hδ)] with y hy
      exact gfun_eq_zero_of_lt ha hΦs hN α β y hy
    exact contDiffAt_const.congr_of_eventuallyEq hev

variable {Y₁ Y₂ : ℝ} (hY₁ : 0 < Y₁) (hY₁3 : Y₁ ^ 3 = a * N) (hY₂3 : Y₂ ^ 3 = b * N)

include hΦs hN hY₁ hY₁3 hY₂3 in
lemma gfun_support (x : ℝ) (hx : gfun Φ H0 N α β x ≠ 0) : Y₁ ≤ x ∧ x ≤ Y₂ := by
  have hΦx : Φ (x ^ 3 / N) ≠ 0 := by
    intro h; apply hx; simp [gfun, h]
  obtain ⟨h1, h2⟩ := hΦs _ hΦx
  rw [le_div_iff₀ hN] at h1; rw [div_le_iff₀ hN] at h2
  have hm := (Odd.strictMono_pow (R := ℝ) (n := 3) (by decide))
  exact ⟨hm.le_iff_le.mp (by rw [hY₁3]; linarith), hm.le_iff_le.mp (by rw [hY₂3]; linarith)⟩

variable (MΦ DΦ : ℝ) (hMΦ : ∀ y, |Φ y| ≤ MΦ) (hDΦ : ∀ y, |deriv Φ y| ≤ DΦ)

include hG heven hMΦ in
lemma abs_gfun_le (x : ℝ) : |gfun Φ H0 N α β x| ≤ MΦ * ∫ v, |H0 v| := by
  rw [gfun, abs_mul, abs_mul]
  have hM0 : 0 ≤ MΦ := le_trans (abs_nonneg _) (hMΦ 0)
  calc |Φ (x ^ 3 / N)| * |Real.cos (α * x ^ (-(3 / 2 : ℝ)))| * |Hr H0 (β * x ^ (-(3 / 2 : ℝ)))|
      ≤ MΦ * 1 * ∫ v, |H0 v| :=
        mul_le_mul (mul_le_mul (hMΦ _) (Real.abs_cos_le_one _) (abs_nonneg _) hM0)
          (abs_Hr_le hG heven _) (abs_nonneg _) (by positivity)
    _ = _ := by ring

include hΦ hG heven hN hY₁ hMΦ hDΦ in
lemma abs_deriv_gfun_le (x : ℝ) (hx : x ∈ Set.Icc Y₁ Y₂) :
    |deriv (gfun Φ H0 N α β) x| ≤
      DΦ * (3 * Y₂ ^ 2 / N) * (∫ v, |H0 v|) +
        MΦ * (|α| * ((3 / 2) * Y₁ ^ (-(3 / 2 : ℝ) - 1))) * (∫ v, |H0 v|) +
        MΦ * ((∫ v, |H0 v|) * (|β| * ((3 / 2) * Y₁ ^ (-(3 / 2 : ℝ) - 1)))) := by
  obtain ⟨hx1, hx2⟩ := hx
  have hx0 : 0 < x := lt_of_lt_of_le hY₁ hx1
  have hI : 0 ≤ ∫ v, |H0 v| := integral_nonneg (fun _ => abs_nonneg _)
  have hM0 : 0 ≤ MΦ := le_trans (abs_nonneg _) (hMΦ 0)
  have hD0 : 0 ≤ DΦ := le_trans (abs_nonneg _) (hDΦ 0)
  set s' : ℝ := (-(3 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ) - 1)
  have hs : HasDerivAt (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) s' x :=
    Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
  have hu : HasDerivAt (fun x : ℝ => x ^ 3 / N) ((↑3 * x ^ (3 - 1)) / N) x :=
    (hasDerivAt_pow 3 x).div_const N
  have h1 : HasDerivAt (fun x : ℝ => Φ (x ^ 3 / N))
      (deriv Φ (x ^ 3 / N) * ((↑3 * x ^ (3 - 1)) / N)) x :=
    ((hΦ.differentiable one_ne_zero) (x ^ 3 / N)).hasDerivAt.comp x hu
  have h2 : HasDerivAt (fun x : ℝ => Real.cos (α * x ^ (-(3 / 2 : ℝ))))
      (-Real.sin (α * x ^ (-(3 / 2 : ℝ))) * (α * s')) x :=
    (Real.hasDerivAt_cos _).comp x (hs.const_mul α)
  have h3 : HasDerivAt (fun x : ℝ => Hr H0 (β * x ^ (-(3 / 2 : ℝ))))
      (deriv (Hr H0) (β * x ^ (-(3 / 2 : ℝ))) * (β * s')) x :=
    ((Hr_differentiable hG heven) _).hasDerivAt.comp x (hs.const_mul β)
  have hg : HasDerivAt (gfun Φ H0 N α β) _ x := (h1.mul h2).mul h3
  rw [hg.deriv]
  -- bounds on the pieces
  have hs'b : |s'| ≤ (3 / 2) * Y₁ ^ (-(3 / 2 : ℝ) - 1) := by
    simp only [s']
    rw [abs_mul, abs_of_neg (by norm_num : (-(3 / 2 : ℝ)) < 0),
      abs_of_pos (Real.rpow_pos_of_pos hx0 _), neg_neg]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hY₁ hx1 (by norm_num)) (by norm_num)
  have hS0 : 0 ≤ (3 / 2) * Y₁ ^ (-(3 / 2 : ℝ) - 1) := by positivity
  have b1 : |deriv Φ (x ^ 3 / N) * ((↑3 * x ^ (3 - 1)) / N)| ≤ DΦ * (3 * Y₂ ^ 2 / N) := by
    rw [abs_mul]
    refine mul_le_mul (hDΦ _) ?_ (abs_nonneg _) hD0
    rw [abs_div, abs_of_pos hN]
    apply div_le_div_of_nonneg_right _ hN.le
    have : x ^ 2 ≤ Y₂ ^ 2 := pow_le_pow_left₀ hx0.le hx2 2
    push_cast; rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3), abs_of_nonneg (by positivity)]
    norm_num; linarith
  have b2 : |-Real.sin (α * x ^ (-(3 / 2 : ℝ))) * (α * s')| ≤
      |α| * ((3 / 2) * Y₁ ^ (-(3 / 2 : ℝ) - 1)) := by
    rw [abs_mul, abs_neg, abs_mul]
    have := Real.abs_sin_le_one (α * x ^ (-(3 / 2 : ℝ)))
    calc _ ≤ 1 * (|α| * ((3 / 2) * Y₁ ^ (-(3 / 2 : ℝ) - 1))) :=
          mul_le_mul this (mul_le_mul_of_nonneg_left hs'b (abs_nonneg _)) (by positivity) zero_le_one
      _ = _ := one_mul _
  have b3 : |deriv (Hr H0) (β * x ^ (-(3 / 2 : ℝ))) * (β * s')| ≤
      (∫ v, |H0 v|) * (|β| * ((3 / 2) * Y₁ ^ (-(3 / 2 : ℝ) - 1))) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (abs_deriv_Hr_le hG heven _) (mul_le_mul_of_nonneg_left hs'b (abs_nonneg _))
      (by positivity) hI
  have := prod3_deriv_bound _ _ _ _ _ _ _ _ _ _ _ (by positivity) hM0 b1
    (Real.abs_cos_le_one (α * x ^ (-(3 / 2 : ℝ)))) (hMΦ (x ^ 3 / N)) b2
    (abs_Hr_le hG heven (β * x ^ (-(3 / 2 : ℝ)))) b3
  refine this.trans (le_of_eq ?_)
  ring

include hΦ ha hΦs hG heven hN hY₁ hY₁3 hY₂3 hMΦ hDΦ in
/-- **`g_t` is a test function**, with an explicit constant. -/
theorem gfun_testFn (h12 : Y₁ ≤ Y₂) :
    TestFn (gfun Φ H0 N α β) Y₁ Y₂
      (max (MΦ * ∫ v, |H0 v|)
        ((DΦ * (3 * Y₂ ^ 2 / N) * (∫ v, |H0 v|) +
          MΦ * (|α| * ((3 / 2) * Y₁ ^ (-(3 / 2 : ℝ) - 1))) * (∫ v, |H0 v|) +
          MΦ * ((∫ v, |H0 v|) * (|β| * ((3 / 2) * Y₁ ^ (-(3 / 2 : ℝ) - 1))))) * (Y₂ - Y₁))) :=
  testFn_of_bounds _ Y₁ Y₂ h12 (gfun_contDiff hΦ ha hΦs hG heven hN α β)
    (gfun_support hΦs hN α β hY₁ hY₁3 hY₂3) _ _ (abs_gfun_le hG heven α β MΦ hMΦ)
    (abs_deriv_gfun_le hΦ hG heven hN α β hY₁ MΦ DΦ hMΦ hDΦ)

end Gfun

/-! ## The substitution `y = x³/N` -/

/-- The integrand after the substitution `y = x³/N`:
`Φ(y) cos(α (yN)^{−1/2}) Ĥ₀(β (yN)^{−1/2}) · N / (3 (yN)^{2/3})`. -/
noncomputable def gsub (Φ H0 : ℝ → ℝ) (N α β : ℝ) (y : ℝ) : ℝ :=
  Φ y * Real.cos (α * (y * N) ^ (-(1 / 2 : ℝ))) * Hr H0 (β * (y * N) ^ (-(1 / 2 : ℝ))) *
    (N / (3 * (y * N) ^ (2 / 3 : ℝ)))

section Subst

variable {Φ : ℝ → ℝ} (hΦ : Continuous Φ) {a b : ℝ} (ha : 0 < a)
  {H0 : ℝ → ℝ} (hG : IsBump H0) (heven : ∀ v, H0 (-v) = H0 v) {N : ℝ} (hN : 0 < N) (α β : ℝ)
  {Y₁ Y₂ : ℝ} (hY₁ : 0 < Y₁) (h12 : Y₁ ≤ Y₂) (hY₁3 : Y₁ ^ 3 = a * N) (hY₂3 : Y₂ ^ 3 = b * N)

include hΦ hG heven hN in
lemma gsub_continuousOn : ContinuousOn (gsub Φ H0 N α β) (Set.Ioi 0) := by
  intro y hy
  have hy0 : 0 < y := hy
  have hyN : y * N ≠ 0 := (mul_pos hy0 hN).ne'
  have hc1 : ContinuousAt (fun y : ℝ => (y * N) ^ (-(1 / 2 : ℝ))) y :=
    ContinuousAt.comp (g := fun z : ℝ => z ^ (-(1 / 2 : ℝ))) (Real.continuousAt_rpow_const _ _ (Or.inl hyN))
      (continuousAt_id.mul continuousAt_const)
  have hc2 : ContinuousAt (fun y : ℝ => (y * N) ^ (2 / 3 : ℝ)) y :=
    ContinuousAt.comp (g := fun z : ℝ => z ^ (2 / 3 : ℝ)) (Real.continuousAt_rpow_const _ _ (Or.inl hyN))
      (continuousAt_id.mul continuousAt_const)
  have hden : 3 * (y * N) ^ (2 / 3 : ℝ) ≠ 0 := by
    have := Real.rpow_pos_of_pos (mul_pos hy0 hN) (2 / 3); positivity
  have hHr := (Hr_contDiff hG heven).continuous
  refine ContinuousAt.continuousWithinAt ?_
  exact (((hΦ.continuousAt.mul (Real.continuous_cos.continuousAt.comp
    (continuousAt_const.mul hc1))).mul (hHr.continuousAt.comp (continuousAt_const.mul hc1))).mul
    (continuousAt_const.div (continuousAt_const.mul hc2) hden))

include hN in
lemma gsub_comp (x : ℝ) (hx : 0 < x) :
    gsub Φ H0 N α β (x ^ 3 / N) * (3 * x ^ 2 / N) = gfun Φ H0 N α β x := by
  have e1 : x ^ 3 / N * N = x ^ 3 := by field_simp
  have e2 : (x ^ 3) ^ (-(1 / 2 : ℝ)) = x ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  have e3 : (x ^ 3) ^ (2 / 3 : ℝ) = x ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  simp only [gsub, gfun, e1, e2, e3]
  have : x ^ 2 ≠ 0 := by positivity
  field_simp

include hΦ ha hG heven hN hY₁ h12 hY₁3 hY₂3 in
/-- **The main term of the prime average**: `∫_{Y₁}^{Y₂} g = ∫_a^b gsub` (substitution `y = x³/N`). -/
theorem integral_gfun :
    ∫ x in Y₁..Y₂, gfun Φ H0 N α β x = ∫ y in a..b, gsub Φ H0 N α β y := by
  have hf : ∀ x ∈ Set.uIcc Y₁ Y₂, HasDerivAt (fun x : ℝ => x ^ 3 / N) (3 * x ^ 2 / N) x := by
    intro x _
    exact ((hasDerivAt_pow 3 x).div_const N).congr_deriv (by push_cast; ring)
  have hf' : ContinuousOn (fun x : ℝ => 3 * x ^ 2 / N) (Set.uIcc Y₁ Y₂) :=
    (by fun_prop : Continuous (fun x : ℝ => 3 * x ^ 2 / N)).continuousOn
  have himg : (fun x : ℝ => x ^ 3 / N) '' Set.uIcc Y₁ Y₂ ⊆ Set.Ioi 0 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Set.uIcc_of_le h12] at hx
    have : 0 < x := lt_of_lt_of_le hY₁ hx.1
    show 0 < x ^ 3 / N; positivity
  have hsub := intervalIntegral.integral_comp_mul_deriv' hf hf'
    ((gsub_continuousOn hΦ hG heven hN α β).mono himg)
  have ha' : Y₁ ^ 3 / N = a := by rw [hY₁3]; field_simp
  have hb' : Y₂ ^ 3 / N = b := by rw [hY₂3]; field_simp
  simp only [ha', hb'] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr (fun x hx => ?_)
  rw [Set.uIcc_of_le h12] at hx
  exact (gsub_comp hN α β x (lt_of_lt_of_le hY₁ hx.1)).symm

end Subst

/-! ## The prime average of the reduced per-prime sum -/

/-- `N = ((K − 1)/4π)²`. -/
noncomputable def NK (K : ℕ) : ℝ := (((K : ℝ) - 1) / (4 * Real.pi)) ^ 2

/-- `Y = (aN)^{1/3}`. -/
noncomputable def YK (a : ℝ) (K : ℕ) : ℝ := (a * NK K) ^ (1 / 3 : ℝ)

/-- The test function attached to `t`: `α = (K−1)t/2`, `β = σt/2`. -/
noncomputable def gK (Φ H0 : ℝ → ℝ) (θ : ℝ) (K : ℕ) (t : ℤ) : ℝ → ℝ :=
  gfun Φ H0 (NK K) (((K : ℝ) - 1) * t / 2) ((K : ℝ) ^ θ * t / 2)

/-- The test-function constant of `gfun_testFn`, with `|α| ≤ α₀` and `|β| ≤ β₀`. -/
noncomputable def Bg (MΦ DΦ IH N Y₁ Y₂ α₀ β₀ : ℝ) : ℝ :=
  max (MΦ * IH) ((DΦ * (3 * Y₂ ^ 2 / N) * IH + MΦ * (α₀ * ((3 / 2) * Y₁ ^ (-(3 / 2 : ℝ) - 1))) * IH +
    MΦ * (IH * (β₀ * ((3 / 2) * Y₁ ^ (-(3 / 2 : ℝ) - 1))))) * (Y₂ - Y₁))

lemma testFn_mono {g : ℝ → ℝ} {Y₁ Y₂ B B' : ℝ} (h : TestFn g Y₁ Y₂ B) (hB : B ≤ B') :
    TestFn g Y₁ Y₂ B' :=
  ⟨h.1, h.2.1, fun x => (h.2.2.1 x).trans hB, h.2.2.2.trans hB⟩

lemma NK_pos {K : ℕ} (hK : 2 ≤ K) : 0 < NK K := by
  have : (1 : ℝ) < K := by exact_mod_cast hK
  unfold NK; have := Real.pi_pos; positivity

lemma sqrt_NK {K : ℕ} (hK : 1 ≤ K) : Real.sqrt (NK K) = ((K : ℝ) - 1) / (4 * Real.pi) := by
  have : (1 : ℝ) ≤ K := by exact_mod_cast hK
  unfold NK; rw [Real.sqrt_sq]; have := Real.pi_pos; apply div_nonneg <;> linarith

lemma YK_cube (a : ℝ) (ha : 0 ≤ a) {K : ℕ} (hK : 2 ≤ K) : YK a K ^ 3 = a * NK K := by
  have h0 : 0 ≤ a * NK K := mul_nonneg ha (NK_pos hK).le
  unfold YK
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0]; norm_num

lemma YK_pos (a : ℝ) (ha : 0 < a) {K : ℕ} (hK : 2 ≤ K) : 0 < YK a K :=
  Real.rpow_pos_of_pos (mul_pos ha (NK_pos hK)) _

lemma P32_eq_rpow (p : ℕ) : P32 p = (p : ℝ) ^ (3 / 2 : ℝ) := by
  rw [P32, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num

/-- At a prime, the test function is the per-prime factor of `prop7_reduced`. -/
lemma gK_prime (Φ H0 : ℝ → ℝ) (θ : ℝ) (K : ℕ) (t : ℤ) {p : ℕ} (hp : p.Prime) :
    gK Φ H0 θ K t p = Φ ((p : ℝ) ^ 3 / NK K) *
      (Real.cos (((K : ℝ) - 1) * yt p t) * Hr H0 ((K : ℝ) ^ θ * yt p t)) := by
  have hP := P32_pos hp
  have e : (p : ℝ) ^ (-(3 / 2 : ℝ)) = (P32 p)⁻¹ := by
    rw [P32_eq_rpow, Real.rpow_neg (Nat.cast_nonneg _)]
  simp only [gK, gfun, e, yt]
  rw [mul_assoc]; congr 3 <;> field_simp

lemma sum_log_primes_le (Y : ℝ) (hY : 1 ≤ Y) :
    ∑ p ∈ primesUpTo Y, Real.log p ≤ (Y + 1) * Real.log Y := by
  have hcard : ((primesUpTo Y).card : ℝ) ≤ Y + 1 := by
    have : (primesUpTo Y).card ≤ ⌊Y⌋₊ + 1 :=
      (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
    have h2 : ((⌊Y⌋₊ : ℕ) : ℝ) ≤ Y := Nat.floor_le (by linarith)
    calc ((primesUpTo Y).card : ℝ) ≤ ((⌊Y⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast this
      _ ≤ Y + 1 := by push_cast; linarith
  have hlog : ∀ p ∈ primesUpTo Y, Real.log p ≤ Real.log Y := by
    intro p hp
    simp only [primesUpTo, Finset.mem_filter, Finset.mem_range] at hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
    have : (p : ℝ) ≤ Y := by
      have h1 : p ≤ ⌊Y⌋₊ := by omega
      exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by linarith))
    exact Real.log_le_log hp0 this
  calc ∑ p ∈ primesUpTo Y, Real.log p ≤ ∑ _p ∈ primesUpTo Y, Real.log Y := Finset.sum_le_sum hlog
    _ = (primesUpTo Y).card * Real.log Y := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Y + 1) * Real.log Y :=
        mul_le_mul_of_nonneg_right hcard (Real.log_nonneg hY)

set_option maxHeartbeats 4000000 in
/-- **The prime average** (items 4–6 of Section 6, before the asymptotic bookkeeping): with
`w(p) = log p · Φ(p³/N)`, `c₁ = √a/8π`, uniformly in `K ≥ K₀` with `Y₁ ≥ 2`, in
`K^{1−θ+ε} ≤ T ≤ c₁K` and in `M ≥ 1`,
`‖Σ_p w(p) V₃(p) − (2ζ(2)Ĥ₀(0))⁻¹ Σ_{|t|≤T} F_M(t) ∫ g_t‖ ≤ M_Φ (Y₂+1) log Y₂ · E₇ + |c|(2T+1) E₉`,
where `E₇` is the error of `prop7_reduced` and `E₉` that of Lemma 9 for the test-function constant
`B_T` (uniform in `|t| ≤ T`). -/
theorem prime_average {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hΦs : ∀ y, Φ y ≠ 0 → a ≤ y ∧ y ≤ b) (MΦ DΦ : ℝ) (hMΦ : ∀ y, |Φ y| ≤ MΦ)
    (hDΦ : ∀ y, |deriv Φ y| ≤ DΦ)
    {H0 : ℝ → ℝ} (hG : IsBump H0) (heven : ∀ v, H0 (-v) = H0 v) (hI0 : ∫ v, H0 v ≠ 0)
    (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (dimS : ℕ → ℝ) (hdim : DimFormula dimS)
    (Tr : ℕ → ℕ → ℝ) (Hc : ℕ → ℝ) (Lv : ℤ → ℝ) (hTF : TraceFormulaP3 Tr Hc)
    (hCN : ClassNumberFormula Hc Lv) (hTG : TruncationGRH Lv) (hyp : PrimeSumsGRH)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) (A k : ℕ) (hk : 3 ≤ k) :
    ∃ C₇ C₉ K₀ : ℝ, ∀ K : ℕ, K₀ ≤ K → 2 ≤ YK a K →
      ∀ T : ℕ, (K : ℝ) ^ (1 - θ + ε) ≤ T → (T : ℝ) ≤ Real.sqrt a / (8 * Real.pi) * K →
      ∀ M : ℝ, 1 ≤ M →
        ‖(∑ p ∈ primesUpTo (YK b K),
            ((Real.log p * Φ ((p : ℝ) ^ 3 / NK K) * V3 H0 K ((K : ℝ) ^ θ) dimS Tr p : ℝ) : ℂ)) -
          ((3 / (Real.pi ^ 2 * ∫ v, H0 v) : ℝ) : ℂ) * ∑ t ∈ Icc (-(T : ℤ)) T,
            FM t M * ((∫ x in YK a K..YK b K, gK Φ H0 θ K t x : ℝ) : ℂ)‖ ≤
        MΦ * ((YK b K + 1) * Real.log (YK b K)) *
            (|C₇| * (((T : ℝ) + 1) * (K : ℝ) ^ (2 * ε) *
              ((T : ℝ) ^ 3 / (K : ℝ) ^ 2 + 1 / K + M ^ (-(1 / 2 : ℝ) + ε)) + 1 / (K : ℝ) ^ A)) +
          |3 / (Real.pi ^ 2 * ∫ v, H0 v)| * ((2 * T + 1) *
            (C₉ * Bg MΦ DΦ (∫ v, |H0 v|) (NK K) (YK a K) (YK b K) (((K : ℝ) - 1) * T / 2)
                ((K : ℝ) ^ θ * T / 2) * Real.sqrt (YK b K) * Real.log (YK b K) ^ 2 *
                M ^ (1 / 2 + ε) +
              12 * k.factorial * Bg MΦ DΦ (∫ v, |H0 v|) (NK K) (YK a K) (YK b K)
                (((K : ℝ) - 1) * T / 2) ((K : ℝ) ^ θ * T / 2) * M ^ k * YK b K *
                (Real.log (YK b K) + 1) / YK a K ^ (k - 3))) := by
  set c₁ : ℝ := Real.sqrt a / (8 * Real.pi)
  set c₂ : ℝ := Real.sqrt b / (4 * Real.pi)
  have hpi := Real.pi_pos
  have hc₁ : 0 < c₁ := by have := Real.sqrt_pos.mpr ha; positivity
  have hc₁₂ : c₁ ≤ c₂ := by
    simp only [c₁, c₂]
    have h1 : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.sqrt_nonneg a]
  obtain ⟨C₇, K₇, h7⟩ := prop7_reduced hG heven hI0 θ hθ0 hθ1 c₁ c₂ hc₁ hc₁₂ dimS hdim Tr Hc Lv
    hTF hCN hTG ε hε A
  have hba : 1 ≤ b / a := by rw [le_div_iff₀ ha]; linarith
  obtain ⟨C₉, hC₉, h9⟩ := lemma9 hyp ε hε hε1 (b / a) hba k hk
  refine ⟨C₇, C₉, max K₇ 2, ?_⟩
  intro K hK hY1 T hT1 hT2 M hM
  have hK2 : (2 : ℝ) ≤ K := le_trans (le_max_right _ _) hK
  have hK2n : 2 ≤ K := by exact_mod_cast hK2
  have hN := NK_pos hK2n
  set N := NK K
  set σ : ℝ := (K : ℝ) ^ θ
  set Y₁ := YK a K
  set Y₂ := YK b K
  set IH : ℝ := ∫ v, |H0 v|
  have hIH : 0 ≤ IH := integral_nonneg (fun _ => abs_nonneg _)
  have hM0 : 0 ≤ MΦ := le_trans (abs_nonneg _) (hMΦ 0)
  have hD0 : 0 ≤ DΦ := le_trans (abs_nonneg _) (hDΦ 0)
  have hY₁3 : Y₁ ^ 3 = a * N := YK_cube a ha.le hK2n
  have hY₂3 : Y₂ ^ 3 = b * N := YK_cube b (by linarith) hK2n
  have hY₁0 : 0 < Y₁ := YK_pos a ha hK2n
  have hm3 := (Odd.strictMono_pow (R := ℝ) (n := 3) (by decide))
  have h12 : Y₁ ≤ Y₂ := hm3.le_iff_le.mp (by rw [hY₁3, hY₂3]; nlinarith)
  have hY₂A : Y₂ ≤ b / a * Y₁ := by
    apply hm3.le_iff_le.mp
    rw [mul_pow, hY₂3, hY₁3]
    have hq : b / a ≤ (b / a) ^ 3 := by nlinarith [mul_le_mul hba hba zero_le_one (by linarith)]
    have : b * N = b / a * (a * N) := by field_simp
    rw [this]; exact mul_le_mul_of_nonneg_right hq (by positivity)
  have hY₂1 : 1 ≤ Y₂ := by linarith
  set c : ℝ := 3 / (Real.pi ^ 2 * ∫ v, H0 v)
  set E7 : ℝ := |C₇| * (((T : ℝ) + 1) * (K : ℝ) ^ (2 * ε) *
      ((T : ℝ) ^ 3 / (K : ℝ) ^ 2 + 1 / K + M ^ (-(1 / 2 : ℝ) + ε)) + 1 / (K : ℝ) ^ A)
  set BT := Bg MΦ DΦ IH N Y₁ Y₂ (((K : ℝ) - 1) * T / 2) (σ * T / 2)
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hK0 : (0 : ℝ) < K := by linarith
  have hX0 : 0 ≤ ((T : ℝ) + 1) * (K : ℝ) ^ (2 * ε) *
      ((T : ℝ) ^ 3 / (K : ℝ) ^ 2 + 1 / K + M ^ (-(1 / 2 : ℝ) + ε)) + 1 / (K : ℝ) ^ A := by
    have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ M) (-(1 / 2 : ℝ) + ε)
    have := Real.rpow_nonneg hK0.le (2 * ε)
    positivity
  have hE7 : 0 ≤ E7 := mul_nonneg (abs_nonneg _) hX0
  -- (1) the per-prime reduction, prime by prime
  have hprime : ∀ p ∈ primesUpTo Y₂, ‖((Real.log p * Φ ((p : ℝ) ^ 3 / N) *
      V3 H0 K σ dimS Tr p : ℝ) : ℂ) - (c : ℂ) * (((Real.log p * Φ ((p : ℝ) ^ 3 / N) : ℝ) : ℂ) *
        mainP H0 K σ p T M)‖ ≤ Real.log p * (MΦ * E7) := by
    intro p hp
    simp only [primesUpTo, Finset.mem_filter] at hp
    have hpp := hp.2
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [show ((Real.log p * Φ ((p : ℝ) ^ 3 / N) * V3 H0 K σ dimS Tr p : ℝ) : ℂ) -
        (c : ℂ) * (((Real.log p * Φ ((p : ℝ) ^ 3 / N) : ℝ) : ℂ) * mainP H0 K σ p T M) =
        ((Real.log p * Φ ((p : ℝ) ^ 3 / N) : ℝ) : ℂ) *
          ((V3 H0 K σ dimS Tr p : ℂ) - (c : ℂ) * mainP H0 K σ p T M) by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hlog, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hlog
    by_cases hΦp : Φ ((p : ℝ) ^ 3 / N) = 0
    · rw [hΦp, abs_zero, zero_mul]; exact mul_nonneg hM0 hE7
    obtain ⟨hlo, hhi⟩ := hΦs _ hΦp
    rw [le_div_iff₀ hN] at hlo; rw [div_le_iff₀ hN] at hhi
    have hsN := sqrt_NK (K := K) (by omega)
    have hP1 : c₁ * K ≤ P32 p := by
      have h1 : Real.sqrt (a * N) ≤ P32 p := Real.sqrt_le_sqrt hlo
      rw [Real.sqrt_mul ha.le, hsN] at h1
      refine le_trans ?_ h1
      simp only [c₁]
      rw [div_mul_eq_mul_div, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hP2 : P32 p ≤ c₂ * K := by
      have h1 : P32 p ≤ Real.sqrt (b * N) := Real.sqrt_le_sqrt hhi
      rw [Real.sqrt_mul (by linarith), hsN] at h1
      refine h1.trans ?_
      simp only [c₂]
      rw [div_mul_eq_mul_div, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      apply div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hb7 := h7 K (le_trans (le_max_left _ _) hK) p hpp hP1 hP2 T hT1 hT2 M hM
    exact mul_le_mul (hMΦ _) (hb7.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hX0))
      (norm_nonneg _) hM0
  -- (2) swap the sums over `p` and `t`
  have hswap : ∑ p ∈ primesUpTo Y₂, ((Real.log p * Φ ((p : ℝ) ^ 3 / N) : ℝ) : ℂ) *
        mainP H0 K σ p T M =
      ∑ t ∈ Icc (-(T : ℤ)) T, ∑ p ∈ primesUpTo Y₂,
        (Real.log p : ℂ) * (gK Φ H0 θ K t p : ℂ) * SM t p M := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    simp only [primesUpTo, Finset.mem_filter] at hp
    rw [mainP, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [gK_prime Φ H0 θ K t hp.2]
    push_cast; ring
  -- (3) Lemma 9 for each `t`
  set E9 : ℝ := C₉ * BT * Real.sqrt Y₂ * Real.log Y₂ ^ 2 * M ^ (1 / 2 + ε) +
    12 * k.factorial * BT * M ^ k * Y₂ * (Real.log Y₂ + 1) / Y₁ ^ (k - 3)
  have ht9 : ∀ t ∈ Icc (-(T : ℤ)) T, ‖∑ p ∈ primesUpTo Y₂,
      (Real.log p : ℂ) * (gK Φ H0 θ K t p : ℂ) * SM t p M -
        FM t M * ((∫ x in Y₁..Y₂, gK Φ H0 θ K t x : ℝ) : ℂ)‖ ≤ E9 := by
    intro t ht
    have htT : |(t : ℝ)| ≤ T := by
      rw [← Int.cast_abs]; exact_mod_cast abs_le.mpr (Finset.mem_Icc.mp ht)
    have hK1 : (0 : ℝ) ≤ (K : ℝ) - 1 := by linarith
    have hσ0 : 0 ≤ σ := Real.rpow_nonneg hK0.le θ
    have hα : |((K : ℝ) - 1) * t / 2| ≤ ((K : ℝ) - 1) * T / 2 := by
      rw [abs_div, abs_mul, abs_of_nonneg hK1, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htT hK1) (by norm_num)
    have hβ : |σ * t / 2| ≤ σ * T / 2 := by
      rw [abs_div, abs_mul, abs_of_nonneg hσ0, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htT hσ0) (by norm_num)
    have hTF0 := gfun_testFn hΦ ha hΦs hG heven hN (((K : ℝ) - 1) * t / 2) (σ * t / 2) hY₁0 hY₁3 hY₂3
      MΦ DΦ hMΦ hDΦ h12
    have hS : 0 ≤ (3 / 2) * Y₁ ^ (-(3 / 2 : ℝ) - 1) := by
      have := Real.rpow_pos_of_pos hY₁0 (-(3 / 2 : ℝ) - 1); positivity
    have hTFt : TestFn (gK Φ H0 θ K t) Y₁ Y₂ BT := by
      refine testFn_mono hTF0 ?_
      simp only [BT, Bg]
      apply max_le_max le_rfl
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      gcongr
    exact h9 Y₁ Y₂ hY1 h12 hY₂A _ BT hTFt t M hM
  -- assemble
  have hdec : (∑ p ∈ primesUpTo Y₂,
        ((Real.log p * Φ ((p : ℝ) ^ 3 / N) * V3 H0 K σ dimS Tr p : ℝ) : ℂ)) -
      (c : ℂ) * ∑ t ∈ Icc (-(T : ℤ)) T, FM t M * ((∫ x in Y₁..Y₂, gK Φ H0 θ K t x : ℝ) : ℂ) =
      (∑ p ∈ primesUpTo Y₂, (((Real.log p * Φ ((p : ℝ) ^ 3 / N) * V3 H0 K σ dimS Tr p : ℝ) : ℂ) -
        (c : ℂ) * (((Real.log p * Φ ((p : ℝ) ^ 3 / N) : ℝ) : ℂ) * mainP H0 K σ p T M))) +
      (c : ℂ) * ∑ t ∈ Icc (-(T : ℤ)) T, (∑ p ∈ primesUpTo Y₂,
        (Real.log p : ℂ) * (gK Φ H0 θ K t p : ℂ) * SM t p M -
          FM t M * ((∫ x in Y₁..Y₂, gK Φ H0 θ K t x : ℝ) : ℂ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← hswap, ← Finset.mul_sum]
    ring
  rw [hdec]
  have hcard : ((Icc (-(T : ℤ)) T).card : ℝ) = 2 * T + 1 := by
    rw [Int.card_Icc]
    rw [show ((T : ℤ) + 1 - -(T : ℤ)) = ((2 * T + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
    push_cast; ring
  have hlogY : 0 ≤ Real.log Y₂ := Real.log_nonneg hY₂1
  have n1 : ‖∑ p ∈ primesUpTo Y₂, (((Real.log p * Φ ((p : ℝ) ^ 3 / N) * V3 H0 K σ dimS Tr p : ℝ) : ℂ) -
        (c : ℂ) * (((Real.log p * Φ ((p : ℝ) ^ 3 / N) : ℝ) : ℂ) * mainP H0 K σ p T M))‖ ≤
      MΦ * ((Y₂ + 1) * Real.log Y₂) * E7 := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hprime).trans ?_)
    rw [← Finset.sum_mul]
    calc (∑ p ∈ primesUpTo Y₂, Real.log p) * (MΦ * E7) ≤ ((Y₂ + 1) * Real.log Y₂) * (MΦ * E7) :=
          mul_le_mul_of_nonneg_right (sum_log_primes_le Y₂ hY₂1) (mul_nonneg hM0 hE7)
      _ = _ := by ring
  have n2 : ‖(c : ℂ) * ∑ t ∈ Icc (-(T : ℤ)) T, (∑ p ∈ primesUpTo Y₂,
        (Real.log p : ℂ) * (gK Φ H0 θ K t p : ℂ) * SM t p M -
          FM t M * ((∫ x in Y₁..Y₂, gK Φ H0 θ K t x : ℝ) : ℂ))‖ ≤ |c| * ((2 * T + 1) * E9) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (norm_sum_le _ _).trans ?_
    rw [← hcard, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ ht9
  exact (norm_add_le _ _).trans (add_le_add n1 n2)

/-! ## The denominator (item 6) -/

lemma Hr_zero (H0 : ℝ → ℝ) : Hr H0 0 = ∫ v, H0 v := by simp [Hr]

lemma gfun_zero (Φ H0 : ℝ → ℝ) (N x : ℝ) :
    gfun Φ H0 N 0 0 x = Φ (x ^ 3 / N) * ∫ v, H0 v := by
  simp [gfun, Hr_zero]

lemma trivChar_one_apply (n : ℕ) : (1 : DirichletCharacter ℂ 1) n = 1 :=
  MulChar.one_apply (isUnit_of_subsingleton _)

/-- **The denominator** (`PrimeSumsGRH` with `r = 1`):
`Σ_p log p Φ(p³/N) = ∫_a^b Φ(y) N/(3(yN)^{2/3}) dy + O(B √Y₂ log² Y₂)`, with `B` the
test-function constant of `Φ(x³/N)Ĥ₀(0)` divided by `|Ĥ₀(0)|`. -/
theorem denominator {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hΦs : ∀ y, Φ y ≠ 0 → a ≤ y ∧ y ≤ b) (MΦ DΦ : ℝ) (hMΦ : ∀ y, |Φ y| ≤ MΦ)
    (hDΦ : ∀ y, |deriv Φ y| ≤ DΦ)
    {H0 : ℝ → ℝ} (hG : IsBump H0) (heven : ∀ v, H0 (-v) = H0 v) (hI0 : ∫ v, H0 v ≠ 0)
    (hyp : PrimeSumsGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 2 ≤ K → 2 ≤ YK a K →
      |∑ p ∈ primesUpTo (YK b K), Real.log p * Φ ((p : ℝ) ^ 3 / NK K) -
          ∫ y in a..b, Φ y * (NK K / (3 * (y * NK K) ^ (2 / 3 : ℝ)))| ≤
        C * Bg MΦ DΦ (∫ v, |H0 v|) (NK K) (YK a K) (YK b K) 0 0 *
          Real.sqrt (YK b K) * Real.log (YK b K) ^ 2 / |∫ v, H0 v| := by
  have hba : 1 ≤ b / a := by rw [le_div_iff₀ ha]; linarith
  obtain ⟨C, hC, hP⟩ := hyp (b / a) hba
  refine ⟨C, hC, fun K hK2n hY1 => ?_⟩
  have hN := NK_pos hK2n
  set N := NK K
  set Y₁ := YK a K
  set Y₂ := YK b K
  set I0 : ℝ := ∫ v, H0 v
  have hI0' : 0 < |I0| := abs_pos.mpr hI0
  have hY₁3 : Y₁ ^ 3 = a * N := YK_cube a ha.le hK2n
  have hY₂3 : Y₂ ^ 3 = b * N := YK_cube b (by linarith) hK2n
  have hY₁0 : 0 < Y₁ := YK_pos a ha hK2n
  have hm3 := (Odd.strictMono_pow (R := ℝ) (n := 3) (by decide))
  have h12 : Y₁ ≤ Y₂ := hm3.le_iff_le.mp (by rw [hY₁3, hY₂3]; nlinarith)
  have hY₂A : Y₂ ≤ b / a * Y₁ := by
    apply hm3.le_iff_le.mp
    rw [mul_pow, hY₂3, hY₁3]
    have hq : b / a ≤ (b / a) ^ 3 := by nlinarith [mul_le_mul hba hba zero_le_one (by linarith)]
    have : b * N = b / a * (a * N) := by field_simp
    rw [this]; exact mul_le_mul_of_nonneg_right hq (by positivity)
  have hTF0 := gfun_testFn hΦ ha hΦs hG heven hN 0 0 hY₁0 hY₁3 hY₂3 MΦ DΦ hMΦ hDΦ h12
  simp only [abs_zero] at hTF0
  have hP1 := (hP 1 1 Y₁ Y₂ hY1 h12 hY₂A _ _ hTF0).1 rfl
  simp only [trivChar_one_apply, mul_one, Nat.cast_one, one_mul] at hP1
  -- the integral
  have hint := integral_gfun hΦ.continuous ha hG heven hN 0 0 hY₁0 h12 hY₁3 hY₂3
  have hsub : ∀ y, gsub Φ H0 N 0 0 y = I0 * (Φ y * (N / (3 * (y * N) ^ (2 / 3 : ℝ)))) := by
    intro y; simp [gsub, Hr_zero, I0]; ring
  simp only [hsub, intervalIntegral.integral_const_mul] at hint
  rw [hint] at hP1
  have e : (∑ p ∈ primesUpTo Y₂, (Real.log p : ℂ) * (gfun Φ H0 N 0 0 p : ℂ)) -
      ((I0 * ∫ y in a..b, Φ y * (N / (3 * (y * N) ^ (2 / 3 : ℝ))) : ℝ) : ℂ) =
      ((I0 * (∑ p ∈ primesUpTo Y₂, Real.log p * Φ ((p : ℝ) ^ 3 / N) -
        ∫ y in a..b, Φ y * (N / (3 * (y * N) ^ (2 / 3 : ℝ)))) : ℝ) : ℂ) := by
    rw [show (∑ p ∈ primesUpTo Y₂, (Real.log p : ℂ) * (gfun Φ H0 N 0 0 p : ℂ)) =
        ((∑ p ∈ primesUpTo Y₂, Real.log p * gfun Φ H0 N 0 0 p : ℝ) : ℂ) by
      rw [Complex.ofReal_sum]; simp only [Complex.ofReal_mul], ← Complex.ofReal_sub]
    congr 1
    simp only [gfun_zero]; rw [mul_sub, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl (fun p _ => by ring)
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_comm] at hP1
  rw [le_div_iff₀ hI0']
  exact hP1

end CubeMurmurations
