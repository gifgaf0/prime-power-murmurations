import OddPowerMurmurations.ReductionsOdd
import PrimeCubeMurmurations.PrimeAverage

/-!
# The prime average at `p^d`, `d` odd (Section 6, items 4–6)

The cubes file `PrimeAverage` with `p³` replaced by `p^d`. The test function attached to `t` is
`g_t(x) = Φ(x^d/N) cos(α x^{−d/2}) Ĥ₀(β x^{−d/2})` (`gfunj`), `α = (K−1)t/2`, `β = σt/2`, supported in
`[Y₁, Y₂]` with `Y^d = aN, bN` (`YKj`). This file proves
* `gfunj_testFn`: `g_t` is a test function for Lemma 9, with explicit constant `Bgj`;
* `integral_gfunj`: `∫_{Y₁}^{Y₂} g_t = ∫_a^b Φ(y) cos(α(yN)^{−1/2}) Ĥ₀(β(yN)^{−1/2}) N/(d(yN)^{1−1/d}) dy`
  (substitution `y = x^d/N`);
* `prime_averagej`: `Σ_p log p Φ(p^d/N) V_d(p)` against `(2ζ(2)Ĥ₀(0))⁻¹ Σ_{|t|≤T} F_M(t) ∫ g_t`, with the
  errors of `prop7j_reduced` and `lemma9j`;
* `denominatorj`: `Σ_p log p Φ(p^d/N) = ∫_a^b Φ(y) N/(d(yN)^{1−1/d}) dy + O(B √Y₂ log² Y₂)`.
`NK`, `testFn_of_bounds`, `prod3_deriv_bound`, `testFn_mono`, `sum_log_primes_le` and the smoothness of
`Ĥ₀` are reused from the cubes file.
-/

open scoped ContDiff
open Finset MeasureTheory CubeMurmurations

namespace OddMurmurations

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false

/-! ## The test functions `g_t` -/

/-- `g(x) = Φ(x³/N) cos(α x^{−3/2}) Ĥ₀(β x^{−3/2})`. -/
noncomputable def gfunj (d : ℕ) (Φ H0 : ℝ → ℝ) (N α β : ℝ) (x : ℝ) : ℝ :=
  Φ (x ^ d / N) * Real.cos (α * x ^ (-((d : ℝ) / 2))) * Hr H0 (β * x ^ (-((d : ℝ) / 2)))

section Gfun

variable {d : ℕ} (hd : Odd d)
include hd

variable {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ) {a b : ℝ} (ha : 0 < a)
  (hΦs : ∀ y, Φ y ≠ 0 → a ≤ y ∧ y ≤ b)
  {H0 : ℝ → ℝ} (hG : IsBump H0) (heven : ∀ v, H0 (-v) = H0 v) {N : ℝ} (hN : 0 < N) (α β : ℝ)

include ha hΦs hN in
lemma gfunj_eq_zero_of_lt (y : ℝ) (hy : y < min 1 (a * N)) : gfunj d Φ H0 N α β y = 0 := by
  have hy3 : y ^ d < a * N := by
    rcases le_or_gt y 0 with h | h
    · have : y ^ d ≤ 0 := Odd.pow_nonpos hd h
      have : 0 < a * N := by positivity
      linarith
    · have h1 : y < 1 := lt_of_lt_of_le hy (min_le_left _ _)
      have h2 : y < a * N := lt_of_lt_of_le hy (min_le_right _ _)
      have := pow_le_of_le_one h.le h1.le hd.pos.ne'
      linarith
  have : Φ (y ^ d / N) = 0 := by
    by_contra h
    have := (hΦs _ h).1
    rw [le_div_iff₀ hN] at this; linarith
  simp [gfunj, this]

include hΦ ha hΦs hG heven hN in
lemma gfunj_contDiff : ContDiff ℝ 1 (gfunj d Φ H0 N α β) := by
  refine contDiff_iff_contDiffAt.mpr (fun x => ?_)
  rcases lt_or_ge 0 x with hx | hx
  · have hr : ContDiffAt ℝ 1 (fun x : ℝ => x ^ (-((d : ℝ) / 2))) x :=
      Real.contDiffAt_rpow_const_of_ne hx.ne'
    have h1 : ContDiffAt ℝ 1 (fun x : ℝ => Φ (x ^ d / N)) x :=
      hΦ.contDiffAt.comp x ((contDiffAt_id.pow d).div_const N)
    have h2 : ContDiffAt ℝ 1 (fun x : ℝ => Real.cos (α * x ^ (-((d : ℝ) / 2)))) x :=
      Real.contDiff_cos.contDiffAt.comp x (contDiffAt_const.mul hr)
    have h3 : ContDiffAt ℝ 1 (fun x : ℝ => Hr H0 (β * x ^ (-((d : ℝ) / 2)))) x :=
      (Hr_contDiff hG heven).contDiffAt.comp x (contDiffAt_const.mul hr)
    exact (h1.mul h2).mul h3
  · have hδ : 0 < min 1 (a * N) := lt_min one_pos (by positivity)
    have hev : gfunj d Φ H0 N α β =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds (lt_of_le_of_lt hx hδ)] with y hy
      exact gfunj_eq_zero_of_lt hd ha hΦs hN α β y hy
    exact contDiffAt_const.congr_of_eventuallyEq hev

variable {Y₁ Y₂ : ℝ} (hY₁ : 0 < Y₁) (hY₁d : Y₁ ^ d = a * N) (hY₂d : Y₂ ^ d = b * N)

include hΦs hN hY₁ hY₁d hY₂d in
lemma gfunj_support (x : ℝ) (hx : gfunj d Φ H0 N α β x ≠ 0) : Y₁ ≤ x ∧ x ≤ Y₂ := by
  have hΦx : Φ (x ^ d / N) ≠ 0 := by
    intro h; apply hx; simp [gfunj, h]
  obtain ⟨h1, h2⟩ := hΦs _ hΦx
  rw [le_div_iff₀ hN] at h1; rw [div_le_iff₀ hN] at h2
  have hm := (Odd.strictMono_pow (R := ℝ) hd)
  exact ⟨hm.le_iff_le.mp (by rw [hY₁d]; linarith), hm.le_iff_le.mp (by rw [hY₂d]; linarith)⟩

variable (MΦ DΦ : ℝ) (hMΦ : ∀ y, |Φ y| ≤ MΦ) (hDΦ : ∀ y, |deriv Φ y| ≤ DΦ)

include hG heven hMΦ in
lemma abs_gfunj_le (x : ℝ) : |gfunj d Φ H0 N α β x| ≤ MΦ * ∫ v, |H0 v| := by
  rw [gfunj, abs_mul, abs_mul]
  have hM0 : 0 ≤ MΦ := le_trans (abs_nonneg _) (hMΦ 0)
  calc |Φ (x ^ d / N)| * |Real.cos (α * x ^ (-((d : ℝ) / 2)))| * |Hr H0 (β * x ^ (-((d : ℝ) / 2)))|
      ≤ MΦ * 1 * ∫ v, |H0 v| :=
        mul_le_mul (mul_le_mul (hMΦ _) (Real.abs_cos_le_one _) (abs_nonneg _) hM0)
          (abs_Hr_le hG heven _) (abs_nonneg _) (by positivity)
    _ = _ := by ring

include hΦ hG heven hN hY₁ hMΦ hDΦ in
lemma abs_deriv_gfunj_le (x : ℝ) (hx : x ∈ Set.Icc Y₁ Y₂) :
    |deriv (gfunj d Φ H0 N α β) x| ≤
      DΦ * ((d : ℝ) * Y₂ ^ (d - 1) / N) * (∫ v, |H0 v|) +
        MΦ * (|α| * (((d : ℝ) / 2) * Y₁ ^ (-((d : ℝ) / 2) - 1))) * (∫ v, |H0 v|) +
        MΦ * ((∫ v, |H0 v|) * (|β| * (((d : ℝ) / 2) * Y₁ ^ (-((d : ℝ) / 2) - 1)))) := by
  obtain ⟨hx1, hx2⟩ := hx
  have hx0 : 0 < x := lt_of_lt_of_le hY₁ hx1
  have hI : 0 ≤ ∫ v, |H0 v| := integral_nonneg (fun _ => abs_nonneg _)
  have hM0 : 0 ≤ MΦ := le_trans (abs_nonneg _) (hMΦ 0)
  have hD0 : 0 ≤ DΦ := le_trans (abs_nonneg _) (hDΦ 0)
  have hY₂0 : 0 < Y₂ := hx0.trans_le hx2
  set s' : ℝ := (-((d : ℝ) / 2)) * x ^ (-((d : ℝ) / 2) - 1)
  have hs : HasDerivAt (fun x : ℝ => x ^ (-((d : ℝ) / 2))) s' x :=
    Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
  have hu : HasDerivAt (fun x : ℝ => x ^ d / N) ((↑d * x ^ (d - 1)) / N) x :=
    (hasDerivAt_pow d x).div_const N
  have h1 : HasDerivAt (fun x : ℝ => Φ (x ^ d / N))
      (deriv Φ (x ^ d / N) * ((↑d * x ^ (d - 1)) / N)) x :=
    ((hΦ.differentiable one_ne_zero) (x ^ d / N)).hasDerivAt.comp x hu
  have h2 : HasDerivAt (fun x : ℝ => Real.cos (α * x ^ (-((d : ℝ) / 2))))
      (-Real.sin (α * x ^ (-((d : ℝ) / 2))) * (α * s')) x :=
    (Real.hasDerivAt_cos _).comp x (hs.const_mul α)
  have h3 : HasDerivAt (fun x : ℝ => Hr H0 (β * x ^ (-((d : ℝ) / 2))))
      (deriv (Hr H0) (β * x ^ (-((d : ℝ) / 2))) * (β * s')) x :=
    ((Hr_differentiable hG heven) _).hasDerivAt.comp x (hs.const_mul β)
  have hg : HasDerivAt (gfunj d Φ H0 N α β) _ x := (h1.mul h2).mul h3
  rw [hg.deriv]
  -- bounds on the pieces
  have hs'b : |s'| ≤ ((d : ℝ) / 2) * Y₁ ^ (-((d : ℝ) / 2) - 1) := by
    simp only [s']
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    rw [abs_mul, abs_of_nonpos (by linarith : (-((d : ℝ) / 2)) ≤ 0),
      abs_of_pos (Real.rpow_pos_of_pos hx0 _), neg_neg]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hY₁ hx1 (by linarith))
      (by positivity)
  have hS0 : 0 ≤ ((d : ℝ) / 2) * Y₁ ^ (-((d : ℝ) / 2) - 1) := by positivity
  have b1 : |deriv Φ (x ^ d / N) * ((↑d * x ^ (d - 1)) / N)| ≤ DΦ * ((d : ℝ) * Y₂ ^ (d - 1) / N) := by
    rw [abs_mul]
    refine mul_le_mul (hDΦ _) ?_ (abs_nonneg _) hD0
    rw [abs_div, abs_of_pos hN]
    apply div_le_div_of_nonneg_right _ hN.le
    have : x ^ (d - 1) ≤ Y₂ ^ (d - 1) := pow_le_pow_left₀ hx0.le hx2 _
    rw [abs_mul, Nat.abs_cast, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg d)
  have b2 : |-Real.sin (α * x ^ (-((d : ℝ) / 2))) * (α * s')| ≤
      |α| * (((d : ℝ) / 2) * Y₁ ^ (-((d : ℝ) / 2) - 1)) := by
    rw [abs_mul, abs_neg, abs_mul]
    have := Real.abs_sin_le_one (α * x ^ (-((d : ℝ) / 2)))
    calc _ ≤ 1 * (|α| * (((d : ℝ) / 2) * Y₁ ^ (-((d : ℝ) / 2) - 1))) :=
          mul_le_mul this (mul_le_mul_of_nonneg_left hs'b (abs_nonneg _)) (by positivity) zero_le_one
      _ = _ := one_mul _
  have b3 : |deriv (Hr H0) (β * x ^ (-((d : ℝ) / 2))) * (β * s')| ≤
      (∫ v, |H0 v|) * (|β| * (((d : ℝ) / 2) * Y₁ ^ (-((d : ℝ) / 2) - 1))) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (abs_deriv_Hr_le hG heven _) (mul_le_mul_of_nonneg_left hs'b (abs_nonneg _))
      (by positivity) hI
  have := prod3_deriv_bound _ _ _ _ _ _ _ _ _ _ _ (by positivity) hM0 b1
    (Real.abs_cos_le_one (α * x ^ (-((d : ℝ) / 2)))) (hMΦ (x ^ d / N)) b2
    (abs_Hr_le hG heven (β * x ^ (-((d : ℝ) / 2)))) b3
  refine this.trans (le_of_eq ?_)
  ring

include hΦ ha hΦs hG heven hN hY₁ hY₁d hY₂d hMΦ hDΦ in
/-- **`g_t` is a test function**, with an explicit constant. -/
theorem gfunj_testFn (h12 : Y₁ ≤ Y₂) :
    TestFn (gfunj d Φ H0 N α β) Y₁ Y₂
      (max (MΦ * ∫ v, |H0 v|)
        ((DΦ * ((d : ℝ) * Y₂ ^ (d - 1) / N) * (∫ v, |H0 v|) +
          MΦ * (|α| * (((d : ℝ) / 2) * Y₁ ^ (-((d : ℝ) / 2) - 1))) * (∫ v, |H0 v|) +
          MΦ * ((∫ v, |H0 v|) * (|β| * (((d : ℝ) / 2) * Y₁ ^ (-((d : ℝ) / 2) - 1))))) * (Y₂ - Y₁))) :=
  testFn_of_bounds _ Y₁ Y₂ h12 (gfunj_contDiff hd hΦ ha hΦs hG heven hN α β)
    (gfunj_support hd hΦs hN α β hY₁ hY₁d hY₂d) _ _ (abs_gfunj_le hd hG heven α β MΦ hMΦ)
    (abs_deriv_gfunj_le hd hΦ hG heven hN α β hY₁ MΦ DΦ hMΦ hDΦ)

end Gfun

/-! ## The substitution `y = x³/N` -/

/-- The integrand after the substitution `y = x³/N`:
`Φ(y) cos(α (yN)^{−1/2}) Ĥ₀(β (yN)^{−1/2}) · N / (3 (yN)^{2/3})`. -/
noncomputable def gsubj (d : ℕ) (Φ H0 : ℝ → ℝ) (N α β : ℝ) (y : ℝ) : ℝ :=
  Φ y * Real.cos (α * (y * N) ^ (-(1 / 2 : ℝ))) * Hr H0 (β * (y * N) ^ (-(1 / 2 : ℝ))) *
    (N / ((d : ℝ) * (y * N) ^ (1 - 1 / (d : ℝ))))

section Subst

variable {d : ℕ} (hd : Odd d)
include hd

variable {Φ : ℝ → ℝ} (hΦ : Continuous Φ) {a b : ℝ} (ha : 0 < a)
  {H0 : ℝ → ℝ} (hG : IsBump H0) (heven : ∀ v, H0 (-v) = H0 v) {N : ℝ} (hN : 0 < N) (α β : ℝ)
  {Y₁ Y₂ : ℝ} (hY₁ : 0 < Y₁) (h12 : Y₁ ≤ Y₂) (hY₁d : Y₁ ^ d = a * N) (hY₂d : Y₂ ^ d = b * N)

include hΦ hG heven hN in
lemma gsubj_continuousOn : ContinuousOn (gsubj d Φ H0 N α β) (Set.Ioi 0) := by
  intro y hy
  have hy0 : 0 < y := hy
  have hyN : y * N ≠ 0 := (mul_pos hy0 hN).ne'
  have hc1 : ContinuousAt (fun y : ℝ => (y * N) ^ (-(1 / 2 : ℝ))) y :=
    ContinuousAt.comp (g := fun z : ℝ => z ^ (-(1 / 2 : ℝ))) (Real.continuousAt_rpow_const _ _ (Or.inl hyN))
      (continuousAt_id.mul continuousAt_const)
  have hc2 : ContinuousAt (fun y : ℝ => (y * N) ^ (1 - 1 / (d : ℝ))) y :=
    ContinuousAt.comp (g := fun z : ℝ => z ^ (1 - 1 / (d : ℝ))) (Real.continuousAt_rpow_const _ _ (Or.inl hyN))
      (continuousAt_id.mul continuousAt_const)
  have hden : (d : ℝ) * (y * N) ^ (1 - 1 / (d : ℝ)) ≠ 0 := by
    have := Real.rpow_pos_of_pos (mul_pos hy0 hN) (1 - 1 / (d : ℝ))
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd.pos
    positivity
  have hHr := (Hr_contDiff hG heven).continuous
  refine ContinuousAt.continuousWithinAt ?_
  exact (((hΦ.continuousAt.mul (Real.continuous_cos.continuousAt.comp
    (continuousAt_const.mul hc1))).mul (hHr.continuousAt.comp (continuousAt_const.mul hc1))).mul
    (continuousAt_const.div (continuousAt_const.mul hc2) hden))

include hN in
lemma gsubj_comp (x : ℝ) (hx : 0 < x) :
    gsubj d Φ H0 N α β (x ^ d / N) * ((d : ℝ) * x ^ (d - 1) / N) = gfunj d Φ H0 N α β x := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.pos.ne'
  have e1 : x ^ d / N * N = x ^ d := by field_simp
  have e2 : (x ^ d) ^ (-(1 / 2 : ℝ)) = x ^ (-((d : ℝ) / 2)) := by
    rw [← Real.rpow_natCast x d, ← Real.rpow_mul hx.le]; congr 1; ring
  have e3 : (x ^ d) ^ (1 - 1 / (d : ℝ)) = x ^ (d - 1) := by
    rw [← Real.rpow_natCast x (d - 1), ← Real.rpow_natCast x d, ← Real.rpow_mul hx.le]
    congr 1
    rw [mul_sub, mul_one, mul_one_div_cancel hd0, Nat.cast_sub (by have := hd.pos; omega : 1 ≤ d),
      Nat.cast_one]
  simp only [gsubj, gfunj, e1, e2, e3]
  have : x ^ (d - 1) ≠ 0 := by positivity
  field_simp

include hΦ ha hG heven hN hY₁ h12 hY₁d hY₂d in
/-- **The main term of the prime average**: `∫_{Y₁}^{Y₂} g = ∫_a^b gsub` (substitution `y = x³/N`). -/
theorem integral_gfunj :
    ∫ x in Y₁..Y₂, gfunj d Φ H0 N α β x = ∫ y in a..b, gsubj d Φ H0 N α β y := by
  have hf : ∀ x ∈ Set.uIcc Y₁ Y₂, HasDerivAt (fun x : ℝ => x ^ d / N) ((d : ℝ) * x ^ (d - 1) / N) x :=
    fun x _ => (hasDerivAt_pow d x).div_const N
  have hf' : ContinuousOn (fun x : ℝ => (d : ℝ) * x ^ (d - 1) / N) (Set.uIcc Y₁ Y₂) :=
    (by fun_prop : Continuous (fun x : ℝ => (d : ℝ) * x ^ (d - 1) / N)).continuousOn
  have himg : (fun x : ℝ => x ^ d / N) '' Set.uIcc Y₁ Y₂ ⊆ Set.Ioi 0 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Set.uIcc_of_le h12] at hx
    have : 0 < x := lt_of_lt_of_le hY₁ hx.1
    show 0 < x ^ d / N; positivity
  have hsub := intervalIntegral.integral_comp_mul_deriv' hf hf'
    ((gsubj_continuousOn hd hΦ hG heven hN α β).mono himg)
  have ha' : Y₁ ^ d / N = a := by rw [hY₁d]; field_simp
  have hb' : Y₂ ^ d / N = b := by rw [hY₂d]; field_simp
  simp only [ha', hb'] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr (fun x hx => ?_)
  rw [Set.uIcc_of_le h12] at hx
  exact (gsubj_comp hd hN α β x (lt_of_lt_of_le hY₁ hx.1)).symm

end Subst

/-! ## The prime average of the reduced per-prime sum -/

/-- `Y = (aN)^{1/d}`. -/
noncomputable def YKj (d : ℕ) (a : ℝ) (K : ℕ) : ℝ := (a * NK K) ^ (1 / (d : ℝ))

/-- The test function attached to `t`: `α = (K−1)t/2`, `β = σt/2`. -/
noncomputable def gKj (d : ℕ) (Φ H0 : ℝ → ℝ) (θ : ℝ) (K : ℕ) (t : ℤ) : ℝ → ℝ :=
  gfunj d Φ H0 (NK K) (((K : ℝ) - 1) * t / 2) ((K : ℝ) ^ θ * t / 2)

/-- The test-function constant of `gfunj_testFn`, with `|α| ≤ α₀` and `|β| ≤ β₀`. -/
noncomputable def Bgj (d : ℕ) (MΦ DΦ IH N Y₁ Y₂ α₀ β₀ : ℝ) : ℝ :=
  max (MΦ * IH) ((DΦ * ((d : ℝ) * Y₂ ^ (d - 1) / N) * IH + MΦ * (α₀ * (((d : ℝ) / 2) * Y₁ ^ (-((d : ℝ) / 2) - 1))) * IH +
    MΦ * (IH * (β₀ * (((d : ℝ) / 2) * Y₁ ^ (-((d : ℝ) / 2) - 1))))) * (Y₂ - Y₁))

lemma YKj_pow (d : ℕ) (hd : 0 < d) (a : ℝ) (ha : 0 ≤ a) {K : ℕ} (hK : 2 ≤ K) :
    YKj d a K ^ d = a * NK K := by
  have h0 : 0 ≤ a * NK K := mul_nonneg ha (NK_pos hK).le
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold YKj
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0, one_div_mul_cancel hd0, Real.rpow_one]

lemma YKj_pos (d : ℕ) (a : ℝ) (ha : 0 < a) {K : ℕ} (hK : 2 ≤ K) : 0 < YKj d a K :=
  Real.rpow_pos_of_pos (mul_pos ha (NK_pos hK)) _

lemma Pj_eq_rpow (d p : ℕ) : Pj d p = (p : ℝ) ^ ((d : ℝ) / 2) := by
  rw [Pj, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 1; ring

/-- At a prime, the test function is the per-prime factor of `prop7_reduced`. -/
lemma gKj_prime (d : ℕ) (Φ H0 : ℝ → ℝ) (θ : ℝ) (K : ℕ) (t : ℤ) {p : ℕ} (hp : p.Prime) :
    gKj d Φ H0 θ K t p = Φ ((p : ℝ) ^ d / NK K) *
      (Real.cos (((K : ℝ) - 1) * ytj d p t) * Hr H0 ((K : ℝ) ^ θ * ytj d p t)) := by
  have hP := Pj_pos d hp
  have e : (p : ℝ) ^ (-((d : ℝ) / 2)) = (Pj d p)⁻¹ := by
    rw [Pj_eq_rpow, Real.rpow_neg (Nat.cast_nonneg _)]
  simp only [gKj, gfunj, e, ytj]
  rw [mul_assoc]; congr 3 <;> field_simp

set_option maxHeartbeats 4000000 in
/-- **The prime average** (items 4–6 of Section 6, before the asymptotic bookkeeping): with
`w(p) = log p · Φ(p³/N)`, `c₁ = √a/8π`, uniformly in `K ≥ K₀` with `Y₁ ≥ 2`, in
`K^{1−θ+ε} ≤ T ≤ c₁K` and in `M ≥ 1`,
`‖Σ_p w(p) V₃(p) − (2ζ(2)Ĥ₀(0))⁻¹ Σ_{|t|≤T} F_M(t) ∫ g_t‖ ≤ M_Φ (Y₂+1) log Y₂ · E₇ + |c|(2T+1) E₉`,
where `E₇` is the error of `prop7_reduced` and `E₉` that of Lemma 9 for the test-function constant
`B_T` (uniform in `|t| ≤ T`). -/
theorem prime_averagej {d : ℕ} (hd : Odd d) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hΦs : ∀ y, Φ y ≠ 0 → a ≤ y ∧ y ≤ b) (MΦ DΦ : ℝ) (hMΦ : ∀ y, |Φ y| ≤ MΦ)
    (hDΦ : ∀ y, |deriv Φ y| ≤ DΦ)
    {H0 : ℝ → ℝ} (hG : IsBump H0) (heven : ∀ v, H0 (-v) = H0 v) (hI0 : ∫ v, H0 v ≠ 0)
    (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (dimS : ℕ → ℝ) (hdim : DimFormula dimS)
    (Tr : ℕ → ℕ → ℝ) (Hc : ℕ → ℝ) (Lv : ℤ → ℝ) (hTF : TraceFormulaPj d Tr Hc)
    (hCN : ClassNumberFormula Hc Lv) (hTG : TruncationGRH Lv) (hyp : PrimeSumsGRH)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) (A k : ℕ) (hk : 3 ≤ k) :
    ∃ C₇ C₉ K₀ : ℝ, ∀ K : ℕ, K₀ ≤ K → 2 ≤ YKj d a K →
      ∀ T : ℕ, (K : ℝ) ^ (1 - θ + ε) ≤ T → (T : ℝ) ≤ Real.sqrt a / (8 * Real.pi) * K →
      ∀ M : ℝ, 1 ≤ M →
        ‖(∑ p ∈ primesUpTo (YKj d b K),
            ((Real.log p * Φ ((p : ℝ) ^ d / NK K) * Vj d H0 K ((K : ℝ) ^ θ) dimS Tr p : ℝ) : ℂ)) -
          ((3 / (Real.pi ^ 2 * ∫ v, H0 v) : ℝ) : ℂ) * ∑ t ∈ Icc (-(T : ℤ)) T,
            FMj d t M * ((∫ x in YKj d a K..YKj d b K, gKj d Φ H0 θ K t x : ℝ) : ℂ)‖ ≤
        MΦ * ((YKj d b K + 1) * Real.log (YKj d b K)) *
            (|C₇| * (((T : ℝ) + 1) * (K : ℝ) ^ (2 * ε) *
              ((T : ℝ) ^ 3 / (K : ℝ) ^ 2 + 1 / K + M ^ (-(1 / 2 : ℝ) + ε)) + 1 / (K : ℝ) ^ A)) +
          |3 / (Real.pi ^ 2 * ∫ v, H0 v)| * ((2 * T + 1) *
            (C₉ * Bgj d MΦ DΦ (∫ v, |H0 v|) (NK K) (YKj d a K) (YKj d b K) (((K : ℝ) - 1) * T / 2)
                ((K : ℝ) ^ θ * T / 2) * Real.sqrt (YKj d b K) * Real.log (YKj d b K) ^ 2 *
                M ^ (1 / 2 + ε) +
              12 * k.factorial * Bgj d MΦ DΦ (∫ v, |H0 v|) (NK K) (YKj d a K) (YKj d b K)
                (((K : ℝ) - 1) * T / 2) ((K : ℝ) ^ θ * T / 2) * M ^ k * YKj d b K *
                (Real.log (YKj d b K) + 1) / YKj d a K ^ (k - 3))) := by
  set c₁ : ℝ := Real.sqrt a / (8 * Real.pi)
  set c₂ : ℝ := Real.sqrt b / (4 * Real.pi)
  have hpi := Real.pi_pos
  have hc₁ : 0 < c₁ := by have := Real.sqrt_pos.mpr ha; positivity
  have hc₁₂ : c₁ ≤ c₂ := by
    simp only [c₁, c₂]
    have h1 : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.sqrt_nonneg a]
  obtain ⟨C₇, K₇, h7⟩ := prop7j_reduced d hG heven hI0 θ hθ0 hθ1 c₁ c₂ hc₁ hc₁₂ dimS hdim Tr Hc Lv
    hTF hCN hTG ε hε A
  have hba : 1 ≤ b / a := by rw [le_div_iff₀ ha]; linarith
  obtain ⟨C₉, hC₉, h9⟩ := lemma9j hd hyp ε hε hε1 (b / a) hba k hk
  refine ⟨C₇, C₉, max K₇ 2, ?_⟩
  intro K hK hY1 T hT1 hT2 M hM
  have hK2 : (2 : ℝ) ≤ K := le_trans (le_max_right _ _) hK
  have hK2n : 2 ≤ K := by exact_mod_cast hK2
  have hN := NK_pos hK2n
  set N := NK K
  set σ : ℝ := (K : ℝ) ^ θ
  set Y₁ := YKj d a K
  set Y₂ := YKj d b K
  set IH : ℝ := ∫ v, |H0 v|
  have hIH : 0 ≤ IH := integral_nonneg (fun _ => abs_nonneg _)
  have hM0 : 0 ≤ MΦ := le_trans (abs_nonneg _) (hMΦ 0)
  have hD0 : 0 ≤ DΦ := le_trans (abs_nonneg _) (hDΦ 0)
  have hY₁d : Y₁ ^ d = a * N := YKj_pow d hd.pos a ha.le hK2n
  have hY₂d : Y₂ ^ d = b * N := YKj_pow d hd.pos b (by linarith) hK2n
  have hY₁0 : 0 < Y₁ := YKj_pos d a ha hK2n
  have hm3 := (Odd.strictMono_pow (R := ℝ) hd)
  have h12 : Y₁ ≤ Y₂ := hm3.le_iff_le.mp (by rw [hY₁d, hY₂d]; nlinarith)
  have hY₂A : Y₂ ≤ b / a * Y₁ := by
    apply hm3.le_iff_le.mp
    rw [mul_pow, hY₂d, hY₁d]
    have hq : b / a ≤ (b / a) ^ d := le_self_pow₀ hba hd.pos.ne'
    have : b * N = b / a * (a * N) := by field_simp
    rw [this]; exact mul_le_mul_of_nonneg_right hq (by positivity)
  have hY₂1 : 1 ≤ Y₂ := by linarith
  set c : ℝ := 3 / (Real.pi ^ 2 * ∫ v, H0 v)
  set E7 : ℝ := |C₇| * (((T : ℝ) + 1) * (K : ℝ) ^ (2 * ε) *
      ((T : ℝ) ^ 3 / (K : ℝ) ^ 2 + 1 / K + M ^ (-(1 / 2 : ℝ) + ε)) + 1 / (K : ℝ) ^ A)
  set BT := Bgj d MΦ DΦ IH N Y₁ Y₂ (((K : ℝ) - 1) * T / 2) (σ * T / 2)
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hK0 : (0 : ℝ) < K := by linarith
  have hX0 : 0 ≤ ((T : ℝ) + 1) * (K : ℝ) ^ (2 * ε) *
      ((T : ℝ) ^ 3 / (K : ℝ) ^ 2 + 1 / K + M ^ (-(1 / 2 : ℝ) + ε)) + 1 / (K : ℝ) ^ A := by
    have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ M) (-(1 / 2 : ℝ) + ε)
    have := Real.rpow_nonneg hK0.le (2 * ε)
    positivity
  have hE7 : 0 ≤ E7 := mul_nonneg (abs_nonneg _) hX0
  -- (1) the per-prime reduction, prime by prime
  have hprime : ∀ p ∈ primesUpTo Y₂, ‖((Real.log p * Φ ((p : ℝ) ^ d / N) *
      Vj d H0 K σ dimS Tr p : ℝ) : ℂ) - (c : ℂ) * (((Real.log p * Φ ((p : ℝ) ^ d / N) : ℝ) : ℂ) *
        mainPj d H0 K σ p T M)‖ ≤ Real.log p * (MΦ * E7) := by
    intro p hp
    simp only [primesUpTo, Finset.mem_filter] at hp
    have hpp := hp.2
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [show ((Real.log p * Φ ((p : ℝ) ^ d / N) * Vj d H0 K σ dimS Tr p : ℝ) : ℂ) -
        (c : ℂ) * (((Real.log p * Φ ((p : ℝ) ^ d / N) : ℝ) : ℂ) * mainPj d H0 K σ p T M) =
        ((Real.log p * Φ ((p : ℝ) ^ d / N) : ℝ) : ℂ) *
          ((Vj d H0 K σ dimS Tr p : ℂ) - (c : ℂ) * mainPj d H0 K σ p T M) by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hlog, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hlog
    by_cases hΦp : Φ ((p : ℝ) ^ d / N) = 0
    · rw [hΦp, abs_zero, zero_mul]; exact mul_nonneg hM0 hE7
    obtain ⟨hlo, hhi⟩ := hΦs _ hΦp
    rw [le_div_iff₀ hN] at hlo; rw [div_le_iff₀ hN] at hhi
    have hsN := sqrt_NK (K := K) (by omega)
    have hP1 : c₁ * K ≤ Pj d p := by
      have h1 : Real.sqrt (a * N) ≤ Pj d p := Real.sqrt_le_sqrt hlo
      rw [Real.sqrt_mul ha.le, hsN] at h1
      refine le_trans ?_ h1
      simp only [c₁]
      rw [div_mul_eq_mul_div, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hP2 : Pj d p ≤ c₂ * K := by
      have h1 : Pj d p ≤ Real.sqrt (b * N) := Real.sqrt_le_sqrt hhi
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
  have hswap : ∑ p ∈ primesUpTo Y₂, ((Real.log p * Φ ((p : ℝ) ^ d / N) : ℝ) : ℂ) *
        mainPj d H0 K σ p T M =
      ∑ t ∈ Icc (-(T : ℤ)) T, ∑ p ∈ primesUpTo Y₂,
        (Real.log p : ℂ) * (gKj d Φ H0 θ K t p : ℂ) * SMj d t p M := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    simp only [primesUpTo, Finset.mem_filter] at hp
    rw [mainPj, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [gKj_prime d Φ H0 θ K t hp.2]
    push_cast; ring
  -- (3) Lemma 9 for each `t`
  set E9 : ℝ := C₉ * BT * Real.sqrt Y₂ * Real.log Y₂ ^ 2 * M ^ (1 / 2 + ε) +
    12 * k.factorial * BT * M ^ k * Y₂ * (Real.log Y₂ + 1) / Y₁ ^ (k - 3)
  have ht9 : ∀ t ∈ Icc (-(T : ℤ)) T, ‖∑ p ∈ primesUpTo Y₂,
      (Real.log p : ℂ) * (gKj d Φ H0 θ K t p : ℂ) * SMj d t p M -
        FMj d t M * ((∫ x in Y₁..Y₂, gKj d Φ H0 θ K t x : ℝ) : ℂ)‖ ≤ E9 := by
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
    have hTF0 := gfunj_testFn hd hΦ ha hΦs hG heven hN (((K : ℝ) - 1) * t / 2) (σ * t / 2) hY₁0 hY₁d hY₂d
      MΦ DΦ hMΦ hDΦ h12
    have hS : 0 ≤ ((d : ℝ) / 2) * Y₁ ^ (-((d : ℝ) / 2) - 1) := by
      have := Real.rpow_pos_of_pos hY₁0 (-((d : ℝ) / 2) - 1); positivity
    have hTFt : TestFn (gKj d Φ H0 θ K t) Y₁ Y₂ BT := by
      refine testFn_mono hTF0 ?_
      simp only [BT, Bgj]
      apply max_le_max le_rfl
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      gcongr
    exact h9 Y₁ Y₂ hY1 h12 hY₂A _ BT hTFt t M hM
  -- assemble
  have hdec : (∑ p ∈ primesUpTo Y₂,
        ((Real.log p * Φ ((p : ℝ) ^ d / N) * Vj d H0 K σ dimS Tr p : ℝ) : ℂ)) -
      (c : ℂ) * ∑ t ∈ Icc (-(T : ℤ)) T, FMj d t M * ((∫ x in Y₁..Y₂, gKj d Φ H0 θ K t x : ℝ) : ℂ) =
      (∑ p ∈ primesUpTo Y₂, (((Real.log p * Φ ((p : ℝ) ^ d / N) * Vj d H0 K σ dimS Tr p : ℝ) : ℂ) -
        (c : ℂ) * (((Real.log p * Φ ((p : ℝ) ^ d / N) : ℝ) : ℂ) * mainPj d H0 K σ p T M))) +
      (c : ℂ) * ∑ t ∈ Icc (-(T : ℤ)) T, (∑ p ∈ primesUpTo Y₂,
        (Real.log p : ℂ) * (gKj d Φ H0 θ K t p : ℂ) * SMj d t p M -
          FMj d t M * ((∫ x in Y₁..Y₂, gKj d Φ H0 θ K t x : ℝ) : ℂ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← hswap, ← Finset.mul_sum]
    ring
  rw [hdec]
  have hcard : ((Icc (-(T : ℤ)) T).card : ℝ) = 2 * T + 1 := by
    rw [Int.card_Icc]
    rw [show ((T : ℤ) + 1 - -(T : ℤ)) = ((2 * T + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
    push_cast; ring
  have hlogY : 0 ≤ Real.log Y₂ := Real.log_nonneg hY₂1
  have n1 : ‖∑ p ∈ primesUpTo Y₂, (((Real.log p * Φ ((p : ℝ) ^ d / N) * Vj d H0 K σ dimS Tr p : ℝ) : ℂ) -
        (c : ℂ) * (((Real.log p * Φ ((p : ℝ) ^ d / N) : ℝ) : ℂ) * mainPj d H0 K σ p T M))‖ ≤
      MΦ * ((Y₂ + 1) * Real.log Y₂) * E7 := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hprime).trans ?_)
    rw [← Finset.sum_mul]
    calc (∑ p ∈ primesUpTo Y₂, Real.log p) * (MΦ * E7) ≤ ((Y₂ + 1) * Real.log Y₂) * (MΦ * E7) :=
          mul_le_mul_of_nonneg_right (sum_log_primes_le Y₂ hY₂1) (mul_nonneg hM0 hE7)
      _ = _ := by ring
  have n2 : ‖(c : ℂ) * ∑ t ∈ Icc (-(T : ℤ)) T, (∑ p ∈ primesUpTo Y₂,
        (Real.log p : ℂ) * (gKj d Φ H0 θ K t p : ℂ) * SMj d t p M -
          FMj d t M * ((∫ x in Y₁..Y₂, gKj d Φ H0 θ K t x : ℝ) : ℂ))‖ ≤ |c| * ((2 * T + 1) * E9) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (norm_sum_le _ _).trans ?_
    rw [← hcard, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ ht9
  exact (norm_add_le _ _).trans (add_le_add n1 n2)

/-! ## The denominator (item 6) -/

lemma gfunj_zero (d : ℕ) (Φ H0 : ℝ → ℝ) (N x : ℝ) :
    gfunj d Φ H0 N 0 0 x = Φ (x ^ d / N) * ∫ v, H0 v := by
  simp [gfunj, Hr_zero]

/-- **The denominator** (`PrimeSumsGRH` with `r = 1`):
`Σ_p log p Φ(p³/N) = ∫_a^b Φ(y) N/(3(yN)^{2/3}) dy + O(B √Y₂ log² Y₂)`, with `B` the
test-function constant of `Φ(x³/N)Ĥ₀(0)` divided by `|Ĥ₀(0)|`. -/
theorem denominatorj {d : ℕ} (hd : Odd d) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hΦs : ∀ y, Φ y ≠ 0 → a ≤ y ∧ y ≤ b) (MΦ DΦ : ℝ) (hMΦ : ∀ y, |Φ y| ≤ MΦ)
    (hDΦ : ∀ y, |deriv Φ y| ≤ DΦ)
    {H0 : ℝ → ℝ} (hG : IsBump H0) (heven : ∀ v, H0 (-v) = H0 v) (hI0 : ∫ v, H0 v ≠ 0)
    (hyp : PrimeSumsGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 2 ≤ K → 2 ≤ YKj d a K →
      |∑ p ∈ primesUpTo (YKj d b K), Real.log p * Φ ((p : ℝ) ^ d / NK K) -
          ∫ y in a..b, Φ y * (NK K / ((d : ℝ) * (y * NK K) ^ (1 - 1 / (d : ℝ))))| ≤
        C * Bgj d MΦ DΦ (∫ v, |H0 v|) (NK K) (YKj d a K) (YKj d b K) 0 0 *
          Real.sqrt (YKj d b K) * Real.log (YKj d b K) ^ 2 / |∫ v, H0 v| := by
  have hba : 1 ≤ b / a := by rw [le_div_iff₀ ha]; linarith
  obtain ⟨C, hC, hP⟩ := hyp (b / a) hba
  refine ⟨C, hC, fun K hK2n hY1 => ?_⟩
  have hN := NK_pos hK2n
  set N := NK K
  set Y₁ := YKj d a K
  set Y₂ := YKj d b K
  set I0 : ℝ := ∫ v, H0 v
  have hI0' : 0 < |I0| := abs_pos.mpr hI0
  have hY₁d : Y₁ ^ d = a * N := YKj_pow d hd.pos a ha.le hK2n
  have hY₂d : Y₂ ^ d = b * N := YKj_pow d hd.pos b (by linarith) hK2n
  have hY₁0 : 0 < Y₁ := YKj_pos d a ha hK2n
  have hm3 := (Odd.strictMono_pow (R := ℝ) hd)
  have h12 : Y₁ ≤ Y₂ := hm3.le_iff_le.mp (by rw [hY₁d, hY₂d]; nlinarith)
  have hY₂A : Y₂ ≤ b / a * Y₁ := by
    apply hm3.le_iff_le.mp
    rw [mul_pow, hY₂d, hY₁d]
    have hq : b / a ≤ (b / a) ^ d := le_self_pow₀ hba hd.pos.ne'
    have : b * N = b / a * (a * N) := by field_simp
    rw [this]; exact mul_le_mul_of_nonneg_right hq (by positivity)
  have hTF0 := gfunj_testFn hd hΦ ha hΦs hG heven hN 0 0 hY₁0 hY₁d hY₂d MΦ DΦ hMΦ hDΦ h12
  simp only [abs_zero] at hTF0
  have hP1 := (hP 1 1 Y₁ Y₂ hY1 h12 hY₂A _ _ hTF0).1 rfl
  simp only [trivChar_one_apply, mul_one, Nat.cast_one, one_mul] at hP1
  -- the integral
  have hint := integral_gfunj hd hΦ.continuous ha hG heven hN 0 0 hY₁0 h12 hY₁d hY₂d
  have hsub : ∀ y, gsubj d Φ H0 N 0 0 y = I0 * (Φ y * (N / ((d : ℝ) * (y * N) ^ (1 - 1 / (d : ℝ))))) := by
    intro y; simp [gsubj, Hr_zero, I0]; ring
  simp only [hsub, intervalIntegral.integral_const_mul] at hint
  rw [hint] at hP1
  have e : (∑ p ∈ primesUpTo Y₂, (Real.log p : ℂ) * (gfunj d Φ H0 N 0 0 p : ℂ)) -
      ((I0 * ∫ y in a..b, Φ y * (N / ((d : ℝ) * (y * N) ^ (1 - 1 / (d : ℝ)))) : ℝ) : ℂ) =
      ((I0 * (∑ p ∈ primesUpTo Y₂, Real.log p * Φ ((p : ℝ) ^ d / N) -
        ∫ y in a..b, Φ y * (N / ((d : ℝ) * (y * N) ^ (1 - 1 / (d : ℝ))))) : ℝ) : ℂ) := by
    rw [show (∑ p ∈ primesUpTo Y₂, (Real.log p : ℂ) * (gfunj d Φ H0 N 0 0 p : ℂ)) =
        ((∑ p ∈ primesUpTo Y₂, Real.log p * gfunj d Φ H0 N 0 0 p : ℝ) : ℂ) by
      rw [Complex.ofReal_sum]; simp only [Complex.ofReal_mul], ← Complex.ofReal_sub]
    congr 1
    simp only [gfunj_zero]; rw [mul_sub, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl (fun p _ => by ring)
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_comm] at hP1
  rw [le_div_iff₀ hI0']
  exact hP1

end OddMurmurations
