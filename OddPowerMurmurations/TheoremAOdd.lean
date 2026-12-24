import OddPowerMurmurations.FiniteKOdd
import OddPowerMurmurations.TheoremBOdd
import PrimeCubeMurmurations.Limit

/-!
# The limit, and Theorem A at `p^d`, `d` odd

The cubes file `Limit` with the weight `y^{−2/3}` replaced by `y^{−(1−1/d)}`.
* `Jphij_eq_J1j`: `J(w) = ∫_a^b Φ(y) cos(2πw y^{−1/2}) y^{−(1−1/d)} dy`.
* `Jphij_decay`: `|J(w)| ≤ C/(1 + w²)` (`J` is the Fourier transform of the Schwartz function `ψ_d`).
* `JKj_sub_le`: `|J_K(t) − Ĥ₀(0)J(t)| ≤ |κ||t| a^{−1/2} ∫|H₀| ∫|Φ|y^{−(1−1/d)}`.
* `JKj_eq_avg`, `JKj_decay`: `J_K(t) = ∫ H₀(v) ½[J(t(1+κv/2π)) + J(t(1−κv/2π))] dv`, hence
  `|J_K(t)| ≤ C/(1 + t²)` uniformly for `|κ| ≤ π`.
* `theoremAj`: for `1 − 1/(3d) < θ < 1`, `M_d(K) → Λ_d = (2ζ(2))⁻¹ Σ_t f_d(t) J(t)/J(0)`.
* `theoremA_massesj`: with Theorem B, the limit is `J(0)⁻¹ Σ_c Σ_m mass_d(c, m)`.
The series lemmas over `ℤ` (`tendsto_sum_Icc`, `summable_inv_one_add_sq`), `Tk_tendsto`,
`κK_tendsto` and `contOn_Icc_rpow` are reused from the cubes file.
-/

open scoped ContDiff Topology SchwartzMap FourierTransform
open Finset MeasureTheory Filter Asymptotics CubeMurmurations

namespace OddMurmurations

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false

/-- `J(w)` as an integral over `[a, b]`. -/
noncomputable def J1j (d : ℕ) (Φ : ℝ → ℝ) (a b w : ℝ) : ℝ :=
  ∫ y in a..b, Φ y * Real.cos (2 * Real.pi * w * y ^ (-(1 / 2 : ℝ))) * y ^ (-(1 - 1 / (d : ℝ)))

section Jside

variable (d : ℕ) {Φ : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hΦs : ∀ y, Φ y ≠ 0 → a ≤ y ∧ y ≤ b)

include ha hab hΦs in
lemma Jphij_eq_J1j (w : ℝ) : Jphij d Φ w = J1j d Φ a b w := by
  rw [Jphij, J1j, intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  rw [← setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi
    (fun y hy => lt_of_lt_of_le ha hy.1 : Set.Icc a b ⊆ Set.Ioi 0)]
  · refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
    have hy0 : 0 < y := hy
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hy0.le]
  · intro y hy
    obtain ⟨_, hy2⟩ := hy
    have : Φ y = 0 := by
      by_contra h
      exact hy2 (hΦs y h)
    simp [this]

include ha hΦs in
/-- **Decay of `J`**: `|J(w)| ≤ C_J/(1 + w²)`. -/
lemma Jphij_decay (hΦ : ContDiff ℝ ∞ Φ) : ∃ CJ : ℝ, 0 ≤ CJ ∧ ∀ w : ℝ, |Jphij d Φ w| ≤ CJ / (1 + w ^ 2) := by
  set F := 𝓕 (psijS d hΦ ha hΦs)
  set S0 := SchwartzMap.seminorm ℝ 0 0 F
  set S2 := SchwartzMap.seminorm ℝ 2 0 F
  refine ⟨S0 + S2, add_nonneg (apply_nonneg _ _) (apply_nonneg _ _), fun w => ?_⟩
  have hF : ‖F w‖ = |Jphij d Φ w| := by
    simp only [F]; rw [fourier_psijS, Complex.norm_real, Real.norm_eq_abs]
  have h0 := SchwartzMap.norm_le_seminorm ℝ F w
  have h2 := SchwartzMap.norm_pow_mul_le_seminorm ℝ F 2 w
  rw [hF] at h0 h2
  rw [Real.norm_eq_abs, sq_abs] at h2
  rw [le_div_iff₀ (by positivity)]
  nlinarith

end Jside

section JKside

variable (d : ℕ) {Φ : ℝ → ℝ} (hΦc : Continuous Φ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
  {H0 : ℝ → ℝ} (hG : IsBump H0) (heven : ∀ v, H0 (-v) = H0 v)

include hΦc ha hab hG heven in
/-- **`J_K → Ĥ₀(0)J` pointwise**: `|J_K(t) − Ĥ₀(0)J(t)| ≤ |κ||t| a^{−1/2} ∫|H₀| ∫_a^b |Φ| y^{−2/3}`. -/
lemma JKj_sub_le (κ : ℝ) (t : ℤ) :
    |JKj d Φ H0 a b κ t - (∫ v, H0 v) * J1j d Φ a b t| ≤
      |κ| * |(t : ℝ)| * a ^ (-(1 / 2 : ℝ)) * (∫ v, |H0 v|) *
        ∫ y in a..b, |Φ y| * y ^ (-(1 - 1 / (d : ℝ))) := by
  have hHr := (Hr_contDiff hG heven).continuous
  have hcI : ∀ (g : ℝ → ℝ), Continuous g → ContinuousOn
      (fun y => Φ y * g (y ^ (-(1 / 2 : ℝ))) * y ^ (-(1 - 1 / (d : ℝ)))) (Set.uIcc a b) := by
    intro g hg y hy
    rw [Set.uIcc_of_le hab] at hy
    have hy0 : 0 < y := lt_of_lt_of_le ha hy.1
    exact ((hΦc.continuousAt.mul (hg.continuousAt.comp
      (Real.continuousAt_rpow_const _ _ (Or.inl hy0.ne')))).mul
      (Real.continuousAt_rpow_const _ _ (Or.inl hy0.ne'))).continuousWithinAt
  have i1 := (hcI (fun u => Real.cos (2 * Real.pi * t * u) * Hr H0 (κ * t * u)) (by fun_prop)).intervalIntegrable (μ := volume)
  have i2 := (hcI (fun u => Real.cos (2 * Real.pi * t * u)) (by fun_prop)).intervalIntegrable (μ := volume)
  have e : JKj d Φ H0 a b κ t - (∫ v, H0 v) * J1j d Φ a b t =
      ∫ y in a..b, Φ y * (Real.cos (2 * Real.pi * t * y ^ (-(1 / 2 : ℝ))) *
        (Hr H0 (κ * t * y ^ (-(1 / 2 : ℝ))) - Hr H0 0)) * y ^ (-(1 - 1 / (d : ℝ))) := by
    rw [JKj, J1j, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (by simpa only [mul_assoc] using i1) ((i2.const_mul (∫ v, H0 v)))]
    refine intervalIntegral.integral_congr (fun y _ => ?_)
    simp only [Hr_zero]; ring
  rw [e, ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  have hc2 : ContinuousOn (fun y => |κ| * |(t : ℝ)| * a ^ (-(1 / 2 : ℝ)) * (∫ v, |H0 v|) *
      (|Φ y| * y ^ (-(1 - 1 / (d : ℝ))))) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact continuousOn_const.mul (contOn_Icc_rpow ha _ hΦc.abs _)
  apply intervalIntegral.integral_mono_on hab _ (hc2.intervalIntegrable (μ := volume))
  · intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le ha hy.1
    have hr : 0 < y ^ (-(1 - 1 / (d : ℝ))) := Real.rpow_pos_of_pos hy0 _
    have hu : 0 < y ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hy0 _
    have hua : y ^ (-(1 / 2 : ℝ)) ≤ a ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos ha hy.1 (by norm_num)
    have hI : 0 ≤ ∫ v, |H0 v| := integral_nonneg (fun _ => abs_nonneg _)
    have hL := Hr_lip hG (κ * t * y ^ (-(1 / 2 : ℝ))) 0
    rw [sub_zero, abs_mul, abs_mul, abs_of_pos hu] at hL
    rw [abs_mul, abs_mul, abs_of_pos hr]
    have hc := Real.abs_cos_le_one (2 * Real.pi * t * y ^ (-(1 / 2 : ℝ)))
    have hb : |Real.cos (2 * Real.pi * t * y ^ (-(1 / 2 : ℝ))) *
        (Hr H0 (κ * t * y ^ (-(1 / 2 : ℝ))) - Hr H0 0)| ≤
        |κ| * |(t : ℝ)| * a ^ (-(1 / 2 : ℝ)) * ∫ v, |H0 v| := by
      rw [abs_mul]
      calc _ ≤ 1 * (|κ| * |(t : ℝ)| * y ^ (-(1 / 2 : ℝ)) * ∫ v, |H0 v|) :=
            mul_le_mul hc hL (abs_nonneg _) zero_le_one
        _ ≤ _ := by rw [one_mul]; gcongr
    calc |Φ y| * |Real.cos (2 * Real.pi * t * y ^ (-(1 / 2 : ℝ))) *
          (Hr H0 (κ * t * y ^ (-(1 / 2 : ℝ))) - Hr H0 0)| * y ^ (-(1 - 1 / (d : ℝ)))
        ≤ |Φ y| * (|κ| * |(t : ℝ)| * a ^ (-(1 / 2 : ℝ)) * ∫ v, |H0 v|) * y ^ (-(1 - 1 / (d : ℝ))) := by
          gcongr
      _ = _ := by ring
  · exact (((hcI (fun u => Real.cos (2 * Real.pi * t * u) * (Hr H0 (κ * t * u) - Hr H0 0))
      (by fun_prop)).intervalIntegrable (μ := volume)).abs).congr (fun y _ => by simp only [mul_assoc])

include hΦc ha hab in
lemma ii_helperj (g : ℝ → ℝ) (hg : Continuous g) :
    IntervalIntegrable (fun y => Φ y * g (y ^ (-(1 / 2 : ℝ))) * y ^ (-(1 - 1 / (d : ℝ)))) volume a b := by
  refine ContinuousOn.intervalIntegrable (fun y hy => ?_)
  rw [Set.uIcc_of_le hab] at hy
  have hy0 : 0 < y := lt_of_lt_of_le ha hy.1
  exact ((hΦc.continuousAt.mul (hg.continuousAt.comp
    (Real.continuousAt_rpow_const _ _ (Or.inl hy0.ne')))).mul
    (Real.continuousAt_rpow_const _ _ (Or.inl hy0.ne'))).continuousWithinAt

include hΦc ha hab hG heven in
/-- **Fubini**: `J_K(t) = ∫ H₀(v) ½[J(t(1+κv/2π)) + J(t(1−κv/2π))] dv`. -/
theorem JKj_eq_avg (κ : ℝ) (t : ℤ) :
    JKj d Φ H0 a b κ t = ∫ v, H0 v * ((J1j d Φ a b ((t : ℝ) * (1 + κ * v / (2 * Real.pi))) +
      J1j d Φ a b ((t : ℝ) * (1 - κ * v / (2 * Real.pi)))) / 2) := by
  have hΦm := hΦc.measurable
  have hHm := hG.1.continuous.measurable
  set F : ℝ → ℝ → ℝ := fun y v => Φ y * Real.cos (2 * Real.pi * t * y ^ (-(1 / 2 : ℝ))) *
      (H0 v * Real.cos (κ * t * y ^ (-(1 / 2 : ℝ)) * v)) * y ^ (-(1 - 1 / (d : ℝ))) with hF
  have h1 : JKj d Φ H0 a b κ t = ∫ y in Set.Ioc a b, ∫ v, F y v := by
    rw [JKj, intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc (fun y _ => ?_)
    simp only [F, Hr]
    rw [← integral_const_mul, ← integral_mul_const]
  have hint : Integrable (Function.uncurry F) ((volume.restrict (Set.Ioc a b)).prod volume) := by
    have hf : Integrable (fun y => |Φ y| * |y ^ (-(1 - 1 / (d : ℝ)))|) (volume.restrict (Set.Ioc a b)) := by
      have hc : ContinuousOn (fun y => |Φ y| * |y ^ (-(1 - 1 / (d : ℝ)))|) (Set.Icc a b) := by
        intro y hy
        have hy0 : 0 < y := lt_of_lt_of_le ha hy.1
        exact (hΦc.abs.continuousAt.mul
          (Real.continuousAt_rpow_const _ _ (Or.inl hy0.ne')).abs).continuousWithinAt
      exact (hc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hg : Integrable (fun v => |H0 v|) := (integrable_bump hG).abs
    refine (hf.mul_prod hg).mono' ?_ (Eventually.of_forall (fun p => ?_))
    · exact (by simp only [Function.uncurry_def, F]; fun_prop : Measurable (Function.uncurry F)).aestronglyMeasurable
    · have c1 := Real.abs_cos_le_one (2 * Real.pi * t * p.1 ^ (-(1 / 2 : ℝ)))
      have c2 := Real.abs_cos_le_one (κ * t * p.1 ^ (-(1 / 2 : ℝ)) * p.2)
      have n1 := abs_nonneg (Real.cos (2 * Real.pi * t * p.1 ^ (-(1 / 2 : ℝ))))
      have n2 := abs_nonneg (Real.cos (κ * t * p.1 ^ (-(1 / 2 : ℝ)) * p.2))
      have hcc : |Real.cos (2 * Real.pi * t * p.1 ^ (-(1 / 2 : ℝ)))| *
          |Real.cos (κ * t * p.1 ^ (-(1 / 2 : ℝ)) * p.2)| ≤ 1 := by nlinarith
      simp only [Function.uncurry, F, Real.norm_eq_abs, abs_mul]
      calc |Φ p.1| * |Real.cos (2 * Real.pi * t * p.1 ^ (-(1 / 2 : ℝ)))| *
            (|H0 p.2| * |Real.cos (κ * t * p.1 ^ (-(1 / 2 : ℝ)) * p.2)|) * |p.1 ^ (-(1 - 1 / (d : ℝ)))|
          = (|Φ p.1| * |p.1 ^ (-(1 - 1 / (d : ℝ)))|) * |H0 p.2| *
              (|Real.cos (2 * Real.pi * t * p.1 ^ (-(1 / 2 : ℝ)))| *
                |Real.cos (κ * t * p.1 ^ (-(1 / 2 : ℝ)) * p.2)|) := by ring
        _ ≤ (|Φ p.1| * |p.1 ^ (-(1 - 1 / (d : ℝ)))|) * |H0 p.2| * 1 :=
            mul_le_mul_of_nonneg_left hcc (by positivity)
        _ = _ := mul_one _
  have h2 := integral_integral_swap hint
  have h3 : ∀ v, ∫ y in Set.Ioc a b, F y v = H0 v * ((J1j d Φ a b ((t : ℝ) * (1 + κ * v / (2 * Real.pi))) +
      J1j d Φ a b ((t : ℝ) * (1 - κ * v / (2 * Real.pi)))) / 2) := by
    intro v
    have ip := ii_helperj d hΦc ha hab (fun u => Real.cos (2 * Real.pi * ((t : ℝ) * (1 + κ * v / (2 * Real.pi))) * u))
      (by fun_prop)
    have im := ii_helperj d hΦc ha hab (fun u => Real.cos (2 * Real.pi * ((t : ℝ) * (1 - κ * v / (2 * Real.pi))) * u))
      (by fun_prop)
    rw [← intervalIntegral.integral_of_le hab, J1j, J1j, ← intervalIntegral.integral_add ip im,
      ← intervalIntegral.integral_div, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun y _ => ?_)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    set u := y ^ (-(1 / 2 : ℝ))
    have ep : 2 * Real.pi * ((t : ℝ) * (1 + κ * v / (2 * Real.pi))) * u =
        2 * Real.pi * t * u + κ * t * u * v := by field_simp
    have em : 2 * Real.pi * ((t : ℝ) * (1 - κ * v / (2 * Real.pi))) * u =
        2 * Real.pi * t * u - κ * t * u * v := by field_simp
    simp only [F]
    rw [ep, em, Real.cos_add, Real.cos_sub]
    ring
  rw [h1, h2]
  exact integral_congr_ae (Eventually.of_forall h3)

include hΦc ha hab hG heven in
/-- **Uniform decay of `J_K`**: for `|κ| ≤ π`, `|J_K(t)| ≤ 4C_J ∫|H₀| / (1 + t²)`. -/
theorem JKj_decay (hΦ : ContDiff ℝ ∞ Φ) (hΦs : ∀ y, Φ y ≠ 0 → a ≤ y ∧ y ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ κ : ℝ, |κ| ≤ Real.pi → ∀ t : ℤ, |JKj d Φ H0 a b κ t| ≤ C / (1 + (t : ℝ) ^ 2) := by
  obtain ⟨CJ, hCJ, hJ⟩ := Jphij_decay d ha hΦs hΦ
  set IH := ∫ v, |H0 v|
  have hIH : 0 ≤ IH := integral_nonneg (fun _ => abs_nonneg _)
  refine ⟨IH * (4 * CJ), by positivity, fun κ hκ t => ?_⟩
  have hb : ∀ s : ℝ, |s| ≤ 1 / 2 → |J1j d Φ a b ((t : ℝ) * (1 + s))| ≤ 4 * CJ / (1 + (t : ℝ) ^ 2) := by
    intro s hs
    rw [← Jphij_eq_J1j d ha hab hΦs]
    refine (hJ _).trans ?_
    have h1 : 1 / 4 ≤ (1 + s) ^ 2 := by
      have := abs_le.mp hs; nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (t : ℝ) ^ 2 / 4 ≤ ((t : ℝ) * (1 + s)) ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg (t : ℝ)]
    nlinarith [sq_nonneg (t : ℝ)]
  have hpi := Real.pi_pos
  rw [JKj_eq_avg d hΦc ha hab hG heven κ t]
  have hg : Integrable (fun v => |H0 v| * (4 * CJ / (1 + (t : ℝ) ^ 2))) :=
    (integrable_bump hG).abs.mul_const _
  have := norm_integral_le_of_norm_le (f := fun v => H0 v * ((J1j d Φ a b ((t : ℝ) * (1 + κ * v / (2 * Real.pi))) +
      J1j d Φ a b ((t : ℝ) * (1 - κ * v / (2 * Real.pi)))) / 2)) hg (Eventually.of_forall (fun v => ?_))
  · rw [Real.norm_eq_abs, integral_mul_const] at this
    refine this.trans (le_of_eq ?_); simp only [IH]; ring
  · rw [Real.norm_eq_abs, abs_mul]
    by_cases hv : H0 v = 0
    · rw [hv, abs_zero, zero_mul, zero_mul]
    have hv1 := hG.2 v hv
    have hs : |κ * v / (2 * Real.pi)| ≤ 1 / 2 := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
        div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg κ, abs_nonneg v]
    have hs' : |-(κ * v / (2 * Real.pi))| ≤ 1 / 2 := by rwa [abs_neg]
    have b1 := hb _ hs
    have b2 := hb _ hs'
    rw [← sub_eq_add_neg] at b2
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := abs_add_le (J1j d Φ a b ((t : ℝ) * (1 + κ * v / (2 * Real.pi))))
      (J1j d Φ a b ((t : ℝ) * (1 - κ * v / (2 * Real.pi))))
    linarith

end JKside


/-! ## Series over `ℤ` and the parameters -/

lemma J0j_eq_Jphij (d : ℕ) {Φ : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hΦs : ∀ y, Φ y ≠ 0 → a ≤ y ∧ y ≤ b) : J0j d Φ a b = Jphij d Φ 0 := by
  rw [Jphij_eq_J1j d ha hab hΦs, J0j, J1j]; simp

/-! ## Theorem A -/

set_option maxHeartbeats 8000000 in
/-- **Theorem A** (conditional): assuming `TraceFormulaPj` (Lemma 6), `ClassNumberFormula`,
`DimFormula`, `TruncationGRH` ([Sq, Lemma 4]) and `PrimeSumsGRH` ([Sq, Lemma 5]), for `Φ` smooth with
compact support in `(0, ∞)` and `J(0) ≠ 0`, an even bump `H₀` with `Ĥ₀(0) ≠ 0`, and `1 − 1/(3d) < θ < 1`,
`M₃(K) → Λ₃ = (2ζ(2))⁻¹ Σ_{t∈ℤ} f₃(t) J(t)/J(0)` as `K → ∞`. -/
theorem theoremAj {d : ℕ} (hd : Odd d) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hΦs : ∀ y, Φ y ≠ 0 → a ≤ y ∧ y ≤ b) (hJ0 : Jphij d Φ 0 ≠ 0)
    {H0 : ℝ → ℝ} (hG : IsBump H0) (heven : ∀ v, H0 (-v) = H0 v) (hI0 : ∫ v, H0 v ≠ 0)
    (θ : ℝ) (hθ1 : 1 - 1 / (3 * (d : ℝ)) < θ) (hθ2 : θ < 1) (dimS : ℕ → ℝ) (hdim : DimFormula dimS)
    (Tr : ℕ → ℕ → ℝ) (Hc : ℕ → ℝ) (Lv : ℤ → ℝ) (hTF : TraceFormulaPj d Tr Hc)
    (hCN : ClassNumberFormula Hc Lv) (hTG : TruncationGRH Lv) (hyp : PrimeSumsGRH) :
    Tendsto (fun K : ℕ => (Md d Φ H0 θ dimS Tr b K : ℂ)) atTop
      (𝓝 ((3 / Real.pi ^ 2 : ℂ) * ∑' t : ℤ, fj d t * (Jphij d Φ t : ℂ) / (Jphij d Φ 0 : ℂ))) := by
  have hJz : J0j d Φ a b ≠ 0 := by rwa [J0j_eq_Jphij d ha hab hΦs]
  obtain ⟨ε₀, hε₀, hfin⟩ := theoremA_finiteKj hd hΦ ha hab hΦs hJz hG heven hI0 θ hθ1 hθ2 dimS hdim
    Tr Hc Lv hTF hCN hTG hyp
  set ε := ε₀ / 2
  have hε : 0 < ε := by positivity
  have hlim := hfin ε hε (by simp only [ε]; linarith)
  have hΦc := hΦ.continuous
  set J : ℤ → ℝ := fun t => Jphij d Φ t
  set I0 : ℝ := ∫ v, H0 v
  set c : ℝ := 3 / (Real.pi ^ 2 * I0)
  set Jz : ℝ := J0j d Φ a b
  have hJzE : Jz = Jphij d Φ 0 := J0j_eq_Jphij d ha hab hΦs
  have hJzc : (Jz : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hJz
  set T : ℕ → ℕ := Tk θ ε
  set κ : ℕ → ℝ := κK θ
  set S : ℕ → ℂ := fun K => (c : ℂ) * ∑ t ∈ Icc (-(T K : ℤ)) (T K),
    fj d t * (JKj d Φ H0 a b (κ K) t : ℂ) / (Jz : ℂ)
  -- the main part `A_K`
  have hsumJ : Summable (fun t : ℤ => ‖fj d t * (J t : ℂ) / (Jz : ℂ)‖) := by
    have hs := summable_norm_int (𝓕 (psijS d hΦ ha hΦs))
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun t => ?_) (hs.mul_left (Cj d / |Jz|))
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      fourier_psijS, Complex.norm_real, Real.norm_eq_abs]
    have := norm_fj_le d hd t
    rw [div_le_iff₀ (abs_pos.mpr hJz)]
    calc ‖fj d t‖ * |J t| ≤ Cj d * |Jphij d Φ t| := mul_le_mul this le_rfl (abs_nonneg _)
          (le_trans (norm_nonneg _) this)
      _ = Cj d / |Jz| * |Jphij d Φ t| * |Jz| := by field_simp
  have hA : Tendsto (fun K => (3 / Real.pi ^ 2 : ℂ) * ∑ t ∈ Icc (-(T K : ℤ)) (T K),
      fj d t * (J t : ℂ) / (Jz : ℂ)) atTop
      (𝓝 ((3 / Real.pi ^ 2 : ℂ) * ∑' t : ℤ, fj d t * (Jphij d Φ t : ℂ) / (Jphij d Φ 0 : ℂ))) := by
    have h := (tendsto_sum_Icc (hsumJ.of_norm.hasSum)).comp (Tk_tendsto θ ε (by linarith))
    have e : (∑' t : ℤ, fj d t * (Jphij d Φ t : ℂ) / (Jphij d Φ 0 : ℂ)) =
        ∑' t : ℤ, fj d t * (J t : ℂ) / (Jz : ℂ) := by rw [hJzE]
    rw [e]
    exact h.const_mul _
  -- the error part `B_K`
  obtain ⟨CK, hCK, hdec⟩ := JKj_decay d hΦc ha hab hG heven hΦ hΦs
  obtain ⟨CJ, hCJ, hJdec⟩ := Jphij_decay d ha hΦs hΦ
  set IH : ℝ := ∫ v, |H0 v|
  have hIH : 0 ≤ IH := integral_nonneg (fun _ => abs_nonneg _)
  set Ja : ℝ := ∫ y in a..b, |Φ y| * y ^ (-(1 - 1 / (d : ℝ)))
  have hJa : 0 ≤ Ja := by
    apply intervalIntegral.integral_nonneg hab (fun y hy => ?_)
    exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (lt_of_lt_of_le ha hy.1).le _)
  set Dκ : ℝ := a ^ (-(1 / 2 : ℝ)) * IH * Ja
  have hDκ : 0 ≤ Dκ := by have := Real.rpow_nonneg ha.le (-(1 / 2 : ℝ)); positivity
  have hC0 : 0 ≤ Cj d := le_trans (norm_nonneg _) (norm_fj_le d hd 0)
  set G : ℤ → ℝ := fun t => Cj d * ((CK + |I0| * CJ) * (1 / (1 + (t : ℝ) ^ 2)))
  have hG0 : ∀ t, 0 ≤ G t := fun t => by simp only [G]; positivity
  have hGs : Summable G := (summable_inv_one_add_sq.mul_left _).mul_left _
  set h : ℕ → ℤ → ℝ := fun K t => ‖fj d t‖ * |JKj d Φ H0 a b (κ K) t - I0 * J t|
  have hh_near : ∀ K t, h K t ≤ Cj d * (Dκ * |κ K| * |(t : ℝ)|) := by
    intro K t
    have := JKj_sub_le d hΦc ha hab hG heven (κ K) t
    rw [← Jphij_eq_J1j d ha hab hΦs] at this
    exact mul_le_mul (norm_fj_le d hd t) (this.trans (le_of_eq (by simp only [Dκ]; ring)))
      (abs_nonneg _) hC0
  have hh_far : ∀ K, |κ K| ≤ Real.pi → ∀ t, h K t ≤ G t := by
    intro K hκ t
    have h1 := hdec (κ K) hκ t
    have h2 := hJdec t
    have : |JKj d Φ H0 a b (κ K) t - I0 * J t| ≤ (CK + |I0| * CJ) * (1 / (1 + (t : ℝ) ^ 2)) := by
      calc _ ≤ |JKj d Φ H0 a b (κ K) t| + |I0| * |J t| := by
            rw [← abs_mul]; exact abs_sub _ _
        _ ≤ CK / (1 + (t : ℝ) ^ 2) + |I0| * (CJ / (1 + (t : ℝ) ^ 2)) :=
            add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
        _ = _ := by ring
    exact mul_le_mul (norm_fj_le d hd t) this (abs_nonneg _) hC0
  have hsumh : Tendsto (fun K => ∑ t ∈ Icc (-(T K : ℤ)) (T K), h K t) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    have htail := (tendsto_sum_Icc hGs.hasSum)
    rw [Metric.tendsto_nhds] at htail
    obtain ⟨R, hR⟩ := (htail (η / 2) (by positivity)).exists
    have hκ0 := κK_tendsto θ hθ2
    have ev1 := hκ0.eventually (ge_mem_nhds (Real.pi_pos))
    have ev2 := hκ0.eventually (ge_mem_nhds (show (0 : ℝ) < η / 4 / ((2 * R + 1) * (Cj d * Dκ * R + 1)) by
      positivity))
    filter_upwards [ev1, ev2, (Tk_tendsto θ ε (by linarith)).eventually_ge_atTop R] with K hK1 hK2 hK3
    have hsub : Icc (-(R : ℤ)) R ⊆ Icc (-(T K : ℤ)) (T K) :=
      Icc_subset_Icc (by simp only [T]; omega) (by simp only [T]; omega)
    have hnn : 0 ≤ ∑ t ∈ Icc (-(T K : ℤ)) (T K), h K t :=
      Finset.sum_nonneg (fun t _ => by positivity)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn, ← Finset.sum_sdiff hsub]
    -- near part
    have hnear : ∑ t ∈ Icc (-(R : ℤ)) R, h K t ≤ η / 4 := by
      calc ∑ t ∈ Icc (-(R : ℤ)) R, h K t ≤ ∑ _t ∈ Icc (-(R : ℤ)) R, Cj d * (Dκ * |κ K| * R) := by
            refine Finset.sum_le_sum (fun t ht => (hh_near K t).trans ?_)
            have : |(t : ℝ)| ≤ R := by
              rw [← Int.cast_abs]; exact_mod_cast abs_le.mpr (Finset.mem_Icc.mp ht)
            gcongr
        _ = (2 * R + 1) * (Cj d * Dκ * R) * |κ K| := by
            rw [Finset.sum_const, nsmul_eq_mul, card_Icc_T]; ring
        _ ≤ (2 * R + 1) * (Cj d * Dκ * R + 1) * |κ K| := by gcongr; linarith
        _ ≤ (2 * R + 1) * (Cj d * Dκ * R + 1) * (η / 4 / ((2 * R + 1) * (Cj d * Dκ * R + 1))) :=
            mul_le_mul_of_nonneg_left hK2 (by positivity)
        _ = η / 4 := by field_simp
    -- far part
    have hfar : ∑ t ∈ Icc (-(T K : ℤ)) (T K) \ Icc (-(R : ℤ)) R, h K t < η / 2 := by
      have hR' := hR
      rw [Real.dist_eq, abs_lt] at hR'
      calc ∑ t ∈ Icc (-(T K : ℤ)) (T K) \ Icc (-(R : ℤ)) R, h K t
          ≤ ∑ t ∈ Icc (-(T K : ℤ)) (T K) \ Icc (-(R : ℤ)) R, G t :=
            Finset.sum_le_sum (fun t _ => hh_far K hK1 t)
        _ = ∑ t ∈ Icc (-(T K : ℤ)) (T K), G t - ∑ t ∈ Icc (-(R : ℤ)) R, G t := by
            rw [← Finset.sum_sdiff hsub]; ring
        _ ≤ ∑' t, G t - ∑ t ∈ Icc (-(R : ℤ)) R, G t := by
            gcongr; exact hGs.sum_le_tsum _ (fun t _ => hG0 t)
        _ < η / 2 := by linarith [hR'.1]
    linarith
  have hB : Tendsto (fun K => S K - (3 / Real.pi ^ 2 : ℂ) * ∑ t ∈ Icc (-(T K : ℤ)) (T K),
      fj d t * (J t : ℂ) / (Jz : ℂ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun K => ?_) ((hsumh.const_mul (|c| / |Jz|)).trans (by rw [mul_zero]))
    have hcI : (c : ℂ) * (I0 : ℂ) = (3 / Real.pi ^ 2 : ℂ) := by
      have : (I0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hI0
      simp only [c]; push_cast; field_simp
    have e : S K - (3 / Real.pi ^ 2 : ℂ) * ∑ t ∈ Icc (-(T K : ℤ)) (T K), fj d t * (J t : ℂ) / (Jz : ℂ) =
        (c : ℂ) / (Jz : ℂ) * ∑ t ∈ Icc (-(T K : ℤ)) (T K),
          fj d t * ((JKj d Φ H0 a b (κ K) t - I0 * J t : ℝ) : ℂ) := by
      simp only [S]
      rw [← hcI, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      push_cast; field_simp
    rw [e, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  -- assemble
  have hS : Tendsto S atTop (𝓝 ((3 / Real.pi ^ 2 : ℂ) * ∑' t : ℤ, fj d t * (Jphij d Φ t : ℂ) / (Jphij d Φ 0 : ℂ))) := by
    have := hB.add hA
    rw [zero_add] at this
    exact this.congr (fun K => by ring)
  have hdiff : Tendsto (fun K => (Md d Φ H0 θ dimS Tr b K : ℂ) - S K) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hlim
  have := hdiff.add hS
  rw [zero_add] at this
  exact this.congr (fun K => by ring)

/-- **Theorem A with Theorem B**: the limit is the sum of the point masses,
`M₃(K) → J(0)⁻¹ Σ_c Σ_{(m,c)=1} T₃(c; m) c^{−1/3} m^{−5/3} Φ(c²/m²)`. -/
theorem theoremA_massesj {d : ℕ} (hd : Odd d) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hΦs : ∀ y, Φ y ≠ 0 → a ≤ y ∧ y ≤ b) (hJ0 : Jphij d Φ 0 ≠ 0)
    {H0 : ℝ → ℝ} (hG : IsBump H0) (heven : ∀ v, H0 (-v) = H0 v) (hI0 : ∫ v, H0 v ≠ 0)
    (θ : ℝ) (hθ1 : 1 - 1 / (3 * (d : ℝ)) < θ) (hθ2 : θ < 1) (dimS : ℕ → ℝ) (hdim : DimFormula dimS)
    (Tr : ℕ → ℕ → ℝ) (Hc : ℕ → ℝ) (Lv : ℤ → ℝ) (hTF : TraceFormulaPj d Tr Hc)
    (hCN : ClassNumberFormula Hc Lv) (hTG : TruncationGRH Lv) (hyp : PrimeSumsGRH) :
    Tendsto (fun K : ℕ => (Md d Φ H0 θ dimS Tr b K : ℂ)) atTop
      (𝓝 ((∑' c : ℕ, ∑' m : ℕ, massj d Φ c m) / (Jphij d Φ 0 : ℂ))) := by
  have hA := theoremAj hd hΦ ha hab hΦs hJ0 hG heven hI0 θ hθ1 hθ2 dimS hdim Tr Hc Lv hTF hCN hTG hyp
  have hB := (theoremBj hd Φ hΦ ha hΦs).2
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hJc : (Jphij d Φ 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hJ0
  convert hA using 2
  rw [hB.tsum_eq, tsum_div_const]
  field_simp
  ring

end OddMurmurations
