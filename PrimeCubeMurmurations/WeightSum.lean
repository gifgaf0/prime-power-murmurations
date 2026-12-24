import PrimeCubeMurmurations.TheoremB
import PrimeCubeMurmurations.ImportsF

/-!
# The weight sum ([Sq, Lemma 2]), by Poisson summation over `k`

For a smooth `G` supported in `[−1, 1]` put `Ĝ(η) = ∫ G(v) e^{iηv} dv` (`Gh`). For `q ≥ 1`, `r, K ∈ ℤ`,
`σ > 0` and `φ ∈ ℝ`, Poisson summation gives (`poisson_AP`)
`Σ_{n ∈ ℤ} G((qn + r − K)/σ) e^{iφ(qn + r)} = (σ/q) Σ_{ℓ ∈ ℤ} e^{iφK} e^{2πiℓ(r−K)/q} Ĝ(σ(φ − 2πℓ/q))`,
and for `|φ| ≤ π/q` every term `ℓ ≠ 0` is `O(σ^{−k})` because `Ĝ` is Schwartz (`poisson_AP_main`):
`|Σ_n … − (σ/q) e^{iφK} Ĝ(σφ)| ≤ 6 (σ/q) S_k(G) (2q)^k σ^{−k}` with `S_k` a Schwartz seminorm of `Ĝ`.

Consequences, for even `G`:
* `weight_sum_cos`: `|Σ_n G((2n − K)/σ) cos((2n − 1)φ) − (σ/2) cos((K − 1)φ) Ĝ(σφ)| ≤ E σ^{1−k}`
  for `|φ| ≤ π/2` (the weight sum of [Sq, Lemma 2], combined with `U_{k−2}` below);
* `sum_h_moments`: `Σ_n G((2n−K)/σ) = (σ/2)Ĝ(0) + O(σ^{1−k})`, `Σ_n ((2n−K)/σ) G((2n−K)/σ) = O(σ^{1−k})`,
  and the sums over `n` in residue classes mod 6, which give `D_K` in `PerPrime.lean`.
-/

open scoped SchwartzMap FourierTransform ContDiff
open MeasureTheory

namespace CubeMurmurations

set_option linter.unusedSectionVars false

/-- A bump: smooth, supported in `[−1, 1]`. -/
def IsBump (G : ℝ → ℝ) : Prop := ContDiff ℝ ∞ G ∧ ∀ v, G v ≠ 0 → |v| ≤ 1

/-- `Ĝ(η) = ∫ G(v) e^{iηv} dv`. -/
noncomputable def Gh (G : ℝ → ℝ) (η : ℝ) : ℂ := ∫ v, (G v : ℂ) * Complex.exp (↑(η * v) * Complex.I)

section Bump

variable {G : ℝ → ℝ} (hG : IsBump G)
include hG

lemma bump_compact : HasCompactSupport (fun v => (G v : ℂ)) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -1) (b := 1)) (fun v hv => ?_)
  by_contra h
  apply hv
  have := hG.2 v (by simpa using h)
  exact ⟨by linarith [neg_abs_le v], by linarith [le_abs_self v]⟩

/-- `G` as a Schwartz function. -/
noncomputable def GS : 𝓢(ℝ, ℂ) :=
  (bump_compact hG).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hG.1)

lemma GS_apply (v : ℝ) : GS hG v = (G v : ℂ) := rfl

lemma Gh_eq_fourier (η : ℝ) : Gh G η = 𝓕 (GS hG) (-η / (2 * Real.pi)) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul, Gh]
  congr 1
  funext v
  rw [smul_eq_mul, mul_comm, GS_apply]
  congr 3
  field_simp

/-- The Schwartz seminorm that controls the decay of `Ĝ`. -/
noncomputable def SG (k : ℕ) : ℝ := SchwartzMap.seminorm ℝ k 0 (𝓕 (GS hG))

lemma SG_nonneg (k : ℕ) : 0 ≤ SG hG k := apply_nonneg _ _

/-- **Decay of `Ĝ`**: `|Ĝ(η)| ≤ S_k (2π)^k |η|^{−k}`. -/
lemma norm_Gh_le (k : ℕ) (η : ℝ) (hη : η ≠ 0) :
    ‖Gh G η‖ ≤ SG hG k * (2 * Real.pi) ^ k / |η| ^ k := by
  have h := SchwartzMap.norm_pow_mul_le_seminorm ℝ (𝓕 (GS hG)) k (-η / (2 * Real.pi))
  rw [← Gh_eq_fourier hG] at h
  have hpi : 0 < 2 * Real.pi := by positivity
  have hn : ‖-η / (2 * Real.pi)‖ = |η| / (2 * Real.pi) := by
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hpi]
  rw [hn, div_pow] at h
  have hpos : 0 < |η| ^ k := pow_pos (abs_pos.mpr hη) k
  rw [le_div_iff₀ hpos]
  have e : |η| ^ k / (2 * Real.pi) ^ k * ‖Gh G η‖ * (2 * Real.pi) ^ k = ‖Gh G η‖ * |η| ^ k := by
    field_simp
  have h2 := mul_le_mul_of_nonneg_right h (pow_pos hpi k).le
  rw [e] at h2
  exact h2

end Bump

/-- `Σ_{ℓ ≠ 0} |ℓ|^{−k} ≤ 6` for `k ≥ 2`. -/
lemma tsum_int_inv_pow_le (k : ℕ) (hk : 2 ≤ k) :
    Summable (fun ℓ : ℤ => if ℓ = 0 then (0 : ℝ) else ((|(ℓ : ℝ)|) ^ k)⁻¹) ∧
      ∑' ℓ : ℤ, (if ℓ = 0 then (0 : ℝ) else ((|(ℓ : ℝ)|) ^ k)⁻¹) ≤ 6 := by
  set f : ℤ → ℝ := fun ℓ => if ℓ = 0 then (0 : ℝ) else ((|(ℓ : ℝ)|) ^ k)⁻¹
  have hb : ∀ ℓ : ℤ, f ℓ ≤ |(ℓ : ℝ)| ^ (-(2 : ℝ)) := by
    intro ℓ
    simp only [f]
    split_ifs with h
    · positivity
    · have h1 : (1 : ℝ) ≤ |(ℓ : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
      rw [Real.rpow_neg (abs_nonneg _), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 hk)
  have hf0 : ∀ ℓ, 0 ≤ f ℓ := fun ℓ => by simp only [f]; split_ifs <;> positivity
  have hs2 := Real.summable_abs_int_rpow (b := 2) (by norm_num)
  have hs : Summable f := Summable.of_nonneg_of_le hf0 hb hs2
  refine ⟨hs, ?_⟩
  have hpos : Summable (fun n : ℕ => f n) := hs.comp_injective Nat.cast_injective
  have hneg : Summable (fun n : ℕ => f (-(n + 1))) :=
    hs.comp_injective (fun a b h => by simpa using h)
  rw [tsum_of_nat_of_neg_add_one hpos hneg]
  have hz : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) := hasSum_zeta_two
  have hpi : Real.pi ^ 2 / 6 ≤ 3 := by nlinarith [Real.pi_le_four, Real.pi_pos]
  have b1 : ∀ n : ℕ, f n ≤ 1 / (n : ℝ) ^ 2 := by
    intro n
    simp only [f]
    split_ifs with h
    · positivity
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast h)
      rw [one_div]
      apply inv_anti₀ (by positivity)
      rw [Int.cast_natCast, Nat.abs_cast]; exact pow_le_pow_right₀ hn1 hk
  have b2 : ∀ n : ℕ, f (-(n + 1)) ≤ 1 / (((n + 1 : ℕ) : ℝ)) ^ 2 := by
    intro n
    simp only [f]
    rw [if_neg (by omega), one_div]
    apply inv_anti₀ (by positivity)
    push_cast
    rw [abs_neg, abs_of_pos (by positivity)]
    exact pow_le_pow_right₀ (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]) hk
  have hz1 : ∑' n : ℕ, f n ≤ 3 :=
    (hpos.tsum_le_tsum b1 hz.summable).trans (by rw [hz.tsum_eq]; exact hpi)
  have hz2' : HasSum (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ)) ^ 2) (Real.pi ^ 2 / 6 - 0) := by
    have := (hasSum_nat_add_iff' 1).mpr hz
    simpa using this
  have hz2 : ∑' n : ℕ, f (-(n + 1)) ≤ 3 :=
    (hneg.tsum_le_tsum b2 hz2'.summable).trans (by rw [hz2'.tsum_eq]; linarith)
  linarith

/-! ## The summand on an arithmetic progression -/

section AP

variable {G : ℝ → ℝ} (hG : IsBump G) (q : ℕ) (hq : 0 < q) (r K : ℤ) (σ : ℝ) (hσ : 0 < σ) (φ : ℝ)
include hG hq hσ

/-- `x ↦ G((qx + r − K)/σ) e^{iφ(qx + r)}`. -/
noncomputable def apFun (x : ℝ) : ℂ :=
  (G ((q * x + r - K) / σ) : ℂ) * Complex.exp (↑(φ * (q * x + r)) * Complex.I)

lemma apFun_contDiff : ContDiff ℝ ∞ (apFun (G := G) q r K σ φ) := by
  unfold apFun
  refine ContDiff.mul ?_ ?_
  · exact Complex.ofRealCLM.contDiff.comp (hG.1.comp (by fun_prop))
  · exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
      (show ContDiff ℝ ∞ (fun x : ℝ => φ * (q * x + r)) by fun_prop)).mul contDiff_const)

lemma apFun_compact : HasCompactSupport (apFun (G := G) q r K σ φ) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  refine HasCompactSupport.intro (isCompact_Icc (a := (K - r - σ) / q) (b := (K - r + σ) / q))
    (fun x hx => ?_)
  unfold apFun
  have : G ((q * x + r - K) / σ) = 0 := by
    by_contra h
    apply hx
    have h1 := hG.2 _ h
    rw [abs_le, le_div_iff₀ hσ, div_le_iff₀ hσ] at h1
    constructor
    · rw [div_le_iff₀ hq']; linarith
    · rw [le_div_iff₀ hq']; linarith
  simp [this]

/-- The Schwartz function `apFun`. -/
noncomputable def apS : 𝓢(ℝ, ℂ) :=
  (apFun_compact hG q hq r K σ hσ φ).toSchwartzMap (apFun_contDiff hG q hq r K σ hσ φ)

lemma apS_apply (x : ℝ) : apS hG q hq r K σ hσ φ x = apFun (G := G) q r K σ φ x := rfl

/-- **The Fourier transform of the summand**:
`𝓕f(ℓ) = (σ/q) e^{iφK} e^{2πiℓ(r−K)/q} Ĝ(σ(φ − 2πℓ/q))`. -/
lemma fourier_apS (ℓ : ℝ) :
    𝓕 (apS hG q hq r K σ hσ φ) ℓ =
      (σ / q : ℝ) * (Complex.exp (↑(φ * K) * Complex.I) *
        Complex.exp (↑(2 * Real.pi * ℓ * (r - K) / q) * Complex.I)) *
        Gh G (σ * (φ - 2 * Real.pi * ℓ / q)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  set F : ℝ → ℂ := fun u => (G u : ℂ) * Complex.exp (↑(φ * (σ * u + K)) * Complex.I) *
    Complex.exp (↑(-2 * Real.pi * ℓ * (σ * u + K - r) / q) * Complex.I)
  have hpt : ∀ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * ℓ) * Complex.I) • apS hG q hq r K σ hσ φ x =
      F ((q / σ) * (x + (r - K) / q)) := by
    intro x
    rw [apS_apply, apFun, smul_eq_mul]
    have e1 : (q / σ) * (x + (r - K) / q) = (q * x + r - K) / σ := by field_simp; ring
    have e2 : σ * ((q * x + r - K) / σ) + K = q * x + r := by field_simp; ring
    have e3 : σ * ((q * x + r - K) / σ) + K - r = q * x := by field_simp; ring
    simp only [F, e1, e2]
    rw [show (-2 * Real.pi * ℓ * (q * x + r - r) / (q : ℝ)) = -2 * Real.pi * x * ℓ by
      field_simp; ring]
    ring
  simp_rw [hpt]
  rw [integral_add_right_eq_self (fun y => F ((q / σ) * y)) ((r - K) / q),
    Measure.integral_comp_mul_left F (q / σ)]
  have habs : |(q / σ)⁻¹| = σ / q := by rw [inv_div, abs_of_pos (by positivity)]
  rw [habs]
  have hF : ∀ u, F u = (Complex.exp (↑(φ * K) * Complex.I) *
      Complex.exp (↑(2 * Real.pi * ℓ * (r - K) / q) * Complex.I)) *
      ((G u : ℂ) * Complex.exp (↑(σ * (φ - 2 * Real.pi * ℓ / q) * u) * Complex.I)) := by
    intro u
    simp only [F]
    have key : Complex.exp (↑(φ * (σ * u + K)) * Complex.I) *
        Complex.exp (↑(-2 * Real.pi * ℓ * (σ * u + K - r) / q) * Complex.I) =
        Complex.exp (↑(φ * K) * Complex.I) *
          Complex.exp (↑(2 * Real.pi * ℓ * (r - K) / q) * Complex.I) *
          Complex.exp (↑(σ * (φ - 2 * Real.pi * ℓ / q) * u) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      field_simp
      ring
    rw [mul_assoc, key]
    ring
  simp_rw [hF]
  rw [integral_const_mul, Gh, Complex.real_smul]
  ring

/-- **Poisson summation on the progression `qn + r`.** -/
lemma poisson_AP :
    ∑' n : ℤ, apFun (G := G) q r K σ φ n = ∑' ℓ : ℤ, 𝓕 (apS hG q hq r K σ hσ φ) ℓ := by
  have h := SchwartzMap.tsum_eq_tsum_fourier (apS hG q hq r K σ hσ φ) 0
  simp only [zero_add, fourier_eval_zero, mul_one] at h
  simpa [apS_apply] using h

lemma summable_apFun : Summable (fun n : ℤ => apFun (G := G) q r K σ φ n) := by
  have := summable_norm_int (apS hG q hq r K σ hσ φ)
  exact (this.of_norm).congr (fun n => by rw [apS_apply])

/-- **The main term and the tail**: for `|φ| ≤ π/q` and `k ≥ 2`,
`|Σ_n G((qn+r−K)/σ) e^{iφ(qn+r)} − (σ/q) e^{iφK} Ĝ(σφ)| ≤ 6 (σ/q) S_k (2q)^k σ^{−k}`. -/
theorem poisson_AP_main (hφ : |φ| ≤ Real.pi / q) (k : ℕ) (hk : 2 ≤ k) :
    ‖∑' n : ℤ, apFun (G := G) q r K σ φ n -
        (σ / q : ℝ) * Complex.exp (↑(φ * K) * Complex.I) * Gh G (σ * φ)‖ ≤
      6 * (σ / q) * SG hG k * (2 * q) ^ k / σ ^ k := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  set F := fun ℓ : ℤ => 𝓕 (apS hG q hq r K σ hσ φ) ℓ
  have hFs : Summable F := (summable_norm_int (𝓕 (apS hG q hq r K σ hσ φ))).of_norm
  have h0 : F 0 = (σ / q : ℝ) * Complex.exp (↑(φ * K) * Complex.I) * Gh G (σ * φ) := by
    simp only [F]
    rw [fourier_apS hG q hq r K σ hσ φ]
    simp
  rw [poisson_AP hG q hq r K σ hσ φ, hFs.tsum_eq_add_tsum_ite 0, h0, add_sub_cancel_left]
  set B : ℝ := (σ / q) * SG hG k * (2 * q) ^ k / σ ^ k
  have hbound : ∀ ℓ : ℤ, ‖if ℓ = 0 then (0 : ℂ) else F ℓ‖ ≤
      B * (if ℓ = 0 then (0 : ℝ) else ((|(ℓ : ℝ)|) ^ k)⁻¹) := by
    intro ℓ
    split_ifs with h
    · simp
    · simp only [F]
      rw [fourier_apS hG q hq r K σ hσ φ, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
        Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      simp only [one_mul, mul_one]
      have hl : (1 : ℝ) ≤ |(ℓ : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
      have hdist : Real.pi * |(ℓ : ℝ)| / q ≤ |φ - 2 * Real.pi * ℓ / q| := by
        have h1 : |2 * Real.pi * ℓ / q| = 2 * Real.pi * |(ℓ : ℝ)| / q := by
          rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
            abs_of_pos hq']
        have h2 := abs_sub_abs_le_abs_sub (2 * Real.pi * ℓ / q) φ
        rw [abs_sub_comm] at h2
        have : Real.pi / q ≤ Real.pi * |(ℓ : ℝ)| / q := by
          apply div_le_div_of_nonneg_right _ hq'.le; nlinarith [Real.pi_pos]
        rw [h1] at h2
        have e : 2 * Real.pi * |(ℓ : ℝ)| / q - Real.pi / q = Real.pi * |(ℓ : ℝ)| / q +
          (Real.pi * |(ℓ : ℝ)| / q - Real.pi / q) := by ring
        linarith
      have hη : σ * (φ - 2 * Real.pi * ℓ / q) ≠ 0 := by
        apply mul_ne_zero hσ.ne'
        intro h0; rw [h0, abs_zero] at hdist
        have : 0 < Real.pi * |(ℓ : ℝ)| / q := by positivity
        linarith
      have hGb := norm_Gh_le hG k _ hη
      have habs : σ * (Real.pi * |(ℓ : ℝ)| / q) ≤ |σ * (φ - 2 * Real.pi * ℓ / q)| := by
        rw [abs_mul, abs_of_pos hσ]; exact mul_le_mul_of_nonneg_left hdist hσ.le
      calc σ / q * ‖Gh G (σ * (φ - 2 * Real.pi * ℓ / q))‖
          ≤ σ / q * (SG hG k * (2 * Real.pi) ^ k / |σ * (φ - 2 * Real.pi * ℓ / q)| ^ k) :=
            mul_le_mul_of_nonneg_left hGb (by positivity)
        _ ≤ σ / q * (SG hG k * (2 * Real.pi) ^ k / (σ * (Real.pi * |(ℓ : ℝ)| / q)) ^ k) := by
            gcongr
            exact mul_nonneg (SG_nonneg hG k) (by positivity)
        _ = B * ((|(ℓ : ℝ)|) ^ k)⁻¹ := by
            simp only [B]
            have hqk : (q : ℝ) ^ k ≠ 0 := pow_ne_zero _ hq'.ne'
            rw [mul_pow, mul_pow, div_pow, mul_pow]
            field_simp
            rw [mul_pow]; ring
  obtain ⟨hs6, h6⟩ := tsum_int_inv_pow_le k hk
  have hB0 : 0 ≤ B := by have := SG_nonneg hG k; positivity
  have hsn : Summable (fun ℓ : ℤ => ‖if ℓ = 0 then (0 : ℂ) else F ℓ‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound (hs6.mul_left B)
  calc ‖∑' ℓ : ℤ, (if ℓ = 0 then (0 : ℂ) else F ℓ)‖
      ≤ ∑' ℓ : ℤ, ‖if ℓ = 0 then (0 : ℂ) else F ℓ‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' ℓ : ℤ, B * (if ℓ = 0 then (0 : ℝ) else ((|(ℓ : ℝ)|) ^ k)⁻¹) :=
        hsn.tsum_le_tsum hbound (hs6.mul_left B)
    _ = B * ∑' ℓ : ℤ, (if ℓ = 0 then (0 : ℝ) else ((|(ℓ : ℝ)|) ^ k)⁻¹) := tsum_mul_left
    _ ≤ B * 6 := mul_le_mul_of_nonneg_left h6 hB0
    _ = 6 * (σ / q) * SG hG k * (2 * q) ^ k / σ ^ k := by simp only [B]; ring

end AP

/-! ## Consequences -/

/-- `Ĝ` for real `G`, written with `cos`: `Ĥ(η) = ∫ G(v) cos(ηv) dv`. -/
noncomputable def Hr (G : ℝ → ℝ) (η : ℝ) : ℝ := ∫ v, G v * Real.cos (η * v)

section Even

variable {G : ℝ → ℝ} (hG : IsBump G)
include hG

lemma integrable_exp_mul (s : ℝ) :
    Integrable (fun v : ℝ => (G v : ℂ) * Complex.exp (↑(s * v) * Complex.I)) := by
  refine ((GS hG).integrable).norm.mono' ?_ (Filter.Eventually.of_forall (fun v => ?_))
  · exact (Continuous.mul (Complex.continuous_ofReal.comp hG.1.continuous)
      (by fun_prop)).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, GS_apply]

/-- For even `G`, `Ĝ` is real: `Ĝ(η) = Ĥ(η)`. -/
lemma Gh_eq_Hr (heven : ∀ v, G (-v) = G v) (η : ℝ) : Gh G η = (Hr G η : ℂ) := by
  have hsym : Gh G η = ∫ v, (G v : ℂ) * Complex.exp (↑(-η * v) * Complex.I) := by
    rw [Gh, ← integral_neg_eq_self]
    congr 1; funext v
    rw [heven]; congr 3; push_cast; ring
  have h2 : 2 * Gh G η = ∫ v, ((2 * (G v * Real.cos (η * v)) : ℝ) : ℂ) := by
    rw [two_mul]
    nth_rewrite 2 [hsym]
    rw [Gh, ← integral_add (integrable_exp_mul hG η) (integrable_exp_mul hG (-η))]
    congr 1; funext v
    rw [← mul_add]
    have e : ((-η * v : ℝ) : ℂ) = -((η * v : ℝ) : ℂ) := by push_cast; ring
    rw [e, show Complex.exp (↑(η * v) * Complex.I) + Complex.exp (-↑(η * v) * Complex.I) =
      2 * Complex.cos ↑(η * v) by rw [Complex.two_cos], ← Complex.ofReal_cos]
    push_cast; ring
  rw [integral_complex_ofReal, integral_const_mul] at h2
  rw [Hr]
  push_cast at h2 ⊢
  linear_combination h2 / 2

lemma Gh_zero_eq : Gh G 0 = ((∫ v, G v : ℝ) : ℂ) := by
  rw [Gh]; simp [integral_complex_ofReal]

/-- For odd `G`, `Ĝ(0) = 0`. -/
lemma Gh_zero_of_odd (hodd : ∀ v, G (-v) = -G v) : Gh G 0 = 0 := by
  rw [Gh_zero_eq hG]
  have h := integral_neg_eq_self G volume
  simp_rw [hodd, integral_neg] at h
  have : ∫ v, G v = 0 := by linarith
  rw [this]; simp

/-- The first moment `v G(v)` is again a bump. -/
lemma isBump_mul_id : IsBump (fun v => v * G v) :=
  ⟨contDiff_id.mul hG.1, fun v hv => hG.2 v (by intro h; apply hv; simp [h])⟩

end Even

section Sums

variable {G : ℝ → ℝ} (hG : IsBump G) (K : ℤ) (σ : ℝ) (hσ : 0 < σ) (k : ℕ) (hk : 2 ≤ k)
include hG hσ hk

/-- **The weight sum** ([Sq, Lemma 2], the oscillating part): for even `G` and `|φ| ≤ π/2`,
`|Σ_n G((2n − K)/σ) cos((2n − 1)φ) − (σ/2) cos((K − 1)φ) Ĥ(σφ)| ≤ 3 S_k 4^k σ^{1−k}`. -/
theorem weight_sum_cos (heven : ∀ v, G (-v) = G v) (φ : ℝ) (hφ : |φ| ≤ Real.pi / 2) :
    Summable (fun n : ℤ => G ((2 * n - K) / σ) * Real.cos ((2 * n - 1) * φ)) ∧
    |∑' n : ℤ, G ((2 * n - K) / σ) * Real.cos ((2 * n - 1) * φ) -
        σ / 2 * Real.cos ((K - 1) * φ) * Hr G (σ * φ)| ≤
      6 * (σ / 2) * SG hG k * 4 ^ k / σ ^ k := by
  have hmain := poisson_AP_main hG 2 (by norm_num) 0 K σ hσ φ (by simpa using hφ) k hk
  have hs := summable_apFun hG 2 (by norm_num) 0 K σ hσ φ
  set S := ∑' n : ℤ, apFun (G := G) 2 0 K σ φ n
  set e := Complex.exp (↑(-φ) * Complex.I)
  have hre : ∀ n : ℤ, (e * apFun (G := G) 2 0 K σ φ n).re =
      G ((2 * n - K) / σ) * Real.cos ((2 * n - 1) * φ) := by
    intro n
    simp only [e, apFun]
    rw [mul_comm, mul_assoc, ← Complex.exp_add]
    have : (↑(φ * ((2 : ℕ) * (n : ℝ) + ((0 : ℤ) : ℝ))) * Complex.I + ↑(-φ) * Complex.I) =
        ↑((2 * n - 1) * φ) * Complex.I := by push_cast; ring
    rw [this, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    push_cast; ring_nf
  have hsum : HasSum (fun n : ℤ => G ((2 * n - K) / σ) * Real.cos ((2 * n - 1) * φ)) (e * S).re := by
    have := Complex.hasSum_re (hs.hasSum.mul_left e)
    simpa only [hre] using this
  refine ⟨hsum.summable, ?_⟩
  rw [hsum.tsum_eq]
  have hM : (e * ((σ / (2 : ℕ) : ℝ) * Complex.exp (↑(φ * K) * Complex.I) * Gh G (σ * φ))).re =
      σ / 2 * Real.cos ((K - 1) * φ) * Hr G (σ * φ) := by
    rw [Gh_eq_Hr hG heven]
    simp only [e]
    have : e * ((σ / (2 : ℕ) : ℝ) * Complex.exp (↑(φ * K) * Complex.I) * (Hr G (σ * φ) : ℂ)) =
        ((σ / 2 * Hr G (σ * φ) : ℝ) : ℂ) * Complex.exp (↑((K - 1) * φ) * Complex.I) := by
      simp only [e]
      rw [show ((σ / (2 : ℕ) : ℝ) : ℂ) = ((σ / 2 : ℝ) : ℂ) by norm_num]
      have h2 : Complex.exp (↑(-φ) * Complex.I) * Complex.exp (↑(φ * K) * Complex.I) =
          Complex.exp (↑((K - 1) * φ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [← h2]; push_cast; ring
    simp only [e] at this
    rw [this, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    ring
  rw [← hM, ← Complex.sub_re, ← mul_sub]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine hmain.trans (le_of_eq ?_)
  norm_num

/-- **Sums of `G` over a progression**: `|Σ_n G((qn + r − K)/σ) − (σ/q) Ĝ(0)| ≤ 6 (σ/q) S_k (2q)^k σ^{−k}`. -/
theorem sum_AP_zero (q : ℕ) (hq : 0 < q) (r : ℤ) :
    Summable (fun n : ℤ => G ((q * n + r - K) / σ)) ∧
    |∑' n : ℤ, G ((q * n + r - K) / σ) - σ / q * ∫ v, G v| ≤
      6 * (σ / q) * SG hG k * (2 * q) ^ k / σ ^ k := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hmain := poisson_AP_main hG q hq r K σ hσ 0
    (by rw [abs_zero]; positivity) k hk
  have hs := summable_apFun hG q hq r K σ hσ 0
  have hap : ∀ n : ℤ, apFun (G := G) q r K σ 0 n = ((G ((q * n + r - K) / σ) : ℝ) : ℂ) := by
    intro n; simp [apFun]
  have hsum : HasSum (fun n : ℤ => G ((q * n + r - K) / σ)) (∑' n : ℤ, apFun (G := G) q r K σ 0 n).re := by
    have := Complex.hasSum_re hs.hasSum
    simpa only [hap, Complex.ofReal_re] using this
  refine ⟨hsum.summable, ?_⟩
  rw [hsum.tsum_eq]
  have hM : ((σ / q : ℝ) * Complex.exp (↑((0 : ℝ) * K) * Complex.I) * Gh G (σ * 0)).re =
      σ / q * ∫ v, G v := by
    rw [mul_zero, Gh_zero_eq hG]
    simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one]
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  rw [← hM, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans hmain

end Sums

end CubeMurmurations
