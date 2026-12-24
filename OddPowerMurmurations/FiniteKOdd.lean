import OddPowerMurmurations.PrimeAverageOdd
import PrimeCubeMurmurations.FiniteK

/-!
# The finite-`K` form of Theorem A at `p^d`, `d` odd

The cubes file `FiniteK` with `p³` replaced by `p^d`.
* `integral_gsubj_eq`, `integral_denj_eq`: after `y = x^d/N`, the integrals of the prime average are
  `(N^{1/d}/d) J_K(t)` and `(N^{1/d}/d) J(0)`, with
  `J_K(t) = ∫_a^b Φ(y) cos(2πt y^{−1/2}) Ĥ₀(κt y^{−1/2}) y^{−(1−1/d)} dy`, `κ = 2πσ/(K−1)`.
* Growth: `Y_c = (cN)^{1/d} ≍ K^{2/d}` and `D₀ = N^{1/d}/d ≍ K^{2/d}`.
* `theoremA_finiteKj`: for `1 − 1/(3d) < θ < 1`,
  `M_d(K) − (2ζ(2)Ĥ₀(0))⁻¹ Σ_{|t|≤T_K} f_d(t) J_K(t)/J(0) → 0`.
The power bookkeeping (`P`, `bo_*`, `isBigO_*`), `ratio_bound`, `NK_bounds`, `Tk` and `κK` are reused
from the cubes file.
-/

open scoped ContDiff Topology
open Finset MeasureTheory Filter Asymptotics CubeMurmurations

namespace OddMurmurations

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false

/-- `J_K(t) = ∫_a^b Φ(y) cos(2πt y^{−1/2}) Ĥ₀(κt y^{−1/2}) y^{−(1−1/d)} dy`. -/
noncomputable def JKj (d : ℕ) (Φ H0 : ℝ → ℝ) (a b κ : ℝ) (t : ℤ) : ℝ :=
  ∫ y in a..b, Φ y * Real.cos (2 * Real.pi * t * y ^ (-(1 / 2 : ℝ))) *
    Hr H0 (κ * t * y ^ (-(1 / 2 : ℝ))) * y ^ (-(1 - 1 / (d : ℝ)))

/-- `J(0) = ∫_a^b Φ(y) y^{−(1−1/d)} dy`. -/
noncomputable def J0j (d : ℕ) (Φ : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ y in a..b, Φ y * y ^ (-(1 - 1 / (d : ℝ)))

/-- The statistic `M_d(K)` (the primes `p > Y₂` have `Φ(p^d/N) = 0`). -/
noncomputable def Md (d : ℕ) (Φ H0 : ℝ → ℝ) (θ : ℝ) (dimS : ℕ → ℝ) (Tr : ℕ → ℕ → ℝ) (b : ℝ)
    (K : ℕ) : ℝ :=
  (∑ p ∈ primesUpTo (YKj d b K), Real.log p * Φ ((p : ℝ) ^ d / NK K) *
      Vj d H0 K ((K : ℝ) ^ θ) dimS Tr p) /
    ∑ p ∈ primesUpTo (YKj d b K), Real.log p * Φ ((p : ℝ) ^ d / NK K)

lemma NK_div_rpowj (d : ℕ) {K : ℕ} (hK : 2 ≤ K) :
    NK K / NK K ^ (1 - 1 / (d : ℝ)) = NK K ^ (1 / (d : ℝ)) := by
  have hN := NK_pos hK
  rw [div_eq_iff (Real.rpow_pos_of_pos hN _).ne', ← Real.rpow_add hN,
    show 1 / (d : ℝ) + (1 - 1 / (d : ℝ)) = 1 by ring, Real.rpow_one]

lemma den_factorj (d : ℕ) (hd : 0 < d) {K : ℕ} (hK : 2 ≤ K) {y : ℝ} (hy : 0 < y) :
    NK K / ((d : ℝ) * (y * NK K) ^ (1 - 1 / (d : ℝ))) =
      NK K ^ (1 / (d : ℝ)) / d * y ^ (-(1 - 1 / (d : ℝ))) := by
  have hN := NK_pos hK
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have h1 := Real.rpow_pos_of_pos hy (1 - 1 / (d : ℝ))
  have h2 := Real.rpow_pos_of_pos hN (1 - 1 / (d : ℝ))
  rw [Real.mul_rpow hy.le hN.le, Real.rpow_neg hy.le, ← NK_div_rpowj d hK]
  field_simp

lemma gsubj_eq_JKj_integrand (d : ℕ) (hd : 0 < d) (Φ H0 : ℝ → ℝ) (θ : ℝ) {K : ℕ} (hK : 2 ≤ K)
    (t : ℤ) (y : ℝ) (hy : 0 < y) :
    gsubj d Φ H0 (NK K) (((K : ℝ) - 1) * t / 2) ((K : ℝ) ^ θ * t / 2) y =
      NK K ^ (1 / (d : ℝ)) / d * (Φ y * Real.cos (2 * Real.pi * t * y ^ (-(1 / 2 : ℝ))) *
        Hr H0 (κK θ K * t * y ^ (-(1 / 2 : ℝ))) * y ^ (-(1 - 1 / (d : ℝ)))) := by
  have hN := NK_pos hK
  have h1 : (1 : ℝ) < K := by exact_mod_cast hK
  have hK1 : (K : ℝ) - 1 ≠ 0 := by linarith
  have e1 : (y * NK K) ^ (-(1 / 2 : ℝ)) = y ^ (-(1 / 2 : ℝ)) * (4 * Real.pi / ((K : ℝ) - 1)) := by
    rw [Real.mul_rpow hy.le hN.le, rpow_neg_half_NK hK]
  have e3 : ((K : ℝ) - 1) * t / 2 * (y ^ (-(1 / 2 : ℝ)) * (4 * Real.pi / ((K : ℝ) - 1))) =
      2 * Real.pi * t * y ^ (-(1 / 2 : ℝ)) := by field_simp; ring
  have e4 : (K : ℝ) ^ θ * t / 2 * (y ^ (-(1 / 2 : ℝ)) * (4 * Real.pi / ((K : ℝ) - 1))) =
      κK θ K * t * y ^ (-(1 / 2 : ℝ)) := by simp only [κK]; field_simp; ring
  rw [gsubj, e1, den_factorj d hd hK hy, e3, e4]; ring

/-- `∫_a^b gsub = (N^{1/d}/d) J_K(t)`. -/
theorem integral_gsubj_eq (d : ℕ) (hd : 0 < d) (Φ H0 : ℝ → ℝ) (θ : ℝ) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) {K : ℕ} (hK : 2 ≤ K) (t : ℤ) :
    ∫ y in a..b, gsubj d Φ H0 (NK K) (((K : ℝ) - 1) * t / 2) ((K : ℝ) ^ θ * t / 2) y =
      NK K ^ (1 / (d : ℝ)) / d * JKj d Φ H0 a b (κK θ K) t := by
  rw [JKj, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun y hy => ?_)
  rw [Set.uIcc_of_le hab] at hy
  exact gsubj_eq_JKj_integrand d hd Φ H0 θ hK t y (lt_of_lt_of_le ha hy.1)

/-- `∫_a^b Φ(y) N/(d(yN)^{1−1/d}) dy = (N^{1/d}/d) J(0)`. -/
theorem integral_denj_eq (d : ℕ) (hd : 0 < d) (Φ : ℝ → ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {K : ℕ} (hK : 2 ≤ K) :
    ∫ y in a..b, Φ y * (NK K / ((d : ℝ) * (y * NK K) ^ (1 - 1 / (d : ℝ)))) =
      NK K ^ (1 / (d : ℝ)) / d * J0j d Φ a b := by
  rw [J0j, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun y hy => ?_)
  rw [Set.uIcc_of_le hab] at hy
  have hy0 : 0 < y := lt_of_lt_of_le ha hy.1
  rw [den_factorj d hd hK hy0]; ring

/-- `|J_K(t)| ≤ ∫_a^b |Φ(y)| y^{−(1−1/d)} dy · ∫|H₀|`. -/
lemma abs_JKj_le (d : ℕ) {Φ H0 : ℝ → ℝ} (hΦ : Continuous Φ) (hG : IsBump H0)
    (heven : ∀ v, H0 (-v) = H0 v) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (κ : ℝ) (t : ℤ) :
    |JKj d Φ H0 a b κ t| ≤ (∫ y in a..b, |Φ y| * y ^ (-(1 - 1 / (d : ℝ)))) * ∫ v, |H0 v| := by
  rw [JKj, ← intervalIntegral.integral_mul_const]
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  have hcont : ContinuousOn (fun y => |Φ y| * y ^ (-(1 - 1 / (d : ℝ))) * ∫ v, |H0 v|)
      (Set.uIcc a b) := by
    intro y hy
    rw [Set.uIcc_of_le hab] at hy
    have hy0 : 0 < y := lt_of_lt_of_le ha hy.1
    exact (((hΦ.abs.continuousAt).mul (Real.continuousAt_rpow_const _ _ (Or.inl hy0.ne'))).mul
      continuousAt_const).continuousWithinAt
  apply intervalIntegral.integral_mono_on hab _ (hcont.intervalIntegrable)
  · intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le ha hy.1
    have hr : 0 < y ^ (-(1 - 1 / (d : ℝ))) := Real.rpow_pos_of_pos hy0 _
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hr]
    have h1 := abs_Hr_le hG heven (κ * t * y ^ (-(1 / 2 : ℝ)))
    have h2 := Real.abs_cos_le_one (2 * Real.pi * t * y ^ (-(1 / 2 : ℝ)))
    have hI : 0 ≤ ∫ v, |H0 v| := integral_nonneg (fun _ => abs_nonneg _)
    calc |Φ y| * |Real.cos (2 * Real.pi * t * y ^ (-(1 / 2 : ℝ)))| *
          |Hr H0 (κ * t * y ^ (-(1 / 2 : ℝ)))| * y ^ (-(1 - 1 / (d : ℝ)))
        ≤ |Φ y| * 1 * (∫ v, |H0 v|) * y ^ (-(1 - 1 / (d : ℝ))) := by gcongr
      _ = _ := by ring
  · have hc : ContinuousOn (fun y => |Φ y * Real.cos (2 * Real.pi * t * y ^ (-(1 / 2 : ℝ))) *
        Hr H0 (κ * t * y ^ (-(1 / 2 : ℝ))) * y ^ (-(1 - 1 / (d : ℝ)))|) (Set.uIcc a b) := by
      intro y hy
      rw [Set.uIcc_of_le hab] at hy
      have hy0 : 0 < y := lt_of_lt_of_le ha hy.1
      have hr := Real.continuousAt_rpow_const y (-(1 / 2 : ℝ)) (Or.inl hy0.ne')
      have hr2 := Real.continuousAt_rpow_const y (-(1 - 1 / (d : ℝ))) (Or.inl hy0.ne')
      have hHr := (Hr_contDiff hG heven).continuous
      exact ((((hΦ.continuousAt.mul (Real.continuous_cos.continuousAt.comp
        (continuousAt_const.mul hr))).mul (hHr.continuousAt.comp (continuousAt_const.mul hr))).mul
        hr2).abs).continuousWithinAt
    exact hc.intervalIntegrable

/-! ## Growth of the parameters: `Y ≍ K^{2/d}` -/

/-- `Y_c ≍ K^{2/d}`: upper bound. -/
lemma isBigO_YKj (d : ℕ) (hd : 0 < d) (c : ℝ) (hc : 0 ≤ c) :
    (fun K => YKj d c K) =O[atTop] P (2 * (1 / (d : ℝ))) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  refine isBigO_of_le_P (c ^ (1 / (d : ℝ)) * (4 * Real.pi) ^ (-(2 * (1 / (d : ℝ))))) ?_
  filter_upwards [eventually_ge_atTop 2] with K hK
  have hN := NK_pos hK
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  rw [abs_of_nonneg (show 0 ≤ YKj d c K from Real.rpow_nonneg (mul_nonneg hc hN.le) _)]
  calc YKj d c K ≤ (c * ((K : ℝ) / (4 * Real.pi)) ^ 2) ^ (1 / (d : ℝ)) :=
        Real.rpow_le_rpow (mul_nonneg hc hN.le)
          (mul_le_mul_of_nonneg_left (NK_bounds hK).2 hc) (by positivity)
    _ = _ := by
        rw [Real.mul_rpow hc (by positivity), rpow_sq_div _ _ hK0 (by positivity)]
        simp only [P]; ring

/-- `Y_c ≍ K^{2/d}`: lower bound. -/
lemma YKj_ge (d : ℕ) (c : ℝ) (hc : 0 ≤ c) {K : ℕ} (hK : 2 ≤ K) :
    c ^ (1 / (d : ℝ)) * (8 * Real.pi) ^ (-(2 * (1 / (d : ℝ)))) * P (2 * (1 / (d : ℝ))) K ≤
      YKj d c K := by
  have hN := NK_pos hK
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  calc c ^ (1 / (d : ℝ)) * (8 * Real.pi) ^ (-(2 * (1 / (d : ℝ)))) * P (2 * (1 / (d : ℝ))) K
      = (c * ((K : ℝ) / (8 * Real.pi)) ^ 2) ^ (1 / (d : ℝ)) := by
        rw [Real.mul_rpow hc (by positivity), rpow_sq_div _ _ hK0 (by positivity)]
        simp only [P]; ring
    _ ≤ YKj d c K := Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_left (NK_bounds hK).1 hc) (by positivity)

/-- `D₀ = N^{1/d}/d ≫ K^{2/d}`. -/
lemma D0j_ge (d : ℕ) (hd : 0 < d) {K : ℕ} (hK : 2 ≤ K) :
    (8 * Real.pi) ^ (-(2 * (1 / (d : ℝ)))) / d * P (2 * (1 / (d : ℝ))) K ≤
      NK K ^ (1 / (d : ℝ)) / d := by
  have h := YKj_ge d 1 zero_le_one hK
  simp only [YKj, one_mul, Real.one_rpow] at h
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h hdR.le

/-- `Y_c → ∞`. -/
lemma YKj_ev_ge (d : ℕ) (hd : 0 < d) (c : ℝ) (hc : 0 < c) (B : ℝ) :
    ∀ᶠ K : ℕ in atTop, B ≤ YKj d c K := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  set c' := c ^ (1 / (d : ℝ)) * (8 * Real.pi) ^ (-(2 * (1 / (d : ℝ))))
  have hc' : 0 < c' := by have := Real.pi_pos; positivity
  have ht := (P_tendsto_atTop (e := 2 * (1 / (d : ℝ))) (by positivity)).eventually_ge_atTop (B / c')
  filter_upwards [ht, eventually_ge_atTop 2] with K hK hK2
  have h2 : c' * P (2 * (1 / (d : ℝ))) K ≤ YKj d c K := YKj_ge d c hc.le hK2
  rw [div_le_iff₀ hc'] at hK
  linarith [mul_comm (P (2 * (1 / (d : ℝ))) K) c']

/-- `log Y = O(K^δ)`. -/
lemma isBigO_log_YKj (d : ℕ) (hd : 0 < d) (c : ℝ) (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ) :
    (fun K => Real.log (YKj d c K)) =O[atTop] P δ := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := hdR.ne'
  obtain ⟨C, hC⟩ := (isBigO_YKj d hd c hc.le).bound
  refine isBigO_of_le_P ((max C 1) ^ ((d : ℝ) / 2 * δ) / ((d : ℝ) / 2 * δ)) ?_
  filter_upwards [hC, eventually_ge_atTop 2, YKj_ev_ge d hd c hc 1] with K hK hK2 hY1
  have hY0 : 0 ≤ YKj d c K := by linarith
  have hs : 0 < (d : ℝ) / 2 * δ := by positivity
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  have hP : 0 ≤ P (2 * (1 / (d : ℝ))) K := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hY0, abs_of_nonneg hP] at hK
  rw [abs_of_nonneg (Real.log_nonneg hY1)]
  refine (Real.log_le_rpow_div hY0 hs).trans ?_
  have : YKj d c K ^ ((d : ℝ) / 2 * δ) ≤ (max C 1) ^ ((d : ℝ) / 2 * δ) * P δ K := by
    calc YKj d c K ^ ((d : ℝ) / 2 * δ)
        ≤ (max C 1 * P (2 * (1 / (d : ℝ))) K) ^ ((d : ℝ) / 2 * δ) :=
          Real.rpow_le_rpow hY0 (hK.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hP)) hs.le
      _ = _ := by
          rw [Real.mul_rpow (by positivity) hP]; simp only [P]
          rw [← Real.rpow_mul (by linarith)]; congr 2
          rw [show 2 * (1 / (d : ℝ)) * ((d : ℝ) / 2 * δ) = (d : ℝ) / d * δ by ring, div_self hd0,
            one_mul]
  calc YKj d c K ^ ((d : ℝ) / 2 * δ) / ((d : ℝ) / 2 * δ)
      ≤ (max C 1) ^ ((d : ℝ) / 2 * δ) * P δ K / ((d : ℝ) / 2 * δ) :=
        div_le_div_of_nonneg_right this hs.le
    _ = _ := by ring

lemma YKj_rel {d : ℕ} (hd : Odd d) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {K : ℕ} (hK : 2 ≤ K) :
    YKj d a K ≤ YKj d b K ∧ YKj d b K ≤ b / a * YKj d a K := by
  have hY₁3 := YKj_pow d hd.pos a ha.le hK
  have hY₂3 := YKj_pow d hd.pos b (by linarith) hK
  have hN := NK_pos hK
  have hm3 := (Odd.strictMono_pow (R := ℝ) hd)
  have hba : 1 ≤ b / a := by rw [le_div_iff₀ ha]; linarith
  refine ⟨hm3.le_iff_le.mp (by rw [hY₁3, hY₂3]; nlinarith), ?_⟩
  apply hm3.le_iff_le.mp
  rw [mul_pow, hY₂3, hY₁3]
  have hq : b / a ≤ (b / a) ^ d := le_self_pow₀ hba hd.pos.ne'
  have : b * NK K = b / a * (a * NK K) := by field_simp
  rw [this]; exact mul_le_mul_of_nonneg_right hq (by positivity)

/-- `Y₁^{−d/2−1} Y₂ ≤ (b/a) a^{−1/2} · 4π/(K−1)`. -/
lemma YKj_rpow_mul_le {d : ℕ} (hd : Odd d) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {K : ℕ}
    (hK : 2 ≤ K) :
    YKj d a K ^ (-((d : ℝ) / 2) - 1) * YKj d b K ≤
      b / a * (a ^ (-(1 / 2 : ℝ)) * (4 * Real.pi / ((K : ℝ) - 1))) := by
  have hY₁0 := YKj_pos d a ha hK
  have hN := NK_pos hK
  obtain ⟨-, h2⟩ := YKj_rel hd ha hab hK
  have e1 : YKj d a K ^ (-((d : ℝ) / 2) - 1) = YKj d a K ^ (-((d : ℝ) / 2)) * (YKj d a K)⁻¹ := by
    rw [Real.rpow_sub hY₁0, Real.rpow_one, div_eq_mul_inv]
  have e2 : YKj d a K ^ (-((d : ℝ) / 2)) = a ^ (-(1 / 2 : ℝ)) * (4 * Real.pi / ((K : ℝ) - 1)) := by
    have : YKj d a K ^ (-((d : ℝ) / 2)) = (YKj d a K ^ d) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hY₁0.le]; congr 1; ring
    rw [this, YKj_pow d hd.pos a ha.le hK, Real.mul_rpow ha.le hN.le, rpow_neg_half_NK hK]
  rw [e1, e2, mul_assoc, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by
    have : (1 : ℝ) < K := by exact_mod_cast hK
    have := Real.pi_pos
    have := Real.rpow_nonneg ha.le (-(1 / 2 : ℝ))
    apply mul_nonneg this; apply div_nonneg <;> linarith)
  rw [inv_mul_le_iff₀ hY₁0]; linarith [mul_comm (b / a) (YKj d a K)]

/-- **The test-function constant is linear in `T`**: `B ≤ C_{B,0} + C_{B,1} X` when `α₀ + β₀ ≤ KX`. -/
lemma Bgj_le {d : ℕ} (hd : Odd d) {MΦ DΦ IH : ℝ} (hM : 0 ≤ MΦ) (hD : 0 ≤ DΦ) (hI : 0 ≤ IH)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {K : ℕ} (hK : 2 ≤ K) {α₀ β₀ X : ℝ} (hα : 0 ≤ α₀)
    (hβ : 0 ≤ β₀) (hX0 : 0 ≤ X) (hαβ : α₀ + β₀ ≤ K * X) :
    Bgj d MΦ DΦ IH (NK K) (YKj d a K) (YKj d b K) α₀ β₀ ≤
      MΦ * IH + (d : ℝ) * DΦ * IH * b +
        MΦ * IH * (4 * (d : ℝ) * Real.pi * (b / a) * a ^ (-(1 / 2 : ℝ))) * X := by
  have hN := NK_pos hK
  have hY₁0 := YKj_pos d a ha hK
  obtain ⟨h12, -⟩ := YKj_rel hd ha hab hK
  have hY₂3 := YKj_pow d hd.pos b (by linarith) hK
  have hK1 : (1 : ℝ) < K := by exact_mod_cast hK
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hpi := Real.pi_pos
  have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hY20 : 0 < YKj d b K := lt_of_lt_of_le hY₁0 h12
  set Y₁ := YKj d a K
  set Y₂ := YKj d b K
  set N := NK K
  set S := ((d : ℝ) / 2) * Y₁ ^ (-((d : ℝ) / 2) - 1)
  have hS0 : 0 ≤ S := by have := Real.rpow_pos_of_pos hY₁0 (-((d : ℝ) / 2) - 1); positivity
  have hSY := YKj_rpow_mul_le hd ha hab hK
  have hY21 : Y₂ - Y₁ ≤ Y₂ := by linarith
  have hd' : 0 ≤ Y₂ - Y₁ := by linarith
  set inner := (DΦ * ((d : ℝ) * Y₂ ^ (d - 1) / N) * IH + MΦ * (α₀ * S) * IH +
    MΦ * (IH * (β₀ * S))) * (Y₂ - Y₁)
  have hin0 : 0 ≤ inner := by positivity
  have h1 : DΦ * ((d : ℝ) * Y₂ ^ (d - 1) / N) * IH * Y₂ = (d : ℝ) * DΦ * IH * b := by
    have : Y₂ ^ (d - 1) / N * Y₂ = b := by
      rw [div_mul_eq_mul_div, ← pow_succ, Nat.sub_add_cancel (by have := hd.pos; omega : 1 ≤ d),
        hY₂3]
      field_simp
    calc DΦ * ((d : ℝ) * Y₂ ^ (d - 1) / N) * IH * Y₂
        = (d : ℝ) * DΦ * IH * (Y₂ ^ (d - 1) / N * Y₂) := by ring
      _ = _ := by rw [this]
  have hKK : (K : ℝ) * (4 * Real.pi / ((K : ℝ) - 1)) ≤ 8 * Real.pi := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  have h2 : (MΦ * (α₀ * S) * IH + MΦ * (IH * (β₀ * S))) * Y₂ ≤
      MΦ * IH * (4 * (d : ℝ) * Real.pi * (b / a) * a ^ (-(1 / 2 : ℝ))) * X := by
    have hA : 0 ≤ a ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg ha.le _
    have hba : 0 ≤ b / a := div_nonneg (by linarith) ha.le
    have e : (MΦ * (α₀ * S) * IH + MΦ * (IH * (β₀ * S))) * Y₂ =
        MΦ * IH * (α₀ + β₀) * ((d : ℝ) / 2 * (Y₁ ^ (-((d : ℝ) / 2) - 1) * Y₂)) := by
      simp only [S]; ring
    rw [e]
    calc MΦ * IH * (α₀ + β₀) * ((d : ℝ) / 2 * (Y₁ ^ (-((d : ℝ) / 2) - 1) * Y₂))
        ≤ MΦ * IH * ((K : ℝ) * X) *
            ((d : ℝ) / 2 * (b / a * (a ^ (-(1 / 2 : ℝ)) * (4 * Real.pi / ((K : ℝ) - 1))))) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hαβ (by positivity))
            (mul_le_mul_of_nonneg_left hSY (by positivity)) (by
              have := Real.rpow_pos_of_pos hY₁0 (-((d : ℝ) / 2) - 1)
              positivity) (by positivity)
      _ = MΦ * IH * X * ((d : ℝ) / 2 * (b / a) * a ^ (-(1 / 2 : ℝ))) *
            ((K : ℝ) * (4 * Real.pi / ((K : ℝ) - 1))) := by ring
      _ ≤ MΦ * IH * X * ((d : ℝ) / 2 * (b / a) * a ^ (-(1 / 2 : ℝ))) * (8 * Real.pi) :=
          mul_le_mul_of_nonneg_left hKK (by positivity)
      _ = _ := by ring
  have hinner : inner ≤ (d : ℝ) * DΦ * IH * b +
      MΦ * IH * (4 * (d : ℝ) * Real.pi * (b / a) * a ^ (-(1 / 2 : ℝ))) * X := by
    have hp : 0 ≤ DΦ * ((d : ℝ) * Y₂ ^ (d - 1) / N) * IH + MΦ * (α₀ * S) * IH +
        MΦ * (IH * (β₀ * S)) := by positivity
    calc inner ≤ (DΦ * ((d : ℝ) * Y₂ ^ (d - 1) / N) * IH + MΦ * (α₀ * S) * IH +
          MΦ * (IH * (β₀ * S))) * Y₂ := mul_le_mul_of_nonneg_left hY21 hp
      _ = DΦ * ((d : ℝ) * Y₂ ^ (d - 1) / N) * IH * Y₂ +
          (MΦ * (α₀ * S) * IH + MΦ * (IH * (β₀ * S))) * Y₂ := by ring
      _ ≤ _ := by rw [h1]; linarith
  unfold Bgj
  calc max (MΦ * IH) inner ≤ MΦ * IH + inner := max_le_add_of_nonneg (by positivity) hin0
    _ ≤ _ := by linarith

lemma isBigO_sqrt_YKj (d : ℕ) (hd : 0 < d) (c : ℝ) (hc : 0 ≤ c) :
    (fun K => Real.sqrt (YKj d c K)) =O[atTop] P (1 / (d : ℝ)) := by
  obtain ⟨C, hC⟩ := (isBigO_YKj d hd c hc).bound
  refine isBigO_of_le_P (Real.sqrt (max C 0)) ?_
  filter_upwards [hC, eventually_one_le] with K hK h1
  have hP : 0 ≤ P (2 * (1 / (d : ℝ))) K := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hP] at hK
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  calc Real.sqrt (YKj d c K) ≤ Real.sqrt (max C 0 * P (2 * (1 / (d : ℝ))) K) :=
        Real.sqrt_le_sqrt ((le_abs_self _).trans (hK.trans (mul_le_mul_of_nonneg_right
          (le_max_left _ _) hP)))
    _ = Real.sqrt (max C 0) * P (1 / (d : ℝ)) K := by
        rw [Real.sqrt_mul (le_max_right _ _)]; congr 1
        simp only [P]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]; congr 1; ring

lemma isBigO_invD0j (d : ℕ) (hd : 0 < d) :
    (fun K => 1 / (NK K ^ (1 / (d : ℝ)) / d)) =O[atTop] P (-(2 * (1 / (d : ℝ)))) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  set c := (8 * Real.pi) ^ (-(2 * (1 / (d : ℝ)))) / d
  have hc : 0 < c := by have := Real.pi_pos; positivity
  refine isBigO_of_le_P c⁻¹ ?_
  filter_upwards [eventually_ge_atTop 2] with K hK
  have h := D0j_ge d hd hK
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hP : 0 < P (2 * (1 / (d : ℝ))) K := Real.rpow_pos_of_pos (by linarith) _
  have hD : 0 < NK K ^ (1 / (d : ℝ)) / d := by
    have := Real.rpow_pos_of_pos (NK_pos hK) (1 / (d : ℝ)); positivity
  rw [abs_of_pos (by positivity)]
  have e : P (-(2 * (1 / (d : ℝ)))) K = (P (2 * (1 / (d : ℝ))) K)⁻¹ := by
    simp only [P]; rw [Real.rpow_neg (by linarith)]
  rw [e, one_div, ← mul_inv]
  exact inv_anti₀ (by positivity) h

lemma isBigO_invY12j (d : ℕ) (_hd : 0 < d) (c : ℝ) (hc : 0 < c) (n : ℕ) :
    (fun K => 1 / YKj d c K ^ n) =O[atTop] P (-(n * (2 * (1 / (d : ℝ))))) := by
  set c' := c ^ (1 / (d : ℝ)) * (8 * Real.pi) ^ (-(2 * (1 / (d : ℝ))))
  have hc' : 0 < c' := by have := Real.pi_pos; positivity
  refine isBigO_of_le_P (c' ^ n)⁻¹ ?_
  filter_upwards [eventually_ge_atTop 2] with K hK
  have h := YKj_ge d c hc.le hK
  have hK1 : (1 : ℝ) < K := by exact_mod_cast hK
  have hP : 0 < P (2 * (1 / (d : ℝ))) K := Real.rpow_pos_of_pos (by linarith) _
  have hY : 0 < YKj d c K := YKj_pos d c hc hK
  rw [abs_of_pos (by positivity)]
  have e : P (-(n * (2 * (1 / (d : ℝ))))) K = ((P (2 * (1 / (d : ℝ))) K) ^ n)⁻¹ := by
    simp only [P]; rw [Real.rpow_neg (by linarith), ← Real.rpow_natCast,
      ← Real.rpow_mul (by linarith), mul_comm]
  rw [e, one_div, ← mul_inv, ← mul_pow]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h n)

lemma norm_fj_le (d : ℕ) (hd : Odd d) (t : ℤ) : ‖fj d t‖ ≤ Cj d :=
  (norm_tsum_le_tsum_norm (theoremD_odd d hd t).1).trans (theoremD_odd d hd t).2.1

set_option maxHeartbeats 16000000 in
/-- **Theorem A, finite-`K` form** (with the `t`-sum cut at `T_K = ⌈K^{1−θ+ε}⌉`): assuming
`TraceFormulaPj`, `ClassNumberFormula`, `DimFormula`, `TruncationGRH` and `PrimeSumsGRH`, for
`1 − 1/(3d) < θ < 1` and all small `ε > 0`,
`M_d(K) − (2ζ(2)Ĥ₀(0))⁻¹ Σ_{|t|≤T_K} f_d(t) J_K(t)/J(0) → 0` as `K → ∞`. -/
theorem theoremA_finiteKj {d : ℕ} (hd : Odd d) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hΦs : ∀ y, Φ y ≠ 0 → a ≤ y ∧ y ≤ b) (hJ0 : J0j d Φ a b ≠ 0)
    {H0 : ℝ → ℝ} (hG : IsBump H0) (heven : ∀ v, H0 (-v) = H0 v) (hI0 : ∫ v, H0 v ≠ 0)
    (θ : ℝ) (hθ1 : 1 - 1 / (3 * (d : ℝ)) < θ) (hθ2 : θ < 1) (dimS : ℕ → ℝ) (hdim : DimFormula dimS)
    (Tr : ℕ → ℕ → ℝ) (Hc : ℕ → ℝ) (Lv : ℤ → ℝ) (hTF : TraceFormulaPj d Tr Hc)
    (hCN : ClassNumberFormula Hc Lv) (hTG : TruncationGRH Lv) (hyp : PrimeSumsGRH) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      Tendsto (fun K : ℕ => ‖(Md d Φ H0 θ dimS Tr b K : ℂ) -
        ((3 / (Real.pi ^ 2 * ∫ v, H0 v) : ℝ) : ℂ) * ∑ t ∈ Icc (-(Tk θ ε K : ℤ)) (Tk θ ε K),
          fj d t * (JKj d Φ H0 a b (κK θ K) t : ℂ) / (J0j d Φ a b : ℂ)‖) atTop (𝓝 0) := by
  have hdpos : 0 < d := hd.pos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hdpos
  have hr0 : 0 < 1 / (d : ℝ) := by positivity
  have hr1 : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one hdR]; exact hd1
  have h3d : 1 / (3 * (d : ℝ)) = 1 / (d : ℝ) / 3 := by ring
  have hθr : 3 * (1 - θ) < 1 / (d : ℝ) := by rw [h3d] at hθ1; linarith
  set gap : ℝ := 1 / (d : ℝ) - 3 * (1 - θ) with hgapdef
  have hgap0 : 0 < gap := by linarith
  refine ⟨min (gap / 8) (1 / (d : ℝ) / 100), lt_min (by positivity) (by positivity),
    fun ε hε hεlt => ?_⟩
  have hεa : ε < gap / 8 := lt_of_lt_of_le hεlt (min_le_left _ _)
  have hεb : ε < 1 / (d : ℝ) / 100 := lt_of_lt_of_le hεlt (min_le_right _ _)
  have hε100 : ε < 1 / 100 := by linarith
  set τ : ℝ := 1 - θ + ε with hτdef
  set μ : ℝ := 2 * (1 - θ) + 8 * ε with hμdef
  have hτ0 : 0 ≤ τ := by linarith
  have hμ0 : 0 ≤ μ := by linarith
  have hμr : μ ≤ 1 / (d : ℝ) := by linarith
  have hμ1 : μ < 1 := by linarith
  have hμε : μ * ε < ε := mul_lt_of_lt_one_left hε hμ1
  have hμε0 : 0 ≤ μ * ε := mul_nonneg hμ0 hε.le
  set e3' : ℝ := τ + 2 * ε + μ * (-(1 / 2) + ε) with he3def
  set e4' : ℝ := 2 * τ + 1 / (d : ℝ) + μ * (1 / 2 + ε) - 2 * (1 / (d : ℝ)) with he4def
  have he3' : e3' < 0 := by rw [he3def]; nlinarith
  have he4' : e4' < 0 := by rw [he4def]; nlinarith
  set δ : ℝ := min (min (-e3') (-e4')) (1 / (d : ℝ) / 120) / 4
  have hδ : 0 < δ := by
    simp only [δ]; apply div_pos _ (by norm_num)
    exact lt_min (lt_min (by linarith) (by linarith)) (by positivity)
  have hδ3 : δ ≤ -e3' / 4 := by
    simp only [δ]; apply div_le_div_of_nonneg_right _ (by norm_num)
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hδ4 : δ ≤ -e4' / 4 := by
    simp only [δ]; apply div_le_div_of_nonneg_right _ (by norm_num)
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hδr : δ ≤ 1 / (d : ℝ) / 480 := by
    simp only [δ]
    have : min (min (-e3') (-e4')) (1 / (d : ℝ) / 120) ≤ 1 / (d : ℝ) / 120 := min_le_right _ _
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
  obtain ⟨C₇, C₉, K₀, hPA⟩ := prime_averagej hd hΦ1 ha hab hΦs MΦ DΦ hMΦ' hDΦ' hG heven hI0 θ
    (by linarith) hθ2 dimS hdim Tr Hc Lv hTF hCN hTG hyp ε hε (by linarith) 1 15 (by norm_num)
  obtain ⟨Cd, hCd, hDen⟩ := denominatorj hd hΦ1 ha hab hΦs MΦ DΦ hMΦ' hDΦ' hG heven hI0 hyp
  obtain ⟨C10, hC10, hL10⟩ := lemma10j ε hε (by linarith) hd
  have hC0 : 0 ≤ Cj d := le_trans (norm_nonneg _) (norm_fj_le d hd 0)
  set c : ℝ := 3 / (Real.pi ^ 2 * ∫ v, H0 v)
  set IH : ℝ := ∫ v, |H0 v|
  have hIH : 0 ≤ IH := integral_nonneg (fun _ => abs_nonneg _)
  set Jz : ℝ := J0j d Φ a b
  have hJz : 0 < |Jz| := abs_pos.mpr hJ0
  set Jabs : ℝ := (∫ y in a..b, |Φ y| * y ^ (-(1 - 1 / (d : ℝ)))) * IH
  have hJabs : 0 ≤ Jabs := by
    apply mul_nonneg _ hIH
    apply intervalIntegral.integral_nonneg hab (fun y hy => ?_)
    have : 0 < y := lt_of_lt_of_le ha hy.1
    exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg this.le _)
  set CB0 : ℝ := MΦ * IH + (d : ℝ) * DΦ * IH * b
  set CB1 : ℝ := MΦ * IH * (4 * (d : ℝ) * Real.pi * (b / a) * a ^ (-(1 / 2 : ℝ)))
  have hCB0 : 0 ≤ CB0 := by have : 0 ≤ b := by linarith
                            positivity
  have hCB1 : 0 ≤ CB1 := by have := Real.rpow_nonneg ha.le (-(1 / 2 : ℝ))
                            have : 0 ≤ b / a := div_nonneg (by linarith) ha.le
                            have := Real.pi_pos; positivity
  -- the functions of `K`
  set Tf : ℕ → ℝ := fun K => (Tk θ ε K : ℝ)
  set Mf : ℕ → ℝ := fun K => (K : ℝ) ^ μ
  set B1 : ℕ → ℝ := fun K => Bgj d MΦ DΦ IH (NK K) (YKj d a K) (YKj d b K) (((K : ℝ) - 1) * Tf K / 2)
    ((K : ℝ) ^ θ * Tf K / 2)
  set B0 : ℕ → ℝ := fun K => Bgj d MΦ DΦ IH (NK K) (YKj d a K) (YKj d b K) 0 0
  set X : ℕ → ℝ := fun K => (Tf K + 1) * (K : ℝ) ^ (2 * ε) *
    (Tf K ^ 3 / (K : ℝ) ^ 2 + 1 / K + Mf K ^ (-(1 / 2 : ℝ) + ε)) + 1 / (K : ℝ) ^ 1
  set p1 : ℕ → ℝ := fun K => MΦ * ((YKj d b K + 1) * Real.log (YKj d b K)) * (|C₇| * X K)
  set q1 : ℕ → ℝ := fun K => C₉ * B1 K * Real.sqrt (YKj d b K) * Real.log (YKj d b K) ^ 2 *
    Mf K ^ (1 / 2 + ε)
  set q2 : ℕ → ℝ := fun K => 12 * (Nat.factorial 15 : ℝ) * B1 K * Mf K ^ 15 * YKj d b K *
    (Real.log (YKj d b K) + 1) / YKj d a K ^ (15 - 3)
  set p2 : ℕ → ℝ := fun K => |c| * ((2 * Tf K + 1) * (q1 K + q2 K))
  set E1 : ℕ → ℝ := fun K => p1 K + p2 K
  set E2 : ℕ → ℝ := fun K => Cd * B0 K * Real.sqrt (YKj d b K) * Real.log (YKj d b K) ^ 2 /
    |∫ v, H0 v|
  set D0 : ℕ → ℝ := fun K => NK K ^ (1 / (d : ℝ)) / d
  set Lb : ℕ → ℝ := fun K => |c| * ((2 * Tf K + 1) * ((Cj d + C10) * Jabs))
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
    have hK10 : 0 ≤ (K : ℝ) - 1 := by linarith
    exact Bgj_le hd hM0 hD0 hIH ha hab hK (by positivity) (by positivity) hT0 (by nlinarith)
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
    have h := Bgj_le hd hM0 hD0 hIH ha hab hK le_rfl le_rfl le_rfl (by simp)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (le_trans (by positivity) (le_max_left _ _)),
      abs_of_nonneg hCB0]
    simpa using h
  have hY2 := isBigO_YKj d hdpos b (by linarith)
  have hY21 : (fun K => YKj d b K + 1) =O[atTop] P (2 * (1 / (d : ℝ))) :=
    isBigO_addP hY2 (isBigO_const_P 1 (by positivity)) le_rfl le_rfl
  have hb0 : 0 < b := by linarith
  have hlog := isBigO_log_YKj d hdpos b hb0 hδ
  have hlog1 : (fun K => Real.log (YKj d b K) + 1) =O[atTop] P δ :=
    isBigO_addP hlog (isBigO_const_P 1 hδ.le) le_rfl le_rfl
  have hlog2 : (fun K => Real.log (YKj d b K) ^ 2) =O[atTop] P (2 * δ) :=
    (bo_pow hlog 2).trans (isBigO_P_mono (le_of_eq (by push_cast; ring)))
  have hsq := isBigO_sqrt_YKj d hdpos b hb0.le
  have hinvD := isBigO_invD0j d hdpos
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
    have h : p1 =O[atTop] P (2 * (1 / (d : ℝ)) + δ + e3') :=
      isBigO_mulP (bo_constMul MΦ (isBigO_mulP hY21 hlog)) (bo_constMul |C₇| hX)
    exact bo_tendsto (isBigO_mulP h hinvD) (by linarith)
  have hq1 : q1 =O[atTop] P (τ + 1 / (d : ℝ) + 2 * δ + μ * (1 / 2 + ε)) :=
    isBigO_mulP (isBigO_mulP (isBigO_mulP (bo_constMul C₉ hB1) hsq) hlog2) (bo_rpow_P μ _)
  have hq2 : q2 =O[atTop] P (τ + (15 : ℕ) * μ + 2 * (1 / (d : ℝ)) + δ + -(((15 - 3 : ℕ) : ℝ) * (2 * (1 / (d : ℝ))))) :=
    bo_div (isBigO_mulP (isBigO_mulP (isBigO_mulP (bo_constMul _ hB1) (bo_npow_P μ 15)) hY2) hlog1)
      (isBigO_invY12j d hdpos a ha (15 - 3))
  have t2 : Tendsto (fun K => p2 K * (1 / D0 K)) atTop (𝓝 0) := by
    have h : p2 =O[atTop] P (τ + (τ + 1 / (d : ℝ) + 2 * δ + μ * (1 / 2 + ε))) :=
      bo_constMul |c| (isBigO_mulP h2T1 (isBigO_addP hq1 hq2 le_rfl (by push_cast; nlinarith [hμε0, hμr, hr0, hδ])))
    exact bo_tendsto (isBigO_mulP h hinvD) (by linarith [he4def])
  have tE1 : Tendsto (fun K => E1 K / D0 K) atTop (𝓝 0) := by
    have := t1.add t2
    rw [add_zero] at this
    exact this.congr (fun K => by simp only [E1]; ring)
  have hE2 : E2 =O[atTop] P (0 + 1 / (d : ℝ) + 2 * δ) :=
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
      have := Real.rpow_pos_of_pos (NK_pos hK) (1 / (d : ℝ)); simp only [D0]; positivity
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
      have := Real.rpow_pos_of_pos (NK_pos hK2) (1 / (d : ℝ)); simp only [D0]; positivity
    rw [div_le_iff₀ hD] at hK; linarith
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop K₀, eventually_ge_atTop 2,
    YKj_ev_ge d hdpos a ha 2, ev4, ev5] with K hK₀ hK2 hY1 hT2 hgap
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  obtain ⟨hTlow, -⟩ := Tk_bounds θ ε hτ0 (by omega : 1 ≤ K)
  have hM1 : 1 ≤ Mf K := Real.one_le_rpow hK1 hμ0
  have hD0p : 0 < D0 K := by
    have := Real.rpow_pos_of_pos (NK_pos hK2) (1 / (d : ℝ)); simp only [D0]; positivity
  have hPAK := hPA K hK₀ hY1 (Tk θ ε K) hTlow hT2 (Mf K) hM1
  -- the integrals
  have hint : ∀ t : ℤ, ∫ x in YKj d a K..YKj d b K, gKj d Φ H0 θ K t x = D0 K * JKj d Φ H0 a b (κK θ K) t := by
    intro t
    obtain ⟨h12, -⟩ := YKj_rel hd ha hab hK2
    rw [show gKj d Φ H0 θ K t = gfunj d Φ H0 (NK K) (((K : ℝ) - 1) * t / 2) ((K : ℝ) ^ θ * t / 2) from rfl,
      integral_gfunj hd hΦ1.continuous ha hG heven (NK_pos hK2) _ _ (YKj_pos d a ha hK2) h12
        (YKj_pow d hdpos a ha.le hK2) (YKj_pow d hdpos b (by linarith) hK2),
      integral_gsubj_eq d hdpos Φ H0 θ ha hab hK2 t]
  set num : ℝ := ∑ p ∈ primesUpTo (YKj d b K), Real.log p * Φ ((p : ℝ) ^ d / NK K) *
      Vj d H0 K ((K : ℝ) ^ θ) dimS Tr p
  set den : ℝ := ∑ p ∈ primesUpTo (YKj d b K), Real.log p * Φ ((p : ℝ) ^ d / NK K)
  set L : ℂ := (c : ℂ) * ∑ t ∈ Icc (-(Tk θ ε K : ℤ)) (Tk θ ε K),
    FMj d t (Mf K) * (JKj d Φ H0 a b (κK θ K) t : ℂ)
  have hnum : ‖(num : ℂ) - (D0 K : ℂ) * L‖ ≤ E1 K := by
    have e : (c : ℂ) * ∑ t ∈ Icc (-(Tk θ ε K : ℤ)) (Tk θ ε K),
        FMj d t (Mf K) * ((∫ x in YKj d a K..YKj d b K, gKj d Φ H0 θ K t x : ℝ) : ℂ) = (D0 K : ℂ) * L := by
      simp only [hint, L, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      push_cast; ring
    rw [← e, show ((num : ℝ) : ℂ) = ∑ p ∈ primesUpTo (YKj d b K), ((Real.log p * Φ ((p : ℝ) ^ d / NK K) *
      Vj d H0 K ((K : ℝ) ^ θ) dimS Tr p : ℝ) : ℂ) from Complex.ofReal_sum _ _]
    exact hPAK
  have hden : |den - D0 K * Jz| ≤ E2 K := by
    have h := hDen K hK2 hY1
    rw [integral_denj_eq d hdpos Φ ha hab hK2] at h
    exact h
  -- `‖L‖ ≤ Lb`
  have hFM : ∀ t : ℤ, ‖FMj d t (Mf K)‖ ≤ Cj d + C10 := by
    intro t
    have h1 := hL10 t (Mf K) (by linarith)
    have h2 : Mf K ^ (-(1 / 2 : ℝ) + ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM1 (by linarith)
    calc ‖FMj d t (Mf K)‖ ≤ ‖fj d t‖ + ‖FMj d t (Mf K) - fj d t‖ := by
          have := norm_add_le (fj d t) (FMj d t (Mf K) - fj d t); simpa using this
      _ ≤ Cj d + C10 * 1 := add_le_add (norm_fj_le d hd t)
          (h1.trans (mul_le_mul_of_nonneg_left h2 hC10.le))
      _ = _ := by ring
  have hJKb : ∀ t : ℤ, |JKj d Φ H0 a b (κK θ K) t| ≤ Jabs := fun t =>
    abs_JKj_le d hΦ1.continuous hG heven ha hab _ t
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
      fj d t * (JKj d Φ H0 a b (κK θ K) t : ℂ) / (Jz : ℂ) =
      (c : ℂ) * (∑ t ∈ Icc (-(Tk θ ε K : ℤ)) (Tk θ ε K),
        (FMj d t (Mf K) - fj d t) * (JKj d Φ H0 a b (κK θ K) t : ℂ)) / (Jz : ℂ) := by
    simp only [L]
    rw [eq_div_iff hJzc, sub_mul, div_mul_cancel₀ _ hJzc, Finset.mul_sum, Finset.mul_sum,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    field_simp
  have hF : ‖(c : ℂ) * (∑ t ∈ Icc (-(Tk θ ε K : ℤ)) (Tk θ ε K),
        (FMj d t (Mf K) - fj d t) * (JKj d Φ H0 a b (κK θ K) t : ℂ)) / (Jz : ℂ)‖ ≤ F K := by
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
  have hMd : (Md d Φ H0 θ dimS Tr b K : ℂ) = (num : ℂ) / (den : ℂ) := by
    rw [Md, Complex.ofReal_div]
  rw [hMd]
  calc _ = ‖((num : ℂ) / (den : ℂ) - L / (Jz : ℂ)) + (L / (Jz : ℂ) - (c : ℂ) *
        ∑ t ∈ Icc (-(Tk θ ε K : ℤ)) (Tk θ ε K), fj d t * (JKj d Φ H0 a b (κK θ K) t : ℂ) / (Jz : ℂ))‖ := by
        congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ g K := by rw [e2]; exact add_le_add hr' hF

end OddMurmurations
