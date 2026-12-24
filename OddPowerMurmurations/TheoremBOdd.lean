import OddPowerMurmurations.GlobalOdd
import PrimeCubeMurmurations.TheoremB

/-!
# Theorem B for every odd exponent `j`: the limit as a sum of point masses

* `poisson_weightedj`: for a Schwartz function `f` and `c ≥ 1`,
  `Σ_{m ∈ ℤ, (m, c) = 1} B^{(j)}(c; m) f(m/c) = Σ_t 𝓕f(t) R^{(j)}_c(t)`.
* `theoremBj_schwartz`: `Σ_c G̃(c) Σ_{(m,c)=1} B^{(j)}(c; m) f(m/c)` converges absolutely (in `c`)
  to `Σ_t 𝓕f(t) f_j(t)`, using the uniform bound of `theoremD_odd`.
* `theoremBj`: for smooth `Φ` supported in `[a, b] ⊂ (0, ∞)`, with
  `J_j(t) = ∫_0^∞ Φ(y) cos(2πt/√y) y^{−(1 − 1/j)} dy` and `T_j(c; m) = B^{(j)}(c; m) c² G̃(c)/ζ(2)`,
  `(2ζ(2))⁻¹ Σ_t f_j(t) J_j(t) = Σ_c Σ_{m ≥ 1, (m,c)=1} T_j(c; m) Φ(c²/m²)/(c^{1−2/j} m^{1+2/j})`,
  the series over `c` converging absolutely.

The Poisson step and the Fourier transform are those of `TheoremB` (`j = 3`); the test function is
`ψ_j(x) = Φ(x⁻²) (x²)^{−(1/2 + 1/j)}`.
-/

open Finset CubeMurmurations

namespace OddMurmurations

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false

open scoped SchwartzMap FourierTransform

section Poisson

/-- The weight `B^{(j)}(c; r) = φ(c)⁻¹ Σ_b S(r² b^j, 1; c)` for the standard character. -/
noncomputable def Bwj (j c : ℕ) [NeZero c] (r : ZMod c) : ℂ :=
  Bsum (ZMod.stdAddChar (N := c)) j r / (Nat.totient c : ℂ)

lemma Bwj_neg (j c : ℕ) [NeZero c] (r : ZMod c) : Bwj j c (-r) = Bwj j c r := by
  unfold Bwj Bsum; simp

lemma Rcj_eq_Bwj (j : ℕ) (t : ℤ) (c : ℕ) [NeZero c] :
    Rcj j t c = ∑ a : (ZMod c)ˣ, Bwj j c a * ZMod.stdAddChar ((a : ZMod c) * (t : ZMod c)) := by
  rw [Rcj_eq]
  unfold Rsum Bwj
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- **Weighted Poisson summation over reduced residues**, for every `j`. -/
theorem poisson_weightedj (j : ℕ) (f : 𝓢(ℝ, ℂ)) (c : ℕ) [NeZero c] :
    ∑' m : ℤ, (if Nat.Coprime m.natAbs c then Bwj j c (m : ZMod c) * f ((m : ℝ) / c) else 0) =
      ∑' t : ℤ, 𝓕 f t * Rcj j t c := by
  classical
  set G : ℤ → ℂ := fun m => if Nat.Coprime m.natAbs c then Bwj j c (m : ZMod c) * f ((m : ℝ) / c)
    else 0 with hGdef
  have hBw : ∀ r : ZMod c, ‖Bwj j c r‖ ≤ ∑ r : ZMod c, ‖Bwj j c r‖ := fun r =>
    Finset.single_le_sum (f := fun r => ‖Bwj j c r‖) (fun _ _ => norm_nonneg _) (mem_univ r)
  have hG : Summable G := by
    refine Summable.of_norm_bounded ((summable_norm_div f c).mul_left (∑ r : ZMod c, ‖Bwj j c r‖))
      (fun m => ?_)
    simp only [hGdef]
    split_ifs
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hBw _) (norm_nonneg _)
    · simp only [norm_zero]; positivity
  have hc : (c : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne c
  have he : ∀ p : ZMod c × ℤ, G (resEquiv c p) =
      if IsUnit p.1 then Bwj j c p.1 * f (((p.1.val : ℝ) / c) + p.2) else 0 := by
    rintro ⟨r, n⟩
    have h1 : (((r.val : ℤ) + c * n : ℤ) : ZMod c) = r := by push_cast; simp
    simp only [hGdef, resEquiv, Equiv.coe_fn_mk, ← isUnit_intCast_iff, h1]
    split_ifs
    · congr 2
      push_cast
      field_simp
    · rfl
  show ∑' m : ℤ, G m = _
  rw [← (resEquiv c).tsum_eq, Summable.tsum_prod (f := fun p => G (resEquiv c p))
    ((resEquiv c).summable_iff.mpr hG)]
  simp_rw [he]
  rw [tsum_fintype]
  have hite : ∀ r : ZMod c, (∑' n : ℤ, if IsUnit r then Bwj j c r * f (((r.val : ℝ) / c) + n)
      else 0) = if IsUnit r then Bwj j c r * ∑' n : ℤ, f (((r.val : ℝ) / c) + n) else 0 := by
    intro r; split_ifs
    · exact tsum_mul_left
    · simp
  simp_rw [hite]
  rw [sum_isUnit (fun r : ZMod c => Bwj j c r * ∑' n : ℤ, f (((r.val : ℝ) / c) + n))]
  simp_rw [SchwartzMap.tsum_eq_tsum_fourier f, fourier_eq_std]
  have hsum : Summable (fun t : ℤ => ‖𝓕 f t‖) := summable_norm_int (𝓕 f)
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun a _ => ?_)]
  · congr 1
    funext t
    rw [Rcj_eq_Bwj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  · refine Summable.of_norm_bounded (hsum.mul_left ‖Bwj j c a‖) (fun t => ?_)
    rw [norm_mul, norm_mul, norm_std, mul_one]

end Poisson

section Assembly

/-- The `c`-th block: `G̃(c) Σ_{(m,c)=1} B^{(j)}(c; m) f(m/c)`. -/
noncomputable def massCj (j : ℕ) (f : 𝓢(ℝ, ℂ)) (c : ℕ) : ℂ :=
  if h : c = 0 then 0 else
    haveI : NeZero c := ⟨h⟩
    Gtc c * ∑' m : ℤ, (if Nat.Coprime m.natAbs c then Bwj j c (m : ZMod c) * f ((m : ℝ) / c) else 0)

lemma massCj_eq (j : ℕ) (f : 𝓢(ℝ, ℂ)) (c : ℕ) : massCj j f c = ∑' t : ℤ, 𝓕 f t * Wj j t c := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp [massCj, Wj_zero]
  have : NeZero c := ⟨hc.ne'⟩
  unfold massCj
  rw [dif_neg hc.ne', poisson_weightedj j f c, ← tsum_mul_left]
  congr 1
  funext t
  unfold Wj
  ring

/-- **Theorem B for odd `j` (Poisson form).** For every Schwartz function `f`, the blocks
`G̃(c) Σ_{(m, c) = 1} B^{(j)}(c; m) f(m/c)` are absolutely summable over `c` and sum to
`Σ_t 𝓕f(t) f_j(t)`. -/
theorem theoremBj_schwartz {j : ℕ} (hj : Odd j) (f : 𝓢(ℝ, ℂ)) :
    Summable (fun c => ‖massCj j f c‖) ∧ HasSum (massCj j f) (∑' t : ℤ, 𝓕 f t * fj j t) := by
  have hF := summable_norm_int (𝓕 f)
  set K : ℤ × ℕ → ℂ := fun p => 𝓕 f p.1 * Wj j p.1 p.2 with hK
  have hKn : Summable (fun p => ‖K p‖) := by
    refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun t => ?_, ?_⟩
    · simp only [hK, norm_mul]
      exact (theoremD_odd j hj t).1.mul_left _
    · refine Summable.of_nonneg_of_le (fun t => tsum_nonneg fun _ => norm_nonneg _)
        (fun t => ?_) (hF.mul_right (Cj j))
      simp only [hK, norm_mul]
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (theoremD_odd j hj t).2.1 (norm_nonneg _)
  have hKs : Summable K := hKn.of_norm
  have hswap : Summable (fun q : ℕ × ℤ => ‖K q.swap‖) := hKn.prod_symm
  have hc : Summable (fun c : ℕ => ∑' t : ℤ, ‖K (t, c)‖) :=
    ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hswap).2
  have hmass : Summable (fun c => ‖massCj j f c‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun c => ?_) hc
    rw [massCj_eq]
    refine (norm_tsum_le_tsum_norm ?_)
    exact ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hswap).1 c
  refine ⟨hmass, ?_⟩
  have hval : ∑' c, massCj j f c = ∑' t : ℤ, 𝓕 f t * fj j t := by
    simp_rw [massCj_eq]
    have := Summable.tsum_comm (f := fun (t : ℤ) (c : ℕ) => 𝓕 f t * Wj j t c) hKs
    rw [this]
    congr 1
    funext t
    unfold fj
    rw [tsum_mul_left]
  rw [← hval]
  exact hmass.of_norm.hasSum

end Assembly

/-!
### Theorem B in the paper's form

`ψ_j(x) = Φ(x⁻²) (x²)^{−(1/2 + 1/j)}` (so `ψ_j(x) = Φ(x⁻²) x^{−(1+2/j)}` for `x > 0`, extended
evenly), and `J_j(t) = ∫_0^∞ Φ(y) cos(2πt/√y) y^{−(1−1/j)} dy = 𝓕ψ_j(t)`.
-/

section TheoremB

open MeasureTheory
open scoped ContDiff

/-- `ψ_j(x) = Φ(x⁻²) (x²)^{−(1/2 + 1/j)}`. -/
noncomputable def psij (j : ℕ) (Φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  Φ ((x ^ 2)⁻¹) * (x ^ 2) ^ (-(1 / 2 + 1 / (j : ℝ)))

/-- `J_j(t) = ∫_0^∞ Φ(y) cos(2πt/√y) y^{−(1 − 1/j)} dy`. -/
noncomputable def Jphij (j : ℕ) (Φ : ℝ → ℝ) (w : ℝ) : ℝ :=
  ∫ y in Set.Ioi 0, Φ y * Real.cos (2 * Real.pi * w / Real.sqrt y) * y ^ (-(1 - 1 / (j : ℝ)))

/-- `T_j(c; m) = B^{(j)}(c; m) c² G̃(c)/ζ(2)`, with `ζ(2) = π²/6`. -/
noncomputable def Tj (j c : ℕ) [NeZero c] (m : ZMod c) : ℂ :=
  Bwj j c m * (c : ℂ) ^ 2 * Gtc c / ((Real.pi : ℂ) ^ 2 / 6)

variable {Φ : ℝ → ℝ} {a b : ℝ}

lemma psij_neg (j : ℕ) (Φ : ℝ → ℝ) (x : ℝ) : psij j Φ (-x) = psij j Φ x := by
  simp [psij]

lemma psij_zero (j : ℕ) (Φ : ℝ → ℝ) : psij j Φ 0 = 0 := by
  have h : (-(1 / 2 + 1 / (j : ℝ))) ≠ 0 := by
    have : (0 : ℝ) ≤ 1 / (j : ℝ) := by positivity
    exact ne_of_lt (by linarith)
  unfold psij
  rw [show (0 : ℝ) ^ 2 = 0 by norm_num, Real.zero_rpow h, mul_zero]

lemma psij_eq_zero_near (j : ℕ) (hsupp : ∀ y, Φ y ≠ 0 → a ≤ y ∧ y ≤ b) {x : ℝ}
    (hx : x ^ 2 * b < 1) : psij j Φ x = 0 := by
  by_cases hx0 : x = 0
  · rw [hx0]; exact psij_zero j Φ
  · have hpos : 0 < x ^ 2 := by positivity
    have : Φ ((x ^ 2)⁻¹) = 0 := by
      by_contra h
      have h2 := (hsupp _ h).2
      have h3 : (x ^ 2)⁻¹ * x ^ 2 ≤ b * x ^ 2 := mul_le_mul_of_nonneg_right h2 hpos.le
      rw [inv_mul_cancel₀ hpos.ne'] at h3
      linarith
    simp [psij, this]

lemma psij_eq_zero_far (j : ℕ) (ha : 0 < a) (hsupp : ∀ y, Φ y ≠ 0 → a ≤ y ∧ y ≤ b) {x : ℝ}
    (hx : 1 + 1 / a < |x|) : psij j Φ x = 0 := by
  have h1 : 1 < |x| := by
    have : 0 < 1 / a := div_pos one_pos ha
    linarith
  have hx2 : 1 / a < x ^ 2 := by
    rw [← sq_abs]
    nlinarith
  have hlt : (x ^ 2)⁻¹ < a := by
    rw [inv_lt_comm₀ (lt_trans (div_pos one_pos ha) hx2) ha]
    simpa using hx2
  have : Φ ((x ^ 2)⁻¹) = 0 := by
    by_contra h
    linarith [(hsupp _ h).1]
  simp [psij, this]

lemma psij_contDiff (j : ℕ) (hΦ : ContDiff ℝ ∞ Φ) (hsupp : ∀ y, Φ y ≠ 0 → a ≤ y ∧ y ≤ b) :
    ContDiff ℝ ∞ (psij j Φ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    have hopen : IsOpen {y : ℝ | y ^ 2 * b < 1} :=
      isOpen_lt (by fun_prop) continuous_const
    have : psij j Φ =ᶠ[nhds 0] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds (by simp)] with y hy using psij_eq_zero_near j hsupp hy
    exact contDiffAt_const.congr_of_eventuallyEq this
  · have h2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
    have hinv : ContDiffAt ℝ ∞ (fun y : ℝ => (y ^ 2)⁻¹) x :=
      (contDiffAt_id.pow 2).inv h2
    have hrp : ContDiffAt ℝ ∞ (fun y : ℝ => (y ^ 2) ^ (-(1 / 2 + 1 / (j : ℝ)))) x :=
      (contDiffAt_id.pow 2).rpow_const_of_ne h2
    exact (hΦ.contDiffAt.comp x hinv).mul hrp

lemma psij_hasCompactSupport (j : ℕ) (ha : 0 < a) (hsupp : ∀ y, Φ y ≠ 0 → a ≤ y ∧ y ≤ b) :
    HasCompactSupport (fun x => (psij j Φ x : ℂ)) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -(1 + 1 / a)) (b := 1 + 1 / a))
    (fun x hx => ?_)
  have : 1 + 1 / a < |x| := by
    simp only [Set.mem_Icc, not_and_or, not_le] at hx
    rcases hx with hx | hx
    · rw [lt_abs]; right; linarith
    · rw [lt_abs]; left; exact hx
  simp [psij_eq_zero_far j ha hsupp this]

/-- `ψ_j` as a Schwartz function. -/
noncomputable def psijS (j : ℕ) (hΦ : ContDiff ℝ ∞ Φ) (ha : 0 < a)
    (hsupp : ∀ y, Φ y ≠ 0 → a ≤ y ∧ y ≤ b) : 𝓢(ℝ, ℂ) :=
  (psij_hasCompactSupport j ha hsupp).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (psij_contDiff j hΦ hsupp))

lemma psijS_apply (j : ℕ) (hΦ : ContDiff ℝ ∞ Φ) (ha : 0 < a)
    (hsupp : ∀ y, Φ y ≠ 0 → a ≤ y ∧ y ≤ b) (x : ℝ) : psijS j hΦ ha hsupp x = (psij j Φ x : ℂ) :=
  rfl

/-- The change of variables `y = x⁻²`: `J_j(w) = 2 ∫_0^∞ ψ_j(x) cos(2πxw) dx`. -/
lemma Jphij_eq (j : ℕ) (Φ : ℝ → ℝ) (w : ℝ) :
    Jphij j Φ w = 2 * ∫ x in Set.Ioi 0, psij j Φ x * Real.cos (2 * Real.pi * x * w) := by
  unfold Jphij
  rw [← integral_comp_rpow_Ioi
    (fun y => Φ y * Real.cos (2 * Real.pi * w / Real.sqrt y) * y ^ (-(1 - 1 / (j : ℝ))))
    (show (-2 : ℝ) ≠ 0 by norm_num), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  have hx' : 0 < x := hx
  have h1 : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
    rw [Real.rpow_neg hx'.le, Real.rpow_two]
  have h3 : Real.sqrt (x ^ (-2 : ℝ)) = x⁻¹ := by
    rw [h1, Real.sqrt_inv, Real.sqrt_sq hx'.le]
  have h4 : (x ^ (-2 : ℝ)) ^ (-(1 - 1 / (j : ℝ))) = x ^ (2 - 2 / (j : ℝ)) := by
    rw [← Real.rpow_mul hx'.le]; congr 1; ring
  have h5 : (x ^ 2) ^ (-(1 / 2 + 1 / (j : ℝ))) = x ^ (-(1 + 2 / (j : ℝ))) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hx'.le]; congr 1; ring
  have h6 : x ^ ((-2 : ℝ) - 1) * x ^ (2 - 2 / (j : ℝ)) = x ^ (-(1 + 2 / (j : ℝ))) := by
    rw [← Real.rpow_add hx']; congr 1; ring
  simp only [smul_eq_mul]
  rw [h3, h4, div_inv_eq_mul]
  unfold psij
  rw [← h1, h5, ← h6, abs_of_neg (by norm_num : (-2 : ℝ) < 0)]
  ring_nf

/-- `𝓕ψ_j(w) = J_j(w)`. -/
lemma fourier_psijS (j : ℕ) (hΦ : ContDiff ℝ ∞ Φ) (ha : 0 < a)
    (hsupp : ∀ y, Φ y ≠ 0 → a ≤ y ∧ y ≤ b) (w : ℝ) :
    𝓕 (psijS j hΦ ha hsupp) w = (Jphij j Φ w : ℂ) := by
  set ψS := psijS j hΦ ha hsupp
  set g := psij j Φ
  have hE : 𝓕 ψS w = ∫ v, Complex.exp (↑(-2 * Real.pi * v * w) * Complex.I) • (g v : ℂ) := by
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
    rfl
  have hint : ∀ s : ℝ,
      Integrable (fun v : ℝ => Complex.exp (↑(s * v * w) * Complex.I) • (g v : ℂ)) := by
    intro s
    refine (ψS.integrable).norm.mono' ?_ (Filter.Eventually.of_forall (fun v => ?_))
    · exact (Continuous.smul (f := fun v : ℝ => Complex.exp (↑(s * v * w) * Complex.I))
        (by fun_prop) ψS.continuous).aestronglyMeasurable
    · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
      rfl
  have hsym : ∫ v, Complex.exp (↑(-2 * Real.pi * v * w) * Complex.I) • (g v : ℂ) =
      ∫ v, Complex.exp (↑(2 * Real.pi * v * w) * Complex.I) • (g v : ℂ) := by
    rw [← integral_neg_eq_self]
    congr 1
    funext v
    have hg : g (-v) = g v := psij_neg j Φ v
    rw [hg]
    congr 3
    push_cast
    ring
  have key : ∀ X : ℂ, Complex.exp (-X * Complex.I) + Complex.exp (X * Complex.I) =
      2 * Complex.cos X := fun X => by rw [Complex.two_cos]; ring
  have h2 : 2 * ∫ v, Complex.exp (↑(-2 * Real.pi * v * w) * Complex.I) • (g v : ℂ) =
      ∫ v, ((2 * (g v * Real.cos (2 * Real.pi * v * w)) : ℝ) : ℂ) := by
    rw [two_mul]
    nth_rewrite 2 [hsym]
    rw [← integral_add (hint _) (hint _)]
    congr 1
    funext v
    rw [smul_eq_mul, smul_eq_mul, ← add_mul]
    have e : ((-2 * Real.pi * v * w : ℝ) : ℂ) = -((2 * Real.pi * v * w : ℝ) : ℂ) := by
      push_cast; ring
    rw [e, key, ← Complex.ofReal_cos]
    push_cast
    ring
  have h3 : ∫ v, ((2 * (g v * Real.cos (2 * Real.pi * v * w)) : ℝ) : ℂ) =
      ((2 * (2 * ∫ x in Set.Ioi 0, g x * Real.cos (2 * Real.pi * x * w)) : ℝ) : ℂ) := by
    rw [integral_complex_ofReal, integral_const_mul]
    congr 2
    have habs := integral_comp_abs (f := fun y => g y * Real.cos (2 * Real.pi * y * w))
    rw [← habs]
    congr 1
    funext v
    rcases abs_cases v with ⟨hv, -⟩ | ⟨hv, -⟩
    · rw [hv]
    · simp only [hv, g, psij_neg]
      rw [show 2 * Real.pi * -v * w = -(2 * Real.pi * v * w) by ring, Real.cos_neg]
  rw [hE]
  have : ∫ v, Complex.exp (↑(-2 * Real.pi * v * w) * Complex.I) • (g v : ℂ) =
      ((2 * ∫ x in Set.Ioi 0, g x * Real.cos (2 * Real.pi * x * w) : ℝ) : ℂ) := by
    have := h2.trans h3
    push_cast at this ⊢
    linear_combination this / 2
  rw [this, Jphij_eq]

/-- The point mass at `y = (c/m)²` (zero unless `c ≥ 1`, `m ≥ 1`, `(m, c) = 1`). -/
noncomputable def massj (j : ℕ) (Φ : ℝ → ℝ) (c m : ℕ) : ℂ :=
  if h : c = 0 then 0 else
    haveI : NeZero c := ⟨h⟩
    if Nat.Coprime m c then
      Tj j c (m : ZMod c) * ((Φ ((c : ℝ) ^ 2 / (m : ℝ) ^ 2) /
        ((c : ℝ) ^ (1 - 2 / (j : ℝ)) * (m : ℝ) ^ (1 + 2 / (j : ℝ))) : ℝ) : ℂ)
    else 0

/-- The masses of the `c`-th block: `Σ_{m ≥ 1} = (3/π²) · massCj ψ_j c`. -/
lemma massesj_eq (j : ℕ) (hΦ : ContDiff ℝ ∞ Φ) (ha : 0 < a)
    (hsupp : ∀ y, Φ y ≠ 0 → a ≤ y ∧ y ≤ b) (c : ℕ) (hc : c ≠ 0) :
    ∑' m : ℕ, massj j Φ c m = (3 / Real.pi ^ 2 : ℂ) * massCj j (psijS j hΦ ha hsupp) c := by
  have : NeZero c := ⟨hc⟩
  set ψS := psijS j hΦ ha hsupp
  set F : ℤ → ℂ := fun m => if Nat.Coprime m.natAbs c then Bwj j c (m : ZMod c) * ψS ((m : ℝ) / c)
    else 0 with hFdef
  have hcpos : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hterm : ∀ m : ℕ, massj j Φ c m = (6 / Real.pi ^ 2 : ℂ) * Gtc c * F m := by
    intro m
    unfold massj
    rw [dif_neg hc]
    simp only [hFdef, Int.natAbs_natCast, Int.cast_natCast]
    split_ifs with hcop
    · rw [psijS_apply]
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · have h12 : (1 + 2 / (j : ℝ)) ≠ 0 := by
          have : (0 : ℝ) ≤ 2 / (j : ℝ) := by positivity
          exact ne_of_gt (by linarith)
        simp [psij_zero, Real.zero_rpow h12]
      · have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
        have hr : Φ ((c : ℝ) ^ 2 / (m : ℝ) ^ 2) /
            ((c : ℝ) ^ (1 - 2 / (j : ℝ)) * (m : ℝ) ^ (1 + 2 / (j : ℝ))) =
            psij j Φ ((m : ℝ) / c) / (c : ℝ) ^ 2 := by
          unfold psij
          rw [show (((m : ℝ) / c) ^ 2)⁻¹ = (c : ℝ) ^ 2 / (m : ℝ) ^ 2 by
            rw [← inv_pow, inv_div, div_pow]]
          have e1 : (((m : ℝ) / c) ^ 2) ^ (-(1 / 2 + 1 / (j : ℝ))) =
              (m : ℝ) ^ (-(1 + 2 / (j : ℝ))) * (c : ℝ) ^ (1 + 2 / (j : ℝ)) := by
            have em : (m : ℝ) ^ (2 * -(1 / 2 + 1 / (j : ℝ))) = (m : ℝ) ^ (-(1 + 2 / (j : ℝ))) := by
              congr 1; ring
            have ec : (c : ℝ) ^ (2 * -(1 / 2 + 1 / (j : ℝ))) = ((c : ℝ) ^ (1 + 2 / (j : ℝ)))⁻¹ := by
              rw [← Real.rpow_neg hcpos.le]; congr 1; ring
            rw [div_pow, Real.div_rpow (by positivity) (by positivity), ← Real.rpow_two (m : ℝ),
              ← Real.rpow_two (c : ℝ), ← Real.rpow_mul hmpos.le, ← Real.rpow_mul hcpos.le, em, ec,
              div_inv_eq_mul]
          have e2 : (c : ℝ) ^ (1 + 2 / (j : ℝ)) / (c : ℝ) ^ 2 =
              ((c : ℝ) ^ (1 - 2 / (j : ℝ)))⁻¹ := by
            rw [← Real.rpow_two (c : ℝ), ← Real.rpow_sub hcpos, ← Real.rpow_neg hcpos.le]
            congr 1; ring
          have e3 : (m : ℝ) ^ (-(1 + 2 / (j : ℝ))) = ((m : ℝ) ^ (1 + 2 / (j : ℝ)))⁻¹ :=
            Real.rpow_neg hmpos.le _
          have e2' : (c : ℝ) ^ (1 + 2 / (j : ℝ)) =
              (c : ℝ) ^ 2 * ((c : ℝ) ^ (1 - 2 / (j : ℝ)))⁻¹ := by
            rw [← e2]; field_simp
          have hc3 : (c : ℝ) ^ (1 - 2 / (j : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hcpos _).ne'
          have hm3 : (m : ℝ) ^ (1 + 2 / (j : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hmpos _).ne'
          rw [e1, e3, e2']
          field_simp
        rw [hr]
        unfold Tj
        push_cast
        field_simp
    · simp
  have hF : Summable F := by
    have hBw : ∀ r : ZMod c, ‖Bwj j c r‖ ≤ ∑ r : ZMod c, ‖Bwj j c r‖ := fun r =>
      Finset.single_le_sum (f := fun r => ‖Bwj j c r‖) (fun _ _ => norm_nonneg _) (mem_univ r)
    refine Summable.of_norm_bounded
      ((summable_norm_div ψS c).mul_left (∑ r : ZMod c, ‖Bwj j c r‖)) (fun m => ?_)
    simp only [hFdef]
    split_ifs
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hBw _) (norm_nonneg _)
    · simp only [norm_zero]; positivity
  have hF0 : F 0 = 0 := by
    simp only [hFdef]; split_ifs
    · rw [psijS_apply]; simp [psij_zero]
    · rfl
  have hFeven : ∀ n : ℕ, F (-((n : ℤ) + 1)) = F ((n + 1 : ℕ) : ℤ) := by
    intro n
    have hn : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    simp only [hFdef, Int.natAbs_neg, hn, Int.natAbs_natCast]
    split_ifs
    · rw [psijS_apply, psijS_apply]
      have : (((-((n + 1 : ℕ) : ℤ)) : ℤ) : ℝ) / c = -((((n + 1 : ℕ) : ℤ) : ℝ) / c) := by
        push_cast; ring
      rw [this, psij_neg]
      congr 1
      rw [Int.cast_neg, Bwj_neg]
    · rfl
  have hs1 : Summable (fun n : ℕ => F n) := hF.comp_injective Nat.cast_injective
  have hs2 : Summable (fun n : ℕ => F ((n + 1 : ℕ) : ℤ)) :=
    hF.comp_injective (fun x y h => by simpa using h)
  have hhalf : ∑' n : ℕ, F n = (1 / 2 : ℂ) * ∑' m : ℤ, F m := by
    rw [← tsum_nat_add_neg_add_one hF]
    simp_rw [hFeven]
    rw [Summable.tsum_add hs1 hs2]
    have hz := hs1.tsum_eq_zero_add
    simp only [Nat.cast_zero, hF0, zero_add] at hz
    rw [← hz]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left, hhalf]
  unfold massCj
  rw [dif_neg hc]
  field_simp
  ring

/-- **Theorem B for odd `j`.** For smooth `Φ` supported in `[a, b]`, `0 < a`: the blocks
`Σ_{m ≥ 1, (m,c)=1} T_j(c; m) Φ(c²/m²)/(c^{1−2/j} m^{1+2/j})` are absolutely summable over `c`, and
their sum is `(2ζ(2))⁻¹ Σ_t f_j(t) J_j(t)`. -/
theorem theoremBj {j : ℕ} (hj : Odd j) (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ ∞ Φ) {a b : ℝ} (ha : 0 < a)
    (hsupp : ∀ y, Φ y ≠ 0 → a ≤ y ∧ y ≤ b) :
    Summable (fun c => ‖∑' m : ℕ, massj j Φ c m‖) ∧
      HasSum (fun c => ∑' m : ℕ, massj j Φ c m)
        (1 / (2 * ((Real.pi : ℂ) ^ 2 / 6)) * ∑' t : ℤ, fj j t * (Jphij j Φ t : ℂ)) := by
  set ψS := psijS j hΦ ha hsupp
  obtain ⟨hs, hh⟩ := theoremBj_schwartz hj ψS
  have he : (fun c => ∑' m : ℕ, massj j Φ c m) =
      fun c => (3 / Real.pi ^ 2 : ℂ) * massCj j ψS c := by
    funext c
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp [massj, massCj]
    · exact massesj_eq j hΦ ha hsupp c hc.ne'
  rw [he]
  refine ⟨?_, ?_⟩
  · exact (hs.mul_left ‖(3 / Real.pi ^ 2 : ℂ)‖).congr fun c => by
      rw [congrFun he c, norm_mul]
  · have hL : (1 / (2 * ((Real.pi : ℂ) ^ 2 / 6))) * ∑' t : ℤ, fj j t * (Jphij j Φ t : ℂ) =
        (3 / Real.pi ^ 2 : ℂ) * ∑' t : ℤ, 𝓕 ψS t * fj j t := by
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      congr 1
      · field_simp; ring
      · congr 1; funext t; rw [fourier_psijS j hΦ ha hsupp]; ring
    rw [hL]
    exact hh.mul_left _

end TheoremB

end OddMurmurations
