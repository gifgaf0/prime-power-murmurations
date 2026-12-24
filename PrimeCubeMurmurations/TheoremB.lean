import PrimeCubeMurmurations.Global

/-!
# Theorem B: the limit as a sum of point masses

* `poisson_weighted`: for a Schwartz function `f` and `c ≥ 1`,
  `Σ_{m ∈ ℤ, (m, c) = 1} B(c; m) f(m/c) = Σ_t 𝓕f(t) R_c(t)`.
* `theoremB_schwartz`: `Σ_c G̃(c) Σ_{(m,c)=1} B(c; m) f(m/c)` converges absolutely (in `c`) to
  `Σ_t 𝓕f(t) f₃(t)`.
* `theoremB`: for smooth `Φ` supported in `[a, b] ⊂ (0, ∞)`, with
  `J(t) = ∫_0^∞ Φ(y) cos(2πt/√y) y^{−2/3} dy` and `T₃(c; m) = B(c; m) c² G̃(c)/ζ(2)`,
  `(2ζ(2))⁻¹ Σ_t f₃(t) J(t) = Σ_c Σ_{m ≥ 1, (m,c)=1} T₃(c; m) Φ(c²/m²)/(c^{1/3} m^{5/3})`,
  the series over `c` converging absolutely.
-/

open Finset

namespace CubeMurmurations

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open scoped SchwartzMap FourierTransform

section Poisson

def resEquiv (c : ℕ) [NeZero c] : ZMod c × ℤ ≃ ℤ where
  toFun p := (p.1.val : ℤ) + c * p.2
  invFun m := ((m : ZMod c), m / c)
  left_inv p := by
    obtain ⟨r, n⟩ := p
    have hc : (0 : ℤ) < c := by exact_mod_cast NeZero.pos c
    have hr : (r.val : ℤ) < c := by exact_mod_cast r.val_lt
    ext
    · push_cast; simp
    · simp only
      rw [Int.add_mul_ediv_left _ _ hc.ne', Int.ediv_eq_zero_of_lt (by positivity) hr, zero_add]
  right_inv m := by
    simp only
    rw [ZMod.val_intCast]
    linarith [Int.emod_add_ediv_mul m (c : ℤ)]

noncomputable def scaleCLE (c : ℕ) [NeZero c] : ℝ ≃L[ℝ] ℝ :=
  (LinearEquiv.smulOfNeZero ℝ ℝ ((c : ℝ)⁻¹)
    (inv_ne_zero (by exact_mod_cast NeZero.ne c))).toContinuousLinearEquiv

lemma summable_norm_int (g : 𝓢(ℝ, ℂ)) : Summable (fun m : ℤ => ‖g m‖) := by
  have h := (g.isBigO_cocompact_rpow (-2)).norm_left.comp_tendsto Int.tendsto_coe_cofinite
  refine summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two) ?_
  simpa [Function.comp_def, Real.norm_eq_abs] using h

lemma summable_norm_div (f : 𝓢(ℝ, ℂ)) (c : ℕ) [NeZero c] :
    Summable (fun m : ℤ => ‖f ((m : ℝ) / c)‖) := by
  have := summable_norm_int (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleCLE c) f)
  simpa [scaleCLE, div_eq_inv_mul] using this

lemma isUnit_intCast_iff (c : ℕ) (m : ℤ) : IsUnit (m : ZMod c) ↔ Nat.Coprime m.natAbs c := by
  rcases Int.natAbs_eq m with h | h
  · rw [h]; simp only [Int.cast_natCast, Int.natAbs_natCast]
    exact ZMod.isUnit_iff_coprime _ _
  · rw [h]; simp only [Int.cast_neg, Int.cast_natCast, IsUnit.neg_iff, Int.natAbs_neg,
      Int.natAbs_natCast]
    exact ZMod.isUnit_iff_coprime _ _

lemma sum_isUnit {R : Type*} [CommRing R] [Fintype R] [Fintype Rˣ]
    [DecidablePred (IsUnit : R → Prop)] (F : R → ℂ) :
    ∑ r, (if IsUnit r then F r else 0) = ∑ a : Rˣ, F a := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun a _ => (a : R)) (fun a _ => by simp) (fun a _ b _ h => Units.ext h)
    (fun r hr => ⟨(Finset.mem_filter.mp hr).2.unit, Finset.mem_univ _, by simp⟩) (fun a _ => rfl)

lemma fourier_eq_std (c : ℕ) [NeZero c] (a : (ZMod c)ˣ) (t : ℤ) :
    fourier t ((((a : ZMod c).val : ℝ) / c : ℝ) : UnitAddCircle) =
      ZMod.stdAddChar ((a : ZMod c) * (t : ZMod c)) := by
  have h : (a : ZMod c) * (t : ZMod c) = ((((a : ZMod c).val : ℤ) * t : ℤ) : ZMod c) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [h, ZMod.stdAddChar_coe, fourier_coe_apply]
  congr 1
  push_cast
  ring

/-- The weight `B(c; r) = φ(c)⁻¹ Σ_b S(r² b³, 1; c)` for the standard character. -/
noncomputable def Bw (c : ℕ) [NeZero c] (r : ZMod c) : ℂ :=
  Bsum (ZMod.stdAddChar (N := c)) 3 r / (Nat.totient c : ℂ)

lemma Bw_neg (c : ℕ) [NeZero c] (r : ZMod c) : Bw c (-r) = Bw c r := by
  unfold Bw Bsum; simp

lemma Rc_eq_Bw (t : ℤ) (c : ℕ) [NeZero c] :
    Rc t c = ∑ a : (ZMod c)ˣ, Bw c a * ZMod.stdAddChar ((a : ZMod c) * (t : ZMod c)) := by
  rw [Rc_eq]
  unfold Rsum Bw
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- **Weighted Poisson summation over reduced residues.** -/
theorem poisson_weighted (f : 𝓢(ℝ, ℂ)) (c : ℕ) [NeZero c] :
    ∑' m : ℤ, (if Nat.Coprime m.natAbs c then Bw c (m : ZMod c) * f ((m : ℝ) / c) else 0) =
      ∑' t : ℤ, 𝓕 f t * Rc t c := by
  classical
  set G : ℤ → ℂ := fun m => if Nat.Coprime m.natAbs c then Bw c (m : ZMod c) * f ((m : ℝ) / c)
    else 0 with hGdef
  have hBw : ∀ r : ZMod c, ‖Bw c r‖ ≤ ∑ r : ZMod c, ‖Bw c r‖ := fun r =>
    Finset.single_le_sum (f := fun r => ‖Bw c r‖) (fun _ _ => norm_nonneg _) (mem_univ r)
  have hG : Summable G := by
    refine Summable.of_norm_bounded ((summable_norm_div f c).mul_left (∑ r : ZMod c, ‖Bw c r‖))
      (fun m => ?_)
    simp only [hGdef]
    split_ifs
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hBw _) (norm_nonneg _)
    · simp only [norm_zero]; positivity
  have hc : (c : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne c
  have he : ∀ p : ZMod c × ℤ, G (resEquiv c p) =
      if IsUnit p.1 then Bw c p.1 * f (((p.1.val : ℝ) / c) + p.2) else 0 := by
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
  have hite : ∀ r : ZMod c, (∑' n : ℤ, if IsUnit r then Bw c r * f (((r.val : ℝ) / c) + n)
      else 0) = if IsUnit r then Bw c r * ∑' n : ℤ, f (((r.val : ℝ) / c) + n) else 0 := by
    intro r; split_ifs
    · exact tsum_mul_left
    · simp
  simp_rw [hite]
  rw [sum_isUnit (fun r : ZMod c => Bw c r * ∑' n : ℤ, f (((r.val : ℝ) / c) + n))]
  simp_rw [SchwartzMap.tsum_eq_tsum_fourier f, fourier_eq_std]
  have hsum : Summable (fun t : ℤ => ‖𝓕 f t‖) := summable_norm_int (𝓕 f)
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun a _ => ?_)]
  · congr 1
    funext t
    rw [Rc_eq_Bw, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  · refine Summable.of_norm_bounded (hsum.mul_left ‖Bw c a‖) (fun t => ?_)
    rw [norm_mul, norm_mul, norm_std, mul_one]

end Poisson

section Assembly

/-- The `c`-th block of point masses paired with `f`: `G̃(c) Σ_{(m,c)=1} B(c; m) f(m/c)`. -/
noncomputable def massC (f : 𝓢(ℝ, ℂ)) (c : ℕ) : ℂ :=
  if h : c = 0 then 0 else
    haveI : NeZero c := ⟨h⟩
    Gtc c * ∑' m : ℤ, (if Nat.Coprime m.natAbs c then Bw c (m : ZMod c) * f ((m : ℝ) / c) else 0)

lemma massC_eq (f : 𝓢(ℝ, ℂ)) (c : ℕ) : massC f c = ∑' t : ℤ, 𝓕 f t * W t c := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp [massC, W_zero]
  have : NeZero c := ⟨hc.ne'⟩
  unfold massC
  rw [dif_neg hc.ne', poisson_weighted f c, ← tsum_mul_left]
  congr 1
  funext t
  unfold W
  ring

/-- **Theorem B (Poisson form).** For every Schwartz function `f`, the blocks
`G̃(c) Σ_{(m, c) = 1} B(c; m) f(m/c)` are absolutely summable over `c` and sum to
`Σ_t 𝓕f(t) f₃(t)`. -/
theorem theoremB_schwartz (f : 𝓢(ℝ, ℂ)) :
    Summable (fun c => ‖massC f c‖) ∧ HasSum (massC f) (∑' t : ℤ, 𝓕 f t * f3 t) := by
  have hF := summable_norm_int (𝓕 f)
  set K : ℤ × ℕ → ℂ := fun p => 𝓕 f p.1 * W p.1 p.2 with hK
  have hKn : Summable (fun p => ‖K p‖) := by
    refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun t => ?_, ?_⟩
    · simp only [hK, norm_mul]
      exact (theoremD t).1.mul_left _
    · refine Summable.of_nonneg_of_le (fun t => tsum_nonneg fun _ => norm_nonneg _)
        (fun t => ?_) (hF.mul_right C0)
      simp only [hK, norm_mul]
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (theoremD t).2.1 (norm_nonneg _)
  have hKs : Summable K := hKn.of_norm
  have hswap : Summable (fun q : ℕ × ℤ => ‖K q.swap‖) := hKn.prod_symm
  have hc : Summable (fun c : ℕ => ∑' t : ℤ, ‖K (t, c)‖) :=
    ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hswap).2
  have hmass : Summable (fun c => ‖massC f c‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun c => ?_) hc
    rw [massC_eq]
    refine (norm_tsum_le_tsum_norm ?_)
    exact ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hswap).1 c
  refine ⟨hmass, ?_⟩
  have hval : ∑' c, massC f c = ∑' t : ℤ, 𝓕 f t * f3 t := by
    simp_rw [massC_eq]
    have := Summable.tsum_comm (f := fun (t : ℤ) (c : ℕ) => 𝓕 f t * W t c) hKs
    rw [this]
    congr 1
    funext t
    unfold f3
    rw [tsum_mul_left]
  rw [← hval]
  exact hmass.of_norm.hasSum

end Assembly

/-!
### Theorem B in the paper's form

`ψ₃(x) = Φ(x⁻²) (x²)^{−5/6}` (so `ψ₃(x) = Φ(x⁻²) x^{−5/3}` for `x > 0`, extended evenly), and
`J(t) = ∫_0^∞ Φ(y) cos(2πt/√y) y^{−2/3} dy = 𝓕ψ₃(t)`.
-/

section TheoremB

open MeasureTheory
open scoped ContDiff

/-- `ψ₃(x) = Φ(x⁻²) (x²)^{−5/6}`. -/
noncomputable def psi3 (Φ : ℝ → ℝ) (x : ℝ) : ℝ := Φ ((x ^ 2)⁻¹) * (x ^ 2) ^ (-5 / 6 : ℝ)

/-- `J(t) = ∫_0^∞ Φ(y) cos(2πt/√y) y^{−2/3} dy`. -/
noncomputable def Jphi (Φ : ℝ → ℝ) (w : ℝ) : ℝ :=
  ∫ y in Set.Ioi 0, Φ y * Real.cos (2 * Real.pi * w / Real.sqrt y) * y ^ (-2 / 3 : ℝ)

/-- `T₃(c; m) = B(c; m) c² G̃(c)/ζ(2)`, with `ζ(2) = π²/6`. -/
noncomputable def T3 (c : ℕ) [NeZero c] (m : ZMod c) : ℂ :=
  Bw c m * (c : ℂ) ^ 2 * Gtc c / ((Real.pi : ℂ) ^ 2 / 6)

variable {Φ : ℝ → ℝ} {a b : ℝ}

lemma psi3_neg (Φ : ℝ → ℝ) (x : ℝ) : psi3 Φ (-x) = psi3 Φ x := by
  simp [psi3]

lemma psi3_eq_zero_near (hsupp : ∀ y, Φ y ≠ 0 → a ≤ y ∧ y ≤ b) {x : ℝ} (hx : x ^ 2 * b < 1) :
    psi3 Φ x = 0 := by
  by_cases hx0 : x = 0
  · simp [psi3, hx0]
  · have hpos : 0 < x ^ 2 := by positivity
    have : Φ ((x ^ 2)⁻¹) = 0 := by
      by_contra h
      have h2 := (hsupp _ h).2
      have h3 : (x ^ 2)⁻¹ * x ^ 2 ≤ b * x ^ 2 := mul_le_mul_of_nonneg_right h2 hpos.le
      rw [inv_mul_cancel₀ hpos.ne'] at h3
      linarith
    simp [psi3, this]

lemma psi3_eq_zero_far (ha : 0 < a) (hsupp : ∀ y, Φ y ≠ 0 → a ≤ y ∧ y ≤ b) {x : ℝ}
    (hx : 1 + 1 / a < |x|) : psi3 Φ x = 0 := by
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
  simp [psi3, this]

lemma psi3_contDiff (hΦ : ContDiff ℝ ∞ Φ) (hsupp : ∀ y, Φ y ≠ 0 → a ≤ y ∧ y ≤ b) :
    ContDiff ℝ ∞ (psi3 Φ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    have hopen : IsOpen {y : ℝ | y ^ 2 * b < 1} :=
      isOpen_lt (by fun_prop) continuous_const
    have : psi3 Φ =ᶠ[nhds 0] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds (by simp)] with y hy using psi3_eq_zero_near hsupp hy
    exact contDiffAt_const.congr_of_eventuallyEq this
  · have h2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
    have hinv : ContDiffAt ℝ ∞ (fun y : ℝ => (y ^ 2)⁻¹) x :=
      (contDiffAt_id.pow 2).inv h2
    have hrp : ContDiffAt ℝ ∞ (fun y : ℝ => (y ^ 2) ^ (-5 / 6 : ℝ)) x :=
      (contDiffAt_id.pow 2).rpow_const_of_ne h2
    exact (hΦ.contDiffAt.comp x hinv).mul hrp

lemma psi3_hasCompactSupport (ha : 0 < a) (hsupp : ∀ y, Φ y ≠ 0 → a ≤ y ∧ y ≤ b) :
    HasCompactSupport (fun x => (psi3 Φ x : ℂ)) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -(1 + 1 / a)) (b := 1 + 1 / a))
    (fun x hx => ?_)
  have : 1 + 1 / a < |x| := by
    simp only [Set.mem_Icc, not_and_or, not_le] at hx
    rcases hx with hx | hx
    · rw [lt_abs]; right; linarith
    · rw [lt_abs]; left; exact hx
  simp [psi3_eq_zero_far ha hsupp this]

/-- `ψ₃` as a Schwartz function. -/
noncomputable def psi3S (hΦ : ContDiff ℝ ∞ Φ) (ha : 0 < a)
    (hsupp : ∀ y, Φ y ≠ 0 → a ≤ y ∧ y ≤ b) : 𝓢(ℝ, ℂ) :=
  (psi3_hasCompactSupport ha hsupp).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (psi3_contDiff hΦ hsupp))

lemma psi3S_apply (hΦ : ContDiff ℝ ∞ Φ) (ha : 0 < a) (hsupp : ∀ y, Φ y ≠ 0 → a ≤ y ∧ y ≤ b)
    (x : ℝ) : psi3S hΦ ha hsupp x = (psi3 Φ x : ℂ) := rfl

/-- The change of variables `y = x⁻²`: `J(w) = 2 ∫_0^∞ ψ₃(x) cos(2πxw) dx`. -/
lemma Jphi_eq (Φ : ℝ → ℝ) (w : ℝ) :
    Jphi Φ w = 2 * ∫ x in Set.Ioi 0, psi3 Φ x * Real.cos (2 * Real.pi * x * w) := by
  unfold Jphi
  rw [← integral_comp_rpow_Ioi
    (fun y => Φ y * Real.cos (2 * Real.pi * w / Real.sqrt y) * y ^ (-2 / 3 : ℝ))
    (show (-2 : ℝ) ≠ 0 by norm_num), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  have hx' : 0 < x := hx
  have h1 : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
    rw [Real.rpow_neg hx'.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h3 : Real.sqrt (x ^ (-2 : ℝ)) = x⁻¹ := by
    rw [h1, Real.sqrt_inv, Real.sqrt_sq hx'.le]
  have h4 : (x ^ (-2 : ℝ)) ^ (-2 / 3 : ℝ) = x ^ (4 / 3 : ℝ) := by
    rw [← Real.rpow_mul hx'.le]; norm_num
  have h5 : (x ^ 2) ^ (-5 / 6 : ℝ) = x ^ (-5 / 3 : ℝ) := by
    rw [show (x ^ 2) = x ^ (2 : ℝ) by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast], ← Real.rpow_mul hx'.le]; norm_num
  have h6 : x ^ ((-2 : ℝ) - 1) * x ^ (4 / 3 : ℝ) = x ^ (-5 / 3 : ℝ) := by
    rw [← Real.rpow_add hx']; norm_num
  simp only [smul_eq_mul]
  rw [h3, h4, div_inv_eq_mul]
  unfold psi3
  rw [← h1, h5, ← h6, abs_of_neg (by norm_num : (-2 : ℝ) < 0)]
  ring_nf

/-- `𝓕ψ₃(w) = J(w)`. -/
lemma fourier_psi3S (hΦ : ContDiff ℝ ∞ Φ) (ha : 0 < a) (hsupp : ∀ y, Φ y ≠ 0 → a ≤ y ∧ y ≤ b)
    (w : ℝ) : 𝓕 (psi3S hΦ ha hsupp) w = (Jphi Φ w : ℂ) := by
  set ψS := psi3S hΦ ha hsupp
  set g := psi3 Φ
  have hE : 𝓕 ψS w = ∫ v, Complex.exp (↑(-2 * Real.pi * v * w) * Complex.I) • (g v : ℂ) := by
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
    rfl
  have hint : ∀ s : ℝ, Integrable (fun v : ℝ => Complex.exp (↑(s * v * w) * Complex.I) • (g v : ℂ)) := by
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
    have hg : g (-v) = g v := psi3_neg Φ v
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
    · simp only [hv, g, psi3_neg]
      rw [show 2 * Real.pi * -v * w = -(2 * Real.pi * v * w) by ring, Real.cos_neg]
  rw [hE]
  have : ∫ v, Complex.exp (↑(-2 * Real.pi * v * w) * Complex.I) • (g v : ℂ) =
      ((2 * ∫ x in Set.Ioi 0, g x * Real.cos (2 * Real.pi * x * w) : ℝ) : ℂ) := by
    have := h2.trans h3
    push_cast at this ⊢
    linear_combination this / 2
  rw [this, Jphi_eq]

/-- The point mass at `y = (c/m)²` (zero unless `c ≥ 1`, `m ≥ 1`, `(m, c) = 1`). -/
noncomputable def mass3 (Φ : ℝ → ℝ) (c m : ℕ) : ℂ :=
  if h : c = 0 then 0 else
    haveI : NeZero c := ⟨h⟩
    if Nat.Coprime m c then
      T3 c (m : ZMod c) * ((Φ ((c : ℝ) ^ 2 / (m : ℝ) ^ 2) /
        ((c : ℝ) ^ (1 / 3 : ℝ) * (m : ℝ) ^ (5 / 3 : ℝ)) : ℝ) : ℂ)
    else 0

/-- The masses of the `c`-th block: `Σ_{m ≥ 1} = (3/π²) · massC ψ₃ c`. -/
lemma masses3_eq (hΦ : ContDiff ℝ ∞ Φ) (ha : 0 < a) (hsupp : ∀ y, Φ y ≠ 0 → a ≤ y ∧ y ≤ b)
    (c : ℕ) (hc : c ≠ 0) :
    ∑' m : ℕ, mass3 Φ c m = (3 / Real.pi ^ 2 : ℂ) * massC (psi3S hΦ ha hsupp) c := by
  have : NeZero c := ⟨hc⟩
  set ψS := psi3S hΦ ha hsupp
  set F : ℤ → ℂ := fun m => if Nat.Coprime m.natAbs c then Bw c (m : ZMod c) * ψS ((m : ℝ) / c)
    else 0 with hFdef
  have hcpos : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hterm : ∀ m : ℕ, mass3 Φ c m = (6 / Real.pi ^ 2 : ℂ) * Gtc c * F m := by
    intro m
    unfold mass3
    rw [dif_neg hc]
    simp only [hFdef, Int.natAbs_natCast, Int.cast_natCast]
    split_ifs with hcop
    · rw [psi3S_apply]
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [psi3]
      · have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
        have hr : Φ ((c : ℝ) ^ 2 / (m : ℝ) ^ 2) / ((c : ℝ) ^ (1 / 3 : ℝ) * (m : ℝ) ^ (5 / 3 : ℝ)) =
            psi3 Φ ((m : ℝ) / c) / (c : ℝ) ^ 2 := by
          unfold psi3
          rw [show (((m : ℝ) / c) ^ 2)⁻¹ = (c : ℝ) ^ 2 / (m : ℝ) ^ 2 by
            rw [← inv_pow, inv_div, div_pow]]
          have e1 : (((m : ℝ) / c) ^ 2) ^ (-5 / 6 : ℝ) =
              (m : ℝ) ^ (-5 / 3 : ℝ) * (c : ℝ) ^ (5 / 3 : ℝ) := by
            rw [div_pow, Real.div_rpow (by positivity) (by positivity),
              show ((m : ℝ) ^ 2) = (m : ℝ) ^ (2 : ℝ) by norm_cast,
              show ((c : ℝ) ^ 2) = (c : ℝ) ^ (2 : ℝ) by norm_cast,
              ← Real.rpow_mul hmpos.le, ← Real.rpow_mul hcpos.le, div_eq_mul_inv,
              ← Real.rpow_neg hcpos.le]
            norm_num
          have e2 : (c : ℝ) ^ (5 / 3 : ℝ) / (c : ℝ) ^ 2 = ((c : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by
            rw [show ((c : ℝ) ^ 2) = (c : ℝ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub hcpos,
              ← Real.rpow_neg hcpos.le]
            norm_num
          have e3 : (m : ℝ) ^ (-5 / 3 : ℝ) = ((m : ℝ) ^ (5 / 3 : ℝ))⁻¹ := by
            rw [← Real.rpow_neg hmpos.le]; norm_num
          have e2' : (c : ℝ) ^ (5 / 3 : ℝ) = (c : ℝ) ^ 2 * ((c : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by
            rw [← e2]; field_simp
          have hc3 : (c : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hcpos _).ne'
          have hm3 : (m : ℝ) ^ (5 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hmpos _).ne'
          rw [e1, e3, e2']
          field_simp
        rw [hr]
        unfold T3
        push_cast
        field_simp
    · simp
  have hF : Summable F := by
    have hBw : ∀ r : ZMod c, ‖Bw c r‖ ≤ ∑ r : ZMod c, ‖Bw c r‖ := fun r =>
      Finset.single_le_sum (f := fun r => ‖Bw c r‖) (fun _ _ => norm_nonneg _) (mem_univ r)
    refine Summable.of_norm_bounded ((summable_norm_div ψS c).mul_left (∑ r : ZMod c, ‖Bw c r‖))
      (fun m => ?_)
    simp only [hFdef]
    split_ifs
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hBw _) (norm_nonneg _)
    · simp only [norm_zero]; positivity
  have hF0 : F 0 = 0 := by
    simp only [hFdef]; split_ifs
    · rw [psi3S_apply]; simp [psi3]
    · rfl
  have hFeven : ∀ n : ℕ, F (-((n : ℤ) + 1)) = F ((n + 1 : ℕ) : ℤ) := by
    intro n
    have hn : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    simp only [hFdef, Int.natAbs_neg, hn, Int.natAbs_natCast]
    split_ifs
    · rw [psi3S_apply, psi3S_apply]
      have : (((-((n + 1 : ℕ) : ℤ)) : ℤ) : ℝ) / c = -((((n + 1 : ℕ) : ℤ) : ℝ) / c) := by
        push_cast; ring
      rw [this, psi3_neg]
      congr 1
      rw [Int.cast_neg, Bw_neg]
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
  unfold massC
  rw [dif_neg hc]
  field_simp
  ring

/-- **Theorem B.** For smooth `Φ` supported in `[a, b]`, `0 < a`: the blocks
`Σ_{m ≥ 1, (m,c)=1} T₃(c; m) Φ(c²/m²)/(c^{1/3} m^{5/3})` are absolutely summable over `c`, and
`Σ_c Σ_m T₃(c; m) Φ(c²/m²)/(c^{1/3} m^{5/3}) = (2ζ(2))⁻¹ Σ_t f₃(t) J(t)`. -/
theorem theoremB (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ ∞ Φ) {a b : ℝ} (ha : 0 < a)
    (hsupp : ∀ y, Φ y ≠ 0 → a ≤ y ∧ y ≤ b) :
    Summable (fun c => ‖∑' m : ℕ, mass3 Φ c m‖) ∧
      HasSum (fun c => ∑' m : ℕ, mass3 Φ c m)
        (1 / (2 * ((Real.pi : ℂ) ^ 2 / 6)) * ∑' t : ℤ, f3 t * (Jphi Φ t : ℂ)) := by
  set ψS := psi3S hΦ ha hsupp
  obtain ⟨hs, hh⟩ := theoremB_schwartz ψS
  have he : (fun c => ∑' m : ℕ, mass3 Φ c m) = fun c => (3 / Real.pi ^ 2 : ℂ) * massC ψS c := by
    funext c
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp [mass3, massC]
    · exact masses3_eq hΦ ha hsupp c hc.ne'
  rw [he]
  refine ⟨?_, ?_⟩
  · exact (hs.mul_left ‖(3 / Real.pi ^ 2 : ℂ)‖).congr fun c => by
      rw [congrFun he c, norm_mul]
  · have hL : (1 / (2 * ((Real.pi : ℂ) ^ 2 / 6))) * ∑' t : ℤ, f3 t * (Jphi Φ t : ℂ) =
        (3 / Real.pi ^ 2 : ℂ) * ∑' t : ℤ, 𝓕 ψS t * f3 t := by
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      congr 1
      · field_simp; ring
      · congr 1; funext t; rw [fourier_psi3S hΦ ha hsupp]; ring
    rw [hL]
    exact hh.mul_left _

end TheoremB

end CubeMurmurations
