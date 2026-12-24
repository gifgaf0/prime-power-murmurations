import OddPowerMurmurations.PerPrimeOdd
import OddPowerMurmurations.AveragedSeriesOdd
import PrimeCubeMurmurations.Reductions

/-!
# The per-prime reductions of Section 6 (items 1–3) at `p^d`, `d` odd

The cubes file `Reductions` with `p³` replaced by `p^d`: starting from Proposition 7 at `p^d`
(`prop7j`), the per-prime value `V_d(p)` is reduced to
`(2ζ(2)Ĥ₀(0))⁻¹ Σ_{|t| ≤ T} F_M(t, p) cos((K−1)t/2p^{d/2}) Ĥ₀(σt/2p^{d/2})`, where
`F_M(t, p) = Σ_n a_{t²−4p^d}(n) n⁻¹ e^{−n/M}` (`SMj`):
1. truncate `t` to `|t| ≤ T`; 2. linearize the phase; 3. truncate `L(1, Δ)` by `TruncationGRH`.
The scale is `p^{d/2} ≍ K` as before, so every error term is the one of the cubes file:
`prop7j_reduced` has the same bound `O((T+1)K^{2ε}(T³/K² + 1/K + M^{−1/2+ε}) + K^{−A})`.
`TruncationGRH`, `arcsin_bounds`, the Lipschitz and decay bounds for `Ĥ₀` and `term_lin` are reused.
-/

open scoped ContDiff
open Finset MeasureTheory CubeMurmurations

namespace OddMurmurations

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false

variable (d : ℕ)

/-! ## The three reductions at a single prime -/

section Reduce

variable (H0 : ℝ → ℝ) (K : ℕ) (σ : ℝ) (Lv : ℤ → ℝ)

/-- `y_t = t / 2p^{d/2}`. -/
noncomputable def ytj (p : ℕ) (t : ℤ) : ℝ := (t : ℝ) / (2 * Pj d p)

/-- The sum of Proposition 7 restricted to `|t| ≤ T`. -/
noncomputable def SsumTj (p T : ℕ) : ℝ :=
  ∑ t ∈ (tsetj d p).filter (fun t => |t| ≤ (T : ℤ)), Lv (t ^ 2 - 4 * (p : ℤ) ^ d) *
    Real.cos (((K : ℝ) - 1) * phitj d p t) * Hr H0 (σ * phitj d p t)

/-- The truncated sum with linearized phase. -/
noncomputable def SlinTj (p T : ℕ) : ℝ :=
  ∑ t ∈ Icc (-(T : ℤ)) T, Lv (t ^ 2 - 4 * (p : ℤ) ^ d) *
    (Real.cos (((K : ℝ) - 1) * ytj d p t) * Hr H0 (σ * ytj d p t))

/-- The reduced per-prime sum, with `L(1, Δ)` replaced by its truncated series `SM`. -/
noncomputable def mainPj (p T : ℕ) (M : ℝ) : ℂ :=
  ∑ t ∈ Icc (-(T : ℤ)) T, SMj d t p M *
    ((Real.cos (((K : ℝ) - 1) * ytj d p t) * Hr H0 (σ * ytj d p t) : ℝ) : ℂ)

end Reduce

lemma Pj_pos {p : ℕ} (hp : p.Prime) : 0 < Pj d p :=
  Real.sqrt_pos.mpr (by have := hp.pos; positivity)

lemma Deltaj_neg {p : ℕ} {t : ℤ} (ht : t ^ 2 < 4 * (p : ℤ) ^ d) : t ^ 2 - 4 * (p : ℤ) ^ d < 0 := by
  linarith

lemma abs_Deltaj_le {p : ℕ} {t : ℤ} (ht : t ^ 2 < 4 * (p : ℤ) ^ d) :
    |((t ^ 2 - 4 * (p : ℤ) ^ d : ℤ) : ℝ)| ≤ 4 * Pj d p ^ 2 := by
  have h : ((t ^ 2 - 4 * (p : ℤ) ^ d : ℤ) : ℝ) < 0 := by exact_mod_cast Deltaj_neg d ht
  rw [abs_of_neg h, Pj_sq]; push_cast; nlinarith [sq_nonneg (t : ℝ)]

/-- For `T < 2p^{3/2}`, the integers `|t| ≤ T` all lie in `tsetj d p`. -/
lemma tsetj_filter_eq {p : ℕ} (hp : p.Prime) (T : ℕ) (hT : (T : ℝ) < 2 * Pj d p) :
    (tsetj d p).filter (fun t => |t| ≤ (T : ℤ)) = Icc (-(T : ℤ)) T := by
  ext t
  simp only [Finset.mem_filter, tsetj, Finset.mem_Icc]
  constructor
  · rintro ⟨_, h⟩; exact abs_le.mp h
  · rintro ⟨h1, h2⟩
    have hT2 : ((T : ℤ) : ℝ) ^ 2 < 4 * ((p : ℤ) : ℝ) ^ d := by
      have := Pj_sq (d := d) p
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) T]
    have hT2' : (T : ℤ) ^ 2 < 4 * (p : ℤ) ^ d := by exact_mod_cast hT2
    have ht2 : t ^ 2 ≤ (T : ℤ) ^ 2 := by nlinarith
    have hp1 : 1 ≤ (p : ℤ) := by exact_mod_cast hp.one_lt.le
    have hlt : t ^ 2 < 4 * (p : ℤ) ^ d := by linarith
    have hpd : (1 : ℤ) ≤ (p : ℤ) ^ d := one_le_pow₀ hp1
    have hp4 : 4 * (p : ℤ) ^ d ≤ (2 * (p : ℤ) ^ d) ^ 2 := by nlinarith
    have hb : |t| < 2 * (p : ℤ) ^ d :=
      abs_lt_of_sq_lt_sq (by nlinarith) (by positivity)
    refine ⟨⟨⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩, hlt⟩, abs_le.mpr ⟨h1, h2⟩⟩

section Pieces

variable {H0 : ℝ → ℝ} (hG : IsBump H0) (heven : ∀ v, H0 (-v) = H0 v)
  (K : ℕ) (σ : ℝ) (hσ : 0 < σ) (Lv : ℤ → ℝ)
include hG heven hσ

/-- **Item 1 (truncate `t`)**: `|S − S_T| ≤ (Σ_t |L|) · S_k (2π)^k (2p^{3/2}/σ(T+1))^k`. -/
theorem Ssumj_trunc (p : ℕ) (hp : p.Prime) (T k : ℕ) :
    |Ssumj d H0 K σ Lv p - SsumTj d H0 K σ Lv p T| ≤
      (∑ t ∈ tsetj d p, |Lv (t ^ 2 - 4 * (p : ℤ) ^ d)|) *
        (SG hG k * (2 * Real.pi) ^ k * (2 * Pj d p / (σ * (T + 1))) ^ k) := by
  have hP := Pj_pos d hp
  set E := SG hG k * (2 * Real.pi) ^ k * (2 * Pj d p / (σ * (T + 1))) ^ k
  have hE : 0 ≤ E := by have := SG_nonneg hG k; positivity
  have hsplit := Finset.sum_filter_add_sum_filter_not (tsetj d p) (fun t => |t| ≤ (T : ℤ))
    (fun t => Lv (t ^ 2 - 4 * (p : ℤ) ^ d) * Real.cos (((K : ℝ) - 1) * phitj d p t) * Hr H0 (σ * phitj d p t))
  have e : Ssumj d H0 K σ Lv p - SsumTj d H0 K σ Lv p T =
      ∑ t ∈ (tsetj d p).filter (fun t => ¬ |t| ≤ (T : ℤ)), Lv (t ^ 2 - 4 * (p : ℤ) ^ d) *
        Real.cos (((K : ℝ) - 1) * phitj d p t) * Hr H0 (σ * phitj d p t) := by
    simp only [Ssumj, SsumTj]; linarith
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ t ∈ (tsetj d p).filter (fun t => ¬ |t| ≤ (T : ℤ)), |Lv (t ^ 2 - 4 * (p : ℤ) ^ d)| * E := by
        apply Finset.sum_le_sum
        intro t ht
        rw [Finset.mem_filter] at ht
        obtain ⟨htp, hT⟩ := ht
        have hy := abs_y_ltj hp htp
        obtain ⟨hb1, -, -⟩ := arcsin_bounds _ hy.le
        have htT : (T : ℝ) + 1 ≤ |(t : ℝ)| := by
          have : (T : ℤ) + 1 ≤ |t| := by omega
          have := (Int.cast_le (R := ℝ)).mpr this
          push_cast at this; exact this
        have hyt : ((T : ℝ) + 1) / (2 * Pj d p) ≤ |phitj d p t| := by
          refine le_trans ?_ hb1
          rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * Pj d p)]
          exact div_le_div_of_nonneg_right htT (by linarith)
        have hpos : 0 < σ * (((T : ℝ) + 1) / (2 * Pj d p)) := by positivity
        have hη : σ * ((T + 1) / (2 * Pj d p)) ≤ |σ * phitj d p t| := by
          rw [abs_mul, abs_of_pos hσ]; exact mul_le_mul_of_nonneg_left hyt hσ.le
        have hη0 : σ * phitj d p t ≠ 0 := by
          intro h0; rw [h0, abs_zero] at hη; linarith
        rw [abs_mul, abs_mul, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        calc |Real.cos (((K : ℝ) - 1) * phitj d p t)| * |Hr H0 (σ * phitj d p t)|
            ≤ 1 * (SG hG k * (2 * Real.pi) ^ k / |σ * phitj d p t| ^ k) :=
              mul_le_mul (Real.abs_cos_le_one _) (abs_Hr_decay hG heven k _ hη0) (abs_nonneg _)
                zero_le_one
          _ ≤ 1 * (SG hG k * (2 * Real.pi) ^ k / (σ * ((T + 1) / (2 * Pj d p))) ^ k) := by
              gcongr
              · have := SG_nonneg hG k; positivity
          _ = E := by
              simp only [E]; rw [one_mul, div_eq_mul_inv, ← inv_pow]; congr 2
              field_simp
    _ = (∑ t ∈ (tsetj d p).filter (fun t => ¬ |t| ≤ (T : ℤ)), |Lv (t ^ 2 - 4 * (p : ℤ) ^ d)|) * E :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => abs_nonneg _)) hE

/-- **Item 2 (linearize the phase)**: for `T < 2p^{3/2}` and `|L(1, t² − 4p³)| ≤ LB` on `|t| ≤ T`,
`|S_T − S_lin| ≤ (2T+1) LB (K + σ) ∫|H₀| · 2(T/2p^{3/2})³`. -/
theorem SsumTj_lin (hK : 1 ≤ K) (p : ℕ) (hp : p.Prime) (T : ℕ) (hT : (T : ℝ) < 2 * Pj d p)
    (LB : ℝ) (hLB : ∀ t ∈ Icc (-(T : ℤ)) T, |Lv (t ^ 2 - 4 * (p : ℤ) ^ d)| ≤ LB) :
    |SsumTj d H0 K σ Lv p T - SlinTj d H0 K σ Lv p T| ≤
      (2 * T + 1) * (LB * ((K + σ) * (∫ v, |H0 v|) * (2 * (T / (2 * Pj d p)) ^ 3))) := by
  have hP := Pj_pos d hp
  have hI : 0 ≤ ∫ v, |H0 v| := integral_nonneg (fun _ => abs_nonneg _)
  have hLB0 : 0 ≤ LB := le_trans (abs_nonneg _) (hLB 0 (by simp))
  rw [SsumTj, tsetj_filter_eq d hp T hT, SlinTj, ← Finset.sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hcard : ((Icc (-(T : ℤ)) T).card : ℝ) = 2 * T + 1 := by
    rw [Int.card_Icc]; push_cast
    rw [show ((T : ℤ) + 1 - -(T : ℤ)) = ((2 * T + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
    push_cast; ring
  rw [← hcard, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ (fun t ht => ?_)
  have hmem : t ∈ tsetj d p := by rw [← tsetj_filter_eq d hp T hT] at ht; exact (Finset.mem_filter.mp ht).1
  have hy := abs_y_ltj hp hmem
  obtain ⟨-, -, hb3⟩ := arcsin_bounds _ hy.le
  rw [show Lv (t ^ 2 - 4 * (p : ℤ) ^ d) * Real.cos (((K : ℝ) - 1) * phitj d p t) * Hr H0 (σ * phitj d p t) -
      Lv (t ^ 2 - 4 * (p : ℤ) ^ d) * (Real.cos (((K : ℝ) - 1) * ytj d p t) * Hr H0 (σ * ytj d p t)) =
      Lv (t ^ 2 - 4 * (p : ℤ) ^ d) * (Real.cos (((K : ℝ) - 1) * phitj d p t) * Hr H0 (σ * phitj d p t) -
        Real.cos (((K : ℝ) - 1) * ytj d p t) * Hr H0 (σ * ytj d p t)) by ring, abs_mul]
  have htl := term_lin hG heven (((K : ℝ) - 1)) σ (phitj d p t) (ytj d p t)
  have hyT : |ytj d p t| ≤ T / (2 * Pj d p) := by
    rw [ytj, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * Pj d p)]
    apply div_le_div_of_nonneg_right _ (by linarith)
    rw [← Int.cast_abs]; exact_mod_cast abs_le.mpr (Finset.mem_Icc.mp ht)
  have hphi : |phitj d p t - ytj d p t| ≤ 2 * (T / (2 * Pj d p)) ^ 3 :=
    hb3.trans (by gcongr; exact hyT)
  have hKs : |((K : ℝ) - 1)| + |σ| ≤ K + σ := by
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    rw [abs_of_nonneg (by linarith), abs_of_pos hσ]
    linarith
  refine mul_le_mul (hLB t ht) (htl.trans ?_) (abs_nonneg _) hLB0
  exact mul_le_mul (mul_le_mul_of_nonneg_right hKs hI) hphi (abs_nonneg _) (by positivity)

/-- **Item 3 (truncate `L(1, Δ)`)**: if `|L(1, t²−4p³) − F_M(t, p)| ≤ ET` on `|t| ≤ T`, then
`‖S_lin − mainP‖ ≤ (2T+1) ET ∫|H₀|`. -/
theorem SlinTj_trunc (p T : ℕ) (M : ℝ) (ET : ℝ)
    (hET : ∀ t ∈ Icc (-(T : ℤ)) T, ‖(Lv (t ^ 2 - 4 * (p : ℤ) ^ d) : ℂ) - SMj d t p M‖ ≤ ET) :
    ‖(SlinTj d H0 K σ Lv p T : ℂ) - mainPj d H0 K σ p T M‖ ≤ (2 * T + 1) * (ET * ∫ v, |H0 v|) := by
  have hI : 0 ≤ ∫ v, |H0 v| := integral_nonneg (fun _ => abs_nonneg _)
  have hcard : ((Icc (-(T : ℤ)) T).card : ℝ) = 2 * T + 1 := by
    rw [Int.card_Icc]
    rw [show ((T : ℤ) + 1 - -(T : ℤ)) = ((2 * T + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
    push_cast; ring
  rw [SlinTj, mainPj, Complex.ofReal_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [← hcard, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ (fun t ht => ?_)
  rw [Complex.ofReal_mul, ← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul (hET t ht) ?_ (abs_nonneg _) (le_trans (norm_nonneg _) (hET t ht))
  rw [abs_mul]
  calc _ ≤ 1 * ∫ v, |H0 v| := mul_le_mul (Real.abs_cos_le_one _) (abs_Hr_le hG heven _)
        (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- The size of the linearized sum: `|S_lin| ≤ (2T+1) LB ∫|H₀|`. -/
lemma abs_SlinTj_le (p T : ℕ) (LB : ℝ)
    (hLB : ∀ t ∈ Icc (-(T : ℤ)) T, |Lv (t ^ 2 - 4 * (p : ℤ) ^ d)| ≤ LB) :
    |SlinTj d H0 K σ Lv p T| ≤ (2 * T + 1) * (LB * ∫ v, |H0 v|) := by
  have hcard : ((Icc (-(T : ℤ)) T).card : ℝ) = 2 * T + 1 := by
    rw [Int.card_Icc]
    rw [show ((T : ℤ) + 1 - -(T : ℤ)) = ((2 * T + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
    push_cast; ring
  rw [SlinTj]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← hcard, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ (fun t ht => ?_)
  rw [abs_mul, abs_mul]
  refine mul_le_mul (hLB t ht) ?_ (by positivity) (le_trans (abs_nonneg _) (hLB t ht))
  calc _ ≤ 1 * ∫ v, |H0 v| := mul_le_mul (Real.abs_cos_le_one _) (abs_Hr_le hG heven _)
        (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

end Pieces

/-! ## Proposition 7 in reduced form -/

lemma rpow_eps_bound (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) (K : ℝ) (hK : 1 ≤ K) (x : ℝ) (hx0 : 0 ≤ x)
    (hx : x ≤ 4 * (c * K) ^ 2) : x ^ ε ≤ (4 * c ^ 2) ^ ε * K ^ (2 * ε) := by
  have hK0 : 0 ≤ K := by linarith
  calc x ^ ε ≤ (4 * (c * K) ^ 2) ^ ε := Real.rpow_le_rpow hx0 hx hε.le
    _ = (4 * c ^ 2) ^ ε * (K ^ 2) ^ ε := by
        rw [show 4 * (c * K) ^ 2 = 4 * c ^ 2 * K ^ 2 by ring, Real.mul_rpow (by positivity) (by positivity)]
    _ = _ := by
        rw [← Real.rpow_natCast K 2, ← Real.rpow_mul hK0]; push_cast; rfl

set_option maxHeartbeats 4000000 in
/-- **Proposition 7, reduced** (items 1–3 of Section 6): for `0 < θ < 1`, `σ = K^θ`, `ε > 0` and
every `A`, uniformly in primes with `c₁K ≤ p^{3/2} ≤ c₂K`, in `K^{1−θ+ε} ≤ T ≤ c₁K` and in `M ≥ 1`,
`V₃(p) = (2ζ(2)Ĥ₀(0))⁻¹ Σ_{|t|≤T} F_M(t, p) cos((K−1)y_t) Ĥ₀(σy_t)
  + O((T+1)K^{2ε}(T³/K² + 1/K + M^{−1/2+ε}) + K^{−A})`, with `y_t = t/2p^{3/2}`. -/
theorem prop7j_reduced {H0 : ℝ → ℝ} (hG : IsBump H0) (heven : ∀ v, H0 (-v) = H0 v)
    (hI0 : ∫ v, H0 v ≠ 0) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (c₁ c₂ : ℝ) (hc₁ : 0 < c₁)
    (hc₁₂ : c₁ ≤ c₂) (dimS : ℕ → ℝ) (hdim : DimFormula dimS) (Tr : ℕ → ℕ → ℝ) (Hc : ℕ → ℝ)
    (Lv : ℤ → ℝ) (hTF : TraceFormulaPj d Tr Hc) (hCN : ClassNumberFormula Hc Lv)
    (hTG : TruncationGRH Lv) (ε : ℝ) (hε : 0 < ε) (A : ℕ) :
    ∃ C K₀ : ℝ, ∀ K : ℕ, K₀ ≤ K → ∀ p : ℕ, p.Prime → c₁ * K ≤ Pj d p → Pj d p ≤ c₂ * K →
      ∀ T : ℕ, (K : ℝ) ^ (1 - θ + ε) ≤ T → (T : ℝ) ≤ c₁ * K → ∀ M : ℝ, 1 ≤ M →
        ‖(Vj d H0 K ((K : ℝ) ^ θ) dimS Tr p : ℂ) -
            ((3 / (Real.pi ^ 2 * ∫ v, H0 v) : ℝ) : ℂ) * mainPj d H0 K ((K : ℝ) ^ θ) p T M‖ ≤
          C * (((T : ℝ) + 1) * (K : ℝ) ^ (2 * ε) *
            ((T : ℝ) ^ 3 / (K : ℝ) ^ 2 + 1 / K + M ^ (-(1 / 2 : ℝ) + ε)) + 1 / (K : ℝ) ^ A) := by
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  obtain ⟨C7, K7, h7⟩ := prop7j d hG heven hI0 θ hθ0 hθ1 c₂ hc₂ dimS hdim Tr Hc Lv hTF hCN
    (truncationGRH_poly hTG) A
  obtain ⟨CL, hCL0, hCL⟩ := truncationGRH_poly hTG
  obtain ⟨Cε, hCε, hTGε⟩ := hTG ε hε
  set k : ℕ := ⌈((A : ℝ) + 3) / ε⌉₊
  have hεk : (A : ℝ) + 3 ≤ ε * k := by
    have h := Nat.le_ceil (((A : ℝ) + 3) / ε)
    rw [div_le_iff₀ hε] at h; linarith
  set S := SG hG k
  have hS := SG_nonneg hG k
  set I0 : ℝ := ∫ v, H0 v
  set IH : ℝ := ∫ v, |H0 v|
  have hIH : 0 ≤ IH := integral_nonneg (fun _ => abs_nonneg _)
  set c : ℝ := 3 / (Real.pi ^ 2 * I0)
  set c0 : ℝ := |c|
  have hc0 : 0 ≤ c0 := abs_nonneg _
  set L0 : ℝ := Cε * (4 * c₂ ^ 2) ^ ε
  have hL0 : 0 ≤ L0 := by positivity
  set Ctail : ℝ := CL * (4 * c₂ ^ 2) * (4 * c₂ + 1) * (S * (2 * Real.pi) ^ k * (2 * c₂) ^ k)
  have hCtail : 0 ≤ Ctail := by positivity
  refine ⟨|C7| + 2 * c0 * Ctail + c0 * L0 * IH * (2 / c₁ ^ 3 + 24 + 2), max K7 14, ?_⟩
  intro K hK p hp hP1 hP2 T hT1 hT2 M hM
  have hK14 : (14 : ℝ) ≤ K := le_trans (le_max_right _ _) hK
  have hK14n : 14 ≤ K := by exact_mod_cast hK14
  have hK1 : (1 : ℝ) ≤ K := by linarith
  have hK0 : (0 : ℝ) < K := by linarith
  set σ : ℝ := (K : ℝ) ^ θ
  have hσ0 : 0 < σ := Real.rpow_pos_of_pos hK0 θ
  have hP := Pj_pos d hp
  have hTP : (T : ℝ) < 2 * Pj d p := by linarith
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hKε : (0 : ℝ) < (K : ℝ) ^ (2 * ε) := Real.rpow_pos_of_pos hK0 _
  -- Proposition 7
  have hP7 := h7 K (le_trans (le_max_left _ _) hK) p hp hP2
  -- bounds on `L` for `|t| ≤ T`
  set LB : ℝ := L0 * (K : ℝ) ^ (2 * ε)
  have hLB0 : 0 ≤ LB := by positivity
  have hDelta : ∀ t ∈ Icc (-(T : ℤ)) T, t ^ 2 - 4 * (p : ℤ) ^ d < 0 ∧
      |((t ^ 2 - 4 * (p : ℤ) ^ d : ℤ) : ℝ)| ^ ε ≤ (4 * c₂ ^ 2) ^ ε * (K : ℝ) ^ (2 * ε) := by
    intro t ht
    have hmem : t ∈ tsetj d p := by
      rw [← tsetj_filter_eq d hp T hTP] at ht; exact (Finset.mem_filter.mp ht).1
    have hlt := tsetj_mem hmem
    refine ⟨Deltaj_neg d hlt, rpow_eps_bound c₂ ε hc₂ hε K hK1 _ (abs_nonneg _) ?_⟩
    refine (abs_Deltaj_le d hlt).trans ?_
    have := pow_le_pow_left₀ hP.le hP2 2
    linarith
  have hLB : ∀ t ∈ Icc (-(T : ℤ)) T, |Lv (t ^ 2 - 4 * (p : ℤ) ^ d)| ≤ LB := by
    intro t ht
    obtain ⟨hneg, hb⟩ := hDelta t ht
    refine ((hTGε _ hneg).1).trans ?_
    simp only [LB, L0]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hb hCε.le
  set EM : ℝ := M ^ (-(1 / 2 : ℝ) + ε)
  have hEM : 0 ≤ EM := Real.rpow_nonneg (by linarith) _
  have hET : ∀ t ∈ Icc (-(T : ℤ)) T,
      ‖(Lv (t ^ 2 - 4 * (p : ℤ) ^ d) : ℂ) - SMj d t p M‖ ≤ LB * EM := by
    intro t ht
    obtain ⟨hneg, hb⟩ := hDelta t ht
    refine ((hTGε _ hneg).2 M hM).trans ?_
    simp only [LB, L0, EM]
    have := mul_le_mul_of_nonneg_left hb hCε.le
    nlinarith
  -- the four reductions
  have h1 := Ssumj_trunc d hG heven K σ hσ0 Lv p hp T k
  have h2 := SsumTj_lin d hG heven K σ hσ0 Lv (by omega) p hp T hTP LB hLB
  have h3 := SlinTj_trunc d hG heven K σ hσ0 Lv p T M (LB * EM) hET
  have h4 := abs_SlinTj_le d hG heven K σ hσ0 Lv p T LB hLB
  -- the tail term is `O(K^{−A})`
  have hσT : (K : ℝ) ^ (1 + ε) ≤ σ * (T + 1) := by
    have : (K : ℝ) ^ (1 + ε) = σ * (K : ℝ) ^ (1 - θ + ε) := by
      simp only [σ]; rw [← Real.rpow_add hK0]; ring_nf
    rw [this]; exact mul_le_mul_of_nonneg_left (by linarith) hσ0.le
  have hbase : 2 * Pj d p / (σ * (T + 1)) ≤ 2 * c₂ * (K : ℝ) ^ (-ε) := by
    have hpos : 0 < (K : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hK0 _
    calc 2 * Pj d p / (σ * (T + 1)) ≤ 2 * (c₂ * K) / (K : ℝ) ^ (1 + ε) :=
          div_le_div₀ (by positivity) (by linarith) hpos hσT
      _ = 2 * c₂ * (K : ℝ) ^ (-ε) := by
          rw [Real.rpow_add hK0, Real.rpow_one, Real.rpow_neg hK0.le]; field_simp
  have hKk : ((K : ℝ) ^ (-ε)) ^ k ≤ 1 / (K : ℝ) ^ (A + 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hK0.le, one_div, ← Real.rpow_natCast (K : ℝ) (A + 3),
      ← Real.rpow_neg hK0.le]
    apply Real.rpow_le_rpow_of_exponent_le hK1
    push_cast; linarith
  have hLs : ∑ t ∈ tsetj d p, |Lv (t ^ 2 - 4 * (p : ℤ) ^ d)| ≤ CL * (4 * c₂ ^ 2) * (4 * c₂ + 1) * K ^ 3 := by
    refine (Ls_lej Lv CL hCL0 hCL p hp).trans ?_
    have hP2' : Pj d p ^ 2 ≤ c₂ ^ 2 * K ^ 2 := by nlinarith
    have hP3 : 4 * Pj d p + 1 ≤ (4 * c₂ + 1) * K := by nlinarith
    calc CL * (4 * Pj d p ^ 2) * (4 * Pj d p + 1) ≤ CL * (4 * (c₂ ^ 2 * K ^ 2)) * ((4 * c₂ + 1) * K) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hCL0) hP3 (by positivity) (by positivity)
      _ = _ := by ring
  have htail : (∑ t ∈ tsetj d p, |Lv (t ^ 2 - 4 * (p : ℤ) ^ d)|) *
      (S * (2 * Real.pi) ^ k * (2 * Pj d p / (σ * (T + 1))) ^ k) ≤ Ctail / (K : ℝ) ^ A := by
    have hb0 : 0 ≤ 2 * Pj d p / (σ * (T + 1)) := by positivity
    have hbk : (2 * Pj d p / (σ * (T + 1))) ^ k ≤ (2 * c₂) ^ k * (1 / (K : ℝ) ^ (A + 3)) := by
      calc _ ≤ (2 * c₂ * (K : ℝ) ^ (-ε)) ^ k := pow_le_pow_left₀ hb0 hbase k
        _ = (2 * c₂) ^ k * ((K : ℝ) ^ (-ε)) ^ k := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hKk (by positivity)
    have hLs0 : 0 ≤ ∑ t ∈ tsetj d p, |Lv (t ^ 2 - 4 * (p : ℤ) ^ d)| := sum_nonneg (fun _ _ => abs_nonneg _)
    calc _ ≤ (CL * (4 * c₂ ^ 2) * (4 * c₂ + 1) * K ^ 3) *
          (S * (2 * Real.pi) ^ k * ((2 * c₂) ^ k * (1 / (K : ℝ) ^ (A + 3)))) :=
          mul_le_mul hLs (mul_le_mul_of_nonneg_left hbk (by positivity)) (by positivity) (by positivity)
      _ = Ctail / (K : ℝ) ^ A := by
          simp only [Ctail]; rw [pow_add]; field_simp
  -- the constants of the decomposition
  set c' : ℝ := c * (((K : ℝ) - 1) / ((K : ℝ) - 7))
  have hK7 : (0 : ℝ) < K - 7 := by linarith
  have hc' : |c'| ≤ 2 * c0 := by
    have hq : |((K : ℝ) - 1) / ((K : ℝ) - 7)| ≤ 2 := by
      rw [abs_of_pos (div_pos (by linarith) hK7), div_le_iff₀ hK7]; linarith
    calc |c'| = |c| * |((K : ℝ) - 1) / ((K : ℝ) - 7)| := abs_mul _ _
      _ ≤ |c| * 2 := mul_le_mul_of_nonneg_left hq (abs_nonneg _)
      _ = 2 * c0 := by ring
  have hcc : |c' - c| ≤ c0 * (12 / K) := by
    have e : c' - c = c * (6 / ((K : ℝ) - 7)) := by simp only [c']; field_simp; ring
    rw [e, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 6 / ((K : ℝ) - 7))]
    apply mul_le_mul_of_nonneg_left _ hc0
    rw [div_le_div_iff₀ hK7 hK0]; linarith
  have htarget : target7j d H0 K σ Lv p = c' * Ssumj d H0 K σ Lv p := by
    simp only [target7j, c', c, I0]
  -- decomposition
  have hdec : (Vj d H0 K σ dimS Tr p : ℂ) - (c : ℂ) * mainPj d H0 K σ p T M =
      ((Vj d H0 K σ dimS Tr p - target7j d H0 K σ Lv p : ℝ) : ℂ) +
      ((c' * (Ssumj d H0 K σ Lv p - SsumTj d H0 K σ Lv p T) : ℝ) : ℂ) +
      ((c' * (SsumTj d H0 K σ Lv p T - SlinTj d H0 K σ Lv p T) : ℝ) : ℂ) +
      (((c' - c) * SlinTj d H0 K σ Lv p T : ℝ) : ℂ) +
      (c : ℂ) * ((SlinTj d H0 K σ Lv p T : ℂ) - mainPj d H0 K σ p T M) := by
    rw [htarget]; push_cast; ring
  rw [hdec]
  have n1 : ‖((Vj d H0 K σ dimS Tr p - target7j d H0 K σ Lv p : ℝ) : ℂ)‖ ≤ |C7| / (K : ℝ) ^ A := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hP7.trans (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))
  have n2 : ‖((c' * (Ssumj d H0 K σ Lv p - SsumTj d H0 K σ Lv p T) : ℝ) : ℂ)‖ ≤
      2 * c0 * (Ctail / (K : ℝ) ^ A) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hc' (h1.trans htail) (abs_nonneg _) (by positivity)
  -- `(T/2p^{3/2})³ ≤ T³/(8c₁³K³)`
  have hy3 : 2 * ((T : ℝ) / (2 * Pj d p)) ^ 3 ≤ (T : ℝ) ^ 3 / (4 * c₁ ^ 3 * (K : ℝ) ^ 3) := by
    rw [div_pow, mul_pow]
    have h8 : (2 * c₁ * K) ^ 3 ≤ (2 * Pj d p) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    have : 2 * ((T : ℝ) ^ 3 / (2 ^ 3 * Pj d p ^ 3)) ≤ 2 * ((T : ℝ) ^ 3 / (2 * c₁ * K) ^ 3) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      rw [← mul_pow]; exact h8
    refine this.trans (le_of_eq ?_); field_simp; ring
  have n3 : ‖((c' * (SsumTj d H0 K σ Lv p T - SlinTj d H0 K σ Lv p T) : ℝ) : ℂ)‖ ≤
      c0 * L0 * IH * (2 / c₁ ^ 3) * (((T : ℝ) + 1) * (K : ℝ) ^ (2 * ε) * ((T : ℝ) ^ 3 / (K : ℝ) ^ 2)) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have hKσ : (K : ℝ) + σ ≤ 2 * K := by
      have : σ ≤ K := by
        calc σ ≤ (K : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK1 hθ1.le
          _ = K := Real.rpow_one _
      linarith
    have h2' : |SsumTj d H0 K σ Lv p T - SlinTj d H0 K σ Lv p T| ≤
        (2 * (T + 1)) * (LB * ((2 * K) * IH * ((T : ℝ) ^ 3 / (4 * c₁ ^ 3 * (K : ℝ) ^ 3)))) := by
      refine h2.trans ?_
      apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
      apply mul_le_mul_of_nonneg_left _ hLB0
      apply mul_le_mul (mul_le_mul_of_nonneg_right hKσ hIH) hy3 (by positivity) (by positivity)
    calc |c'| * |SsumTj d H0 K σ Lv p T - SlinTj d H0 K σ Lv p T|
        ≤ (2 * c0) * ((2 * (T + 1)) * (LB * ((2 * K) * IH * ((T : ℝ) ^ 3 / (4 * c₁ ^ 3 * (K : ℝ) ^ 3))))) :=
          mul_le_mul hc' h2' (abs_nonneg _) (by positivity)
      _ = _ := by simp only [LB]; field_simp; ring
  have n4 : ‖(((c' - c) * SlinTj d H0 K σ Lv p T : ℝ) : ℂ)‖ ≤
      c0 * L0 * IH * 24 * (((T : ℝ) + 1) * (K : ℝ) ^ (2 * ε) * (1 / K)) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have h4' : |SlinTj d H0 K σ Lv p T| ≤ 2 * (T + 1) * (LB * IH) :=
      h4.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    calc |c' - c| * |SlinTj d H0 K σ Lv p T| ≤ c0 * (12 / K) * (2 * (T + 1) * (LB * IH)) :=
          mul_le_mul hcc h4' (abs_nonneg _) (by positivity)
      _ = _ := by simp only [LB]; field_simp; ring
  have n5 : ‖(c : ℂ) * ((SlinTj d H0 K σ Lv p T : ℂ) - mainPj d H0 K σ p T M)‖ ≤
      c0 * L0 * IH * 2 * (((T : ℝ) + 1) * (K : ℝ) ^ (2 * ε) * EM) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h3' : ‖(SlinTj d H0 K σ Lv p T : ℂ) - mainPj d H0 K σ p T M‖ ≤ 2 * (T + 1) * (LB * EM * IH) :=
      h3.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    calc c0 * ‖(SlinTj d H0 K σ Lv p T : ℂ) - mainPj d H0 K σ p T M‖ ≤ c0 * (2 * (T + 1) * (LB * EM * IH)) :=
          mul_le_mul_of_nonneg_left h3' hc0
      _ = _ := by simp only [LB]; ring
  have hX : 0 ≤ ((T : ℝ) + 1) * (K : ℝ) ^ (2 * ε) := by positivity
  calc _ ≤ ‖((Vj d H0 K σ dimS Tr p - target7j d H0 K σ Lv p : ℝ) : ℂ)‖ +
        ‖((c' * (Ssumj d H0 K σ Lv p - SsumTj d H0 K σ Lv p T) : ℝ) : ℂ)‖ +
        ‖((c' * (SsumTj d H0 K σ Lv p T - SlinTj d H0 K σ Lv p T) : ℝ) : ℂ)‖ +
        ‖(((c' - c) * SlinTj d H0 K σ Lv p T : ℝ) : ℂ)‖ +
        ‖(c : ℂ) * ((SlinTj d H0 K σ Lv p T : ℂ) - mainPj d H0 K σ p T M)‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        exact norm_add_le _ _
    _ ≤ |C7| / (K : ℝ) ^ A + 2 * c0 * (Ctail / (K : ℝ) ^ A) +
        c0 * L0 * IH * (2 / c₁ ^ 3) * (((T : ℝ) + 1) * (K : ℝ) ^ (2 * ε) * ((T : ℝ) ^ 3 / (K : ℝ) ^ 2)) +
        c0 * L0 * IH * 24 * (((T : ℝ) + 1) * (K : ℝ) ^ (2 * ε) * (1 / K)) +
        c0 * L0 * IH * 2 * (((T : ℝ) + 1) * (K : ℝ) ^ (2 * ε) * EM) := by
        gcongr
    _ ≤ _ := by
        have hA0 : 0 ≤ 1 / (K : ℝ) ^ A := by positivity
        have hq0 : 0 ≤ (T : ℝ) ^ 3 / (K : ℝ) ^ 2 := by positivity
        have hk0 : 0 ≤ 1 / (K : ℝ) := by positivity
        have hcL : 0 ≤ c0 * L0 * IH := by positivity
        have hc13 : 0 ≤ 2 / c₁ ^ 3 := by positivity
        have hC70 := abs_nonneg C7
        rw [show |C7| / (K : ℝ) ^ A = |C7| * (1 / (K : ℝ) ^ A) by ring,
          show 2 * c0 * (Ctail / (K : ℝ) ^ A) = 2 * c0 * Ctail * (1 / (K : ℝ) ^ A) by ring]
        set X := ((T : ℝ) + 1) * (K : ℝ) ^ (2 * ε)
        set Q := (T : ℝ) ^ 3 / (K : ℝ) ^ 2
        set R := 1 / (K : ℝ)
        set Z := 1 / (K : ℝ) ^ A
        have key : (|C7| + 2 * c0 * Ctail + c0 * L0 * IH * (2 / c₁ ^ 3 + 24 + 2)) * (X * (Q + R + EM) + Z) -
            (|C7| * Z + 2 * c0 * Ctail * Z + c0 * L0 * IH * (2 / c₁ ^ 3) * (X * Q) +
              c0 * L0 * IH * 24 * (X * R) + c0 * L0 * IH * 2 * (X * EM)) =
            (|C7| + 2 * c0 * Ctail) * (X * (Q + R + EM)) + c0 * L0 * IH * (2 / c₁ ^ 3 + 24 + 2) * Z +
              c0 * L0 * IH * (2 / c₁ ^ 3) * (X * (R + EM)) + c0 * L0 * IH * 24 * (X * (Q + EM)) +
              c0 * L0 * IH * 2 * (X * (Q + R)) := by ring
        have p1 := mul_nonneg (add_nonneg hC70 (mul_nonneg (mul_nonneg zero_le_two hc0) hCtail))
          (mul_nonneg hX (add_nonneg (add_nonneg hq0 hk0) hEM))
        have p2 := mul_nonneg (mul_nonneg hcL (by positivity : (0 : ℝ) ≤ 2 / c₁ ^ 3 + 24 + 2)) hA0
        have p3 := mul_nonneg (mul_nonneg hcL hc13) (mul_nonneg hX (add_nonneg hk0 hEM))
        have p4 := mul_nonneg (mul_nonneg hcL (by norm_num : (0 : ℝ) ≤ 24)) (mul_nonneg hX (add_nonneg hq0 hEM))
        have p5 := mul_nonneg (mul_nonneg hcL zero_le_two) (mul_nonneg hX (add_nonneg hq0 hk0))
        linarith

end OddMurmurations
