import PrimeCubeMurmurations.Exponents

/-!
# Theorem A at `p^d`, `d` odd: the exponent bookkeeping

With `T₁ = K^{1−θ+ε}` and `M = K^{2(1−θ)+8ε}`, the error terms relative to the denominator
`≍ K^{2/d}` have exponents `e₁, e₂, e₃` (as for cubes) and
* `e₄^{(d)} = 1/d + (1/2 + ε)(2(1 − θ) + 8ε) + 2(1 − θ + ε) − 2/d` (Lemma 9, summed over `|t| ≤ T₁`).
Lemma 9 also needs `M ≤ K^{1/d}`.

* `exponents_negativej`: for `1 − 1/(3d) < θ < 1` there is `ε₀ > 0` such that for `0 < ε < ε₀` all
  four exponents are negative and `2(1 − θ) + 8ε ≤ 1/d`.
* `range_sharpj`: the three constraints behind the range force `θ ≥ 1 − 1/(3d)`.
* `zf_rangej`: zero-free half-planes `Re s > 1 − a` give the range `θ > 1 − 4a²/(d(1 + 4a))`;
  `zf_grhj`: at `a = 1/2` this is `1 − 1/(3d)`;
  `zf_table_five`: for `d = 5` the rows are `14/15`, `119/120`, `239/240`.
* `margin_odd`: the margin `4a²/(d(1 + 4a))` is `2/d` times the square margin `2a²/(1 + 4a)`.
-/

open CubeMurmurations

namespace OddMurmurations

/-- The Lemma 9 exponent at `p^d`. -/
noncomputable def e4j (d : ℕ) (θ ε : ℝ) : ℝ :=
  1 / (d : ℝ) + (1 / 2 + ε) * (2 * (1 - θ) + 8 * ε) + 2 * (1 - θ + ε) - 2 * (1 / (d : ℝ))

/-- **The error budget closes for `θ > 1 − 1/(3d)`.** -/
theorem exponents_negativej (d : ℕ) (hd : 0 < d) (θ : ℝ) (h1 : 1 - 1 / (3 * (d : ℝ)) < θ)
    (_h2 : θ < 1) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      e1 θ ε < 0 ∧ e2 θ ε < 0 ∧ e3 θ ε < 0 ∧ e4j d θ ε < 0 ∧
        2 * (1 - θ) + 8 * ε ≤ 1 / (d : ℝ) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hr0 : 0 < 1 / (d : ℝ) := by positivity
  have hr1 : 1 / (d : ℝ) ≤ 1 := by
    rw [div_le_one hdR]; exact_mod_cast hd
  have h3d : 1 / (3 * (d : ℝ)) = 1 / (d : ℝ) / 3 := by ring
  have hθr : 3 * (1 - θ) < 1 / (d : ℝ) := by rw [h3d] at h1; linarith
  refine ⟨min ((1 / (d : ℝ) - 3 * (1 - θ)) / 8) (1 / (d : ℝ) / 100),
    lt_min (by linarith) (by positivity), fun ε hε hε0 => ?_⟩
  have ha : ε < (1 / (d : ℝ) - 3 * (1 - θ)) / 8 := lt_of_lt_of_le hε0 (min_le_left _ _)
  have hb : ε < 1 / (d : ℝ) / 100 := lt_of_lt_of_le hε0 (min_le_right _ _)
  have hμ1 : 2 * (1 - θ) + 8 * ε < 1 := by linarith
  have hμε : (2 * (1 - θ) + 8 * ε) * ε < ε := mul_lt_of_lt_one_left hε hμ1
  unfold e1 e2 e3 e4j
  refine ⟨by linarith, by linarith, by nlinarith, by nlinarith, by linarith⟩

/-- **The range is sharp for the method**: `T₁ ≥ K^{1−θ}`, `M ≥ T₁²` and `M^{1/2} T₁² ≤ K^{1/d}`
force `θ ≥ 1 − 1/(3d)`. -/
theorem range_sharpj (d : ℕ) (θ x m : ℝ) (hx : 1 - θ ≤ x) (hm : 2 * x ≤ m)
    (h : m / 2 + 2 * x ≤ 1 / (d : ℝ)) : 1 - 1 / (3 * (d : ℝ)) ≤ θ := by
  have h3d : 1 / (3 * (d : ℝ)) = 1 / (d : ℝ) / 3 := by ring
  rw [h3d]; linarith

/-- **Zero-free half-planes**: with `a = 1 − σ₀ > 0`, a parameter `μ` with
`(1 − θ)/a < μ < 4a/d − 4(1 − θ)` and `μ ≤ 1/d` exists iff `(1 − θ)(1 + 4a) < 4a²/d`, that is
`θ > 1 − 4a²/(d(1 + 4a))`. -/
theorem zf_rangej (d : ℕ) (hd : 0 < d) (a θ : ℝ) (ha : 0 < a) :
    (∃ μ, (1 - θ) / a < μ ∧ μ < 4 * a / d - 4 * (1 - θ) ∧ μ ≤ 1 / (d : ℝ)) ↔
      1 - 4 * a ^ 2 / (d * (1 + 4 * a)) < θ := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h4 : 0 < (d : ℝ) * (1 + 4 * a) := by positivity
  have e : (d : ℝ) * (4 * a / d) = 4 * a := by field_simp
  rw [sub_lt_comm, lt_div_iff₀ h4]
  constructor
  · rintro ⟨μ, hlo, hhi, -⟩
    rw [div_lt_iff₀ ha] at hlo
    have h1 : (d : ℝ) * μ < 4 * a - 4 * (1 - θ) * d := by
      have := mul_lt_mul_of_pos_left hhi hdR
      rw [mul_sub, e] at this; linarith
    have h2 : (d : ℝ) * μ * a < (4 * a - 4 * (1 - θ) * d) * a := mul_lt_mul_of_pos_right h1 ha
    have h3 : (d : ℝ) * (1 - θ) < d * (μ * a) := mul_lt_mul_of_pos_left hlo hdR
    nlinarith
  · intro h
    have hlo' : (1 - θ) / a < 4 * a / (d * (1 + 4 * a)) := by
      rw [div_lt_div_iff₀ ha h4]; nlinarith
    have hthird : 4 * a / (d * (1 + 4 * a)) ≤ 1 / (d : ℝ) := by
      rw [div_le_div_iff₀ h4 hdR]; nlinarith
    have hup : (1 - θ) / a < 4 * a / d - 4 * (1 - θ) := by
      have key : (4 * a / d - 4 * (1 - θ)) * a - (1 - θ) =
          (4 * a ^ 2 - (1 - θ) * (d * (1 + 4 * a))) / d := by
        field_simp; ring
      rw [div_lt_iff₀ ha]
      have : 0 < (4 * a ^ 2 - (1 - θ) * (d * (1 + 4 * a))) / d := div_pos (by linarith) hdR
      linarith
    have hmin : (1 - θ) / a < min (4 * a / d - 4 * (1 - θ)) (1 / (d : ℝ)) :=
      lt_min hup (by linarith)
    refine ⟨((1 - θ) / a + min (4 * a / d - 4 * (1 - θ)) (1 / (d : ℝ))) / 2, ?_, ?_, ?_⟩
    · linarith
    · have := min_le_left (4 * a / d - 4 * (1 - θ)) (1 / (d : ℝ))
      linarith
    · have := min_le_right (4 * a / d - 4 * (1 - θ)) (1 / (d : ℝ))
      linarith

/-- Under GRH (`a = 1/2`) the range is `θ > 1 − 1/(3d)`. -/
theorem zf_grhj (d : ℕ) :
    1 - 4 * (1 / 2 : ℝ) ^ 2 / (d * (1 + 4 * (1 / 2))) = 1 - 1 / (3 * (d : ℝ)) := by
  ring

/-- The table for `d = 5` (the genus-2 curve `Y² = X⁵ + 256t²`): GRH (`a = 1/2`), `ZF(7/8)`
(`a = 1/8`), `ZF(11/12)` (`a = 1/12`) give `14/15`, `119/120`, `239/240`. -/
theorem zf_table_five :
    1 - 4 * (1 / 2 : ℝ) ^ 2 / (((5 : ℕ) : ℝ) * (1 + 4 * (1 / 2))) = 14 / 15 ∧
    1 - 4 * (1 / 8 : ℝ) ^ 2 / (((5 : ℕ) : ℝ) * (1 + 4 * (1 / 8))) = 119 / 120 ∧
    1 - 4 * (1 / 12 : ℝ) ^ 2 / (((5 : ℕ) : ℝ) * (1 + 4 * (1 / 12))) = 239 / 240 := by
  norm_num

/-- The table for `d = 3` agrees with the cubes table (`8/9`, `71/72`, `143/144`). -/
theorem zf_table_three :
    1 - 4 * (1 / 2 : ℝ) ^ 2 / (((3 : ℕ) : ℝ) * (1 + 4 * (1 / 2))) = 8 / 9 ∧
    1 - 4 * (1 / 8 : ℝ) ^ 2 / (((3 : ℕ) : ℝ) * (1 + 4 * (1 / 8))) = 71 / 72 ∧
    1 - 4 * (1 / 12 : ℝ) ^ 2 / (((3 : ℕ) : ℝ) * (1 + 4 * (1 / 12))) = 143 / 144 := by
  norm_num

/-- In each row the margin `1 − θ` is `2/d` times the square margin `2a²/(1 + 4a)`. -/
theorem margin_odd (d : ℕ) (a : ℝ) :
    4 * a ^ 2 / (d * (1 + 4 * a)) = (2 / (d : ℝ)) * (2 * a ^ 2 / (1 + 4 * a)) := by
  rw [div_mul_div_comm]; congr 1; ring

/-- `e₄^{(3)}` is the cubes exponent `e₄`. -/
theorem e4j_three (θ ε : ℝ) : e4j 3 θ ε = e4 θ ε := by
  unfold e4j e4; push_cast; ring

end OddMurmurations
