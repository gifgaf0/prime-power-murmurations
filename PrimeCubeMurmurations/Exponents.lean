import PrimeCubeMurmurations.ImportsE

/-!
# Theorem A: the exponent bookkeeping

In the proof of Theorem A (Section 6 of the paper) the parameters are `T₁ = K^{1−θ+ε}` and
`M = K^{2(1−θ)+8ε}`, and the five error terms, relative to the denominator `≍ K^{2/3}`, are
`K^{e₁}, …, K^{e₄}` and `K^{−1/3} log² K`, with
* `e₁ = −θ + 3ε` (truncating `t`),
* `e₂ = 2 − 4θ + 6ε` (linearizing the phase),
* `e₃ = (1 − θ + ε) + 2ε + (−1/2 + ε)(2(1 − θ) + 8ε)` (truncating `L(1, Δ)`, summed over `|t| ≤ T₁`),
* `e₄ = 1/3 + (1/2 + ε)(2(1 − θ) + 8ε) + 2(1 − θ + ε) − 2/3` (Lemma 9, summed over `|t| ≤ T₁`).
Lemma 9 also needs `M ≤ K^{1/3}`.

`exponents_negative`: for `8/9 < θ < 1` there is `ε₀ > 0` such that for `0 < ε < ε₀` all four
exponents are negative and `2(1 − θ) + 8ε ≤ 1/3`.
`range_sharp`: the three constraints behind the range force `θ ≥ 8/9`.
`zf_range`: Proposition 11 (zero-free half-planes), and the three rows of its table.
-/

namespace CubeMurmurations

/-- The exponents of the error terms in Section 6. -/
noncomputable def e1 (θ ε : ℝ) : ℝ := -θ + 3 * ε
noncomputable def e2 (θ ε : ℝ) : ℝ := 2 - 4 * θ + 6 * ε
noncomputable def e3 (θ ε : ℝ) : ℝ := (1 - θ + ε) + 2 * ε + (-1 / 2 + ε) * (2 * (1 - θ) + 8 * ε)
noncomputable def e4 (θ ε : ℝ) : ℝ := 1 / 3 + (1 / 2 + ε) * (2 * (1 - θ) + 8 * ε) + 2 * (1 - θ + ε) - 2 / 3

/-- **The error budget closes for `θ > 8/9`.** -/
theorem exponents_negative (θ : ℝ) (h1 : 8 / 9 < θ) (h2 : θ < 1) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      e1 θ ε < 0 ∧ e2 θ ε < 0 ∧ e3 θ ε < 0 ∧ e4 θ ε < 0 ∧ 2 * (1 - θ) + 8 * ε ≤ 1 / 3 := by
  refine ⟨min ((θ - 8 / 9) / 4) (1 / 100), by positivity, fun ε hε hε0 => ?_⟩
  have ha : ε < (θ - 8 / 9) / 4 := lt_of_lt_of_le hε0 (min_le_left _ _)
  have hb : ε < 1 / 100 := lt_of_lt_of_le hε0 (min_le_right _ _)
  unfold e1 e2 e3 e4
  refine ⟨by linarith, by linarith, by nlinarith, by nlinarith, by linarith⟩

/-- `e₃ ≤ −ε/2`, the form stated in the paper. -/
lemma e3_le (θ ε : ℝ) (h1 : 8 / 9 < θ) (h2 : θ < 1) (hε : 0 < ε) (hb : ε < 1 / 100) :
    e3 θ ε ≤ -ε / 2 := by
  unfold e3; nlinarith

/-- **The range is sharp for the method**: `T₁ ≥ K^{1−θ}`, `M ≥ T₁²` and `M^{1/2} T₁² ≤ K^{1/3}`
force `θ ≥ 8/9` (exponents `x = log T₁/log K`, `m = log M/log K`). -/
theorem range_sharp (θ x m : ℝ) (hx : 1 - θ ≤ x) (hm : 2 * x ≤ m) (h : m / 2 + 2 * x ≤ 1 / 3) :
    8 / 9 ≤ θ := by linarith

/-- **Proposition 11**: with `a = 1 − σ₀ ∈ (0, 1/2]`, a parameter `μ` with
`(1 − θ)/a < μ < 4a/3 − 4(1 − θ)` and `μ ≤ 1/3` exists iff `(1 − θ)(1 + 4a) < 4a²/3`, that is
`θ > 1 − 4a²/(3(1 + 4a))`. -/
theorem zf_range (a θ : ℝ) (ha : 0 < a) :
    (∃ μ, (1 - θ) / a < μ ∧ μ < 4 * a / 3 - 4 * (1 - θ) ∧ μ ≤ 1 / 3) ↔
      1 - 4 * a ^ 2 / (3 * (1 + 4 * a)) < θ := by
  have h4 : 0 < 3 * (1 + 4 * a) := by positivity
  rw [sub_lt_comm, lt_div_iff₀ h4]
  constructor
  · rintro ⟨μ, hlo, hhi, -⟩
    rw [div_lt_iff₀ ha] at hlo
    nlinarith
  · intro h
    set lo := (1 - θ) / a
    have hlo' : lo < 4 * a / (3 * (1 + 4 * a)) := by
      rw [div_lt_div_iff₀ ha h4]; nlinarith
    have hup : lo < 4 * a / 3 - 4 * (1 - θ) := by
      rw [div_lt_iff₀ ha]; nlinarith
    have hthird : 4 * a / (3 * (1 + 4 * a)) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ h4 (by norm_num)]; nlinarith
    refine ⟨(lo + min (4 * a / 3 - 4 * (1 - θ)) (1 / 3)) / 2, ?_, ?_, ?_⟩
    · have : lo < min (4 * a / 3 - 4 * (1 - θ)) (1 / 3) := lt_min hup (by linarith)
      linarith
    · have : lo < min (4 * a / 3 - 4 * (1 - θ)) (1 / 3) := lt_min hup (by linarith)
      have := min_le_left (4 * a / 3 - 4 * (1 - θ)) (1 / 3)
      linarith
    · have : lo < min (4 * a / 3 - 4 * (1 - θ)) (1 / 3) := lt_min hup (by linarith)
      have := min_le_right (4 * a / 3 - 4 * (1 - θ)) (1 / 3)
      linarith

/-- The table of Proposition 11: GRH (`a = 1/2`), `ZF(7/8)` (`a = 1/8`), `ZF(11/12)` (`a = 1/12`). -/
theorem zf_table :
    1 - 4 * (1 / 2 : ℝ) ^ 2 / (3 * (1 + 4 * (1 / 2))) = 8 / 9 ∧
    1 - 4 * (1 / 8 : ℝ) ^ 2 / (3 * (1 + 4 * (1 / 8))) = 71 / 72 ∧
    1 - 4 * (1 / 12 : ℝ) ^ 2 / (3 * (1 + 4 * (1 / 12))) = 143 / 144 := by
  norm_num

/-- In each row the cube margin `1 − θ` is `2/3` of the square margin `2a²/(1 + 4a)`. -/
theorem margin_two_thirds (a : ℝ) (ha : 0 < a) :
    4 * a ^ 2 / (3 * (1 + 4 * a)) = (2 / 3) * (2 * a ^ 2 / (1 + 4 * a)) := by
  field_simp; ring

end CubeMurmurations
