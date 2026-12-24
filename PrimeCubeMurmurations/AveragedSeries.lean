import PrimeCubeMurmurations.FMLimit

/-!
# Lemma 9: the averaged series, from the GRH prime-sum hypothesis

`PrimeSumsGRH` is Lemma 5 of the prime-squares paper, the only place where GRH enters Lemma 9:
for `Y₂ ≤ A Y₁`, a Dirichlet character `χ` mod `r` and a `C¹` function `g` supported in `[Y₁, Y₂]`
with `|g| ≤ B` and `∫|g′| ≤ B`,
`Σ_{p ≤ Y₂} (log p) χ(p) g(p) = 𝟙_{χ = χ₀} ∫ g + O_A(B √Y₂ log²(r Y₂))`.
It is a hypothesis here, not a theorem: it needs GRH and the explicit formula.

`lemma9`: under `PrimeSumsGRH`, for `0 < ε ≤ 1/2`, `A ≥ 1` and `k ≥ 3`, uniformly in `t ∈ ℤ`,
`M ≥ 1` and such `g`,
`|Σ_p (log p) g(p) Σ_n a_{t²−4p³}(n) n⁻¹ e^{−n/M} − F_M(t) ∫ g|
   ≤ C B √Y₂ (log Y₂)² M^{1/2+ε} + 10 k! B M^k Y₂ (log Y₂ + 1) / Y₁^{k−3}`.
The second term is the tail `n ≥ Y₁` (in the paper `O(K^{−A})`); the first is the paper's error
`V(g) K^{1/3} M^{1/2+ε} log² K` with `Y₂ ≍ K^{2/3}`.

The proof is the paper's: for `n < Y₁` no prime in the support divides `n`, `a_{t²−4p³}(n) = a(p mod n)`
(`aDelta_eq_aCoef`), expand `a = Σ_χ â(χ) χ` (Lemma 8), apply the hypothesis to each character, use
`â(χ₀) = δ_t(n)` and `Σ_χ |â(χ)| ≪ n^{1/2+ε}` (Lemma 8), and sum against `n⁻¹ e^{−n/M}`.
-/

open Finset

namespace CubeMurmurations

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! ## Definitions -/

/-- The primes `p ≤ Y`. -/
noncomputable def primesUpTo (Y : ℝ) : Finset ℕ := (range (⌊Y⌋₊ + 1)).filter Nat.Prime

/-- Test functions: `C¹`, supported in `[Y₁, Y₂]`, with `|g| ≤ B` and `∫_{Y₁}^{Y₂} |g′| ≤ B`
(so `V(g) = ‖g‖_∞ + ∫|g′| ≤ 2B`). -/
def TestFn (g : ℝ → ℝ) (Y₁ Y₂ B : ℝ) : Prop :=
  ContDiff ℝ 1 g ∧ (∀ x, g x ≠ 0 → Y₁ ≤ x ∧ x ≤ Y₂) ∧ (∀ x, |g x| ≤ B) ∧
    ∫ x in Y₁..Y₂, |deriv g x| ≤ B

/-- **Hypothesis (GRH)**: Lemma 5 of the prime-squares paper, for the principal character
(main term `∫ g`) and for every other character (no main term). -/
def PrimeSumsGRH : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r) (Y₁ Y₂ : ℝ),
    2 ≤ Y₁ → Y₁ ≤ Y₂ → Y₂ ≤ A * Y₁ → ∀ (g : ℝ → ℝ) (B : ℝ), TestFn g Y₁ Y₂ B →
      (χ = 1 → ‖∑ p ∈ primesUpTo Y₂, (Real.log p : ℂ) * χ p * (g p : ℂ) -
          ((∫ x in Y₁..Y₂, g x : ℝ) : ℂ)‖ ≤ C * B * Real.sqrt Y₂ * Real.log (r * Y₂) ^ 2) ∧
      (χ ≠ 1 → ‖∑ p ∈ primesUpTo Y₂, (Real.log p : ℂ) * χ p * (g p : ℂ)‖ ≤
          C * B * Real.sqrt Y₂ * Real.log (r * Y₂) ^ 2)

/-- Zagier's coefficient `a_Δ(n) = Σ_{q ∣ n} λ(n/q) N_q(Δ)`. -/
def aDelta (D : ℤ) (n : ℕ) : ℤ := ∑ q ∈ n.divisors, liouv (n / q) * (Nq q D : ℤ)

/-- The inner series `Σ_n a_{t²−4p³}(n) n⁻¹ e^{−n/M}`. -/
noncomputable def SM (t : ℤ) (p : ℕ) (M : ℝ) : ℂ :=
  ∑' n : ℕ, (aDelta (t ^ 2 - 4 * (p : ℤ) ^ 3) n : ℂ) * wM M n

/-! ## Periodicity and size of the coefficients -/

lemma Nq_congr (q : ℕ) {D D' : ℤ} (h : D ≡ D' [ZMOD 4 * q]) : Nq q D = Nq q D' := by
  unfold Nq
  congr 1
  refine Finset.filter_congr fun x _ => ?_
  have : ((x : ℤ) ^ 2 - D) % (4 * (q : ℤ)) = ((x : ℤ) ^ 2 - D') % (4 * (q : ℤ)) :=
    Int.ModEq.sub (Int.ModEq.refl _) h
  rw [this]

/-- `a_{t²−4p³}(n)` depends only on `p mod n`: it is the `a(b)` of Lemma 8 at `b = p mod n`. -/
lemma aDelta_eq_aCoef (n : ℕ) [NeZero n] (t : ℤ) (p : ℕ) :
    aDelta (t ^ 2 - 4 * (p : ℤ) ^ 3) n = aCoef n t (p : ZMod n) := by
  unfold aDelta aCoef
  refine Finset.sum_congr rfl fun q hq => ?_
  congr 2
  apply Nq_congr
  have hqn := Nat.dvd_of_mem_divisors hq
  rw [ZMod.val_natCast]
  have h1 : (((p % n : ℕ) : ℤ)) ≡ (p : ℤ) [ZMOD q] := by
    rw [Int.natCast_mod]
    exact (Int.mod_modEq _ _).of_dvd (Int.natCast_dvd_natCast.mpr hqn)
  have h2 := (h1.pow 3).mul_left' (c := 4)
  exact (Int.ModEq.sub (Int.ModEq.refl (t ^ 2)) h2).symm

lemma Nq_le (q : ℕ) (D : ℤ) : Nq q D ≤ 2 * q := by
  unfold Nq; exact (card_filter_le _ _).trans (by rw [card_range])

lemma abs_liouv (m : ℕ) : |liouv m| = 1 := by
  unfold liouv; rw [abs_pow, abs_neg, abs_one, one_pow]

lemma abs_aDelta_le (D : ℤ) (n : ℕ) : |aDelta D n| ≤ 2 * n ^ 2 := by
  unfold aDelta
  calc |∑ q ∈ n.divisors, liouv (n / q) * (Nq q D : ℤ)|
      ≤ ∑ q ∈ n.divisors, |liouv (n / q) * (Nq q D : ℤ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q ∈ n.divisors, (2 * n : ℤ) := by
        refine Finset.sum_le_sum fun q hq => ?_
        rw [abs_mul, abs_liouv, one_mul, abs_of_nonneg (by positivity)]
        have := Nq_le q D
        have := Nat.divisor_le hq
        exact_mod_cast (show Nq q D ≤ 2 * n by omega)
    _ = #n.divisors * (2 * n) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ n * (2 * n) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast Nat.card_divisors_le_self n
    _ = 2 * n ^ 2 := by ring

lemma norm_δA_le (t : ℤ) (n : ℕ) : ‖δA t n‖ ≤ (n : ℝ) ^ 2 := by
  rw [δA, ArithmeticFunction.mul_apply]
  calc ‖∑ x ∈ n.divisorsAntidiagonal, lA x.1 * νA t x.2‖
      ≤ ∑ x ∈ n.divisorsAntidiagonal, ‖lA x.1 * νA t x.2‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ n.divisorsAntidiagonal, (n : ℝ) := by
        refine Finset.sum_le_sum fun x hx => ?_
        obtain ⟨hx1, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hx
        rw [norm_mul]
        have hl : ‖lA x.1‖ ≤ 1 := by
          show ‖(if x.1 = 0 then 0 else (liouv x.1 : ℂ))‖ ≤ 1
          split_ifs
          · simp
          · rw [Complex.norm_intCast, ← Int.cast_abs, abs_liouv]; simp
        have hν : ‖νA t x.2‖ ≤ n := by
          refine (norm_νc_le t x.2).trans ?_
          have : x.2 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ⟨x.1, by rw [← hx1]; ring⟩
          exact_mod_cast this
        calc ‖lA x.1‖ * ‖νA t x.2‖ ≤ 1 * n := mul_le_mul hl hν (norm_nonneg _) zero_le_one
          _ = n := one_mul _
    _ = #n.divisorsAntidiagonal * (n : ℝ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ n * n := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [← Nat.map_div_right_divisors, card_map]
        exact_mod_cast Nat.card_divisors_le_self n
    _ = (n : ℝ) ^ 2 := by ring

/-! ## Elementary bounds -/

lemma exp_neg_le_rpow (x β : ℝ) (hx : 0 < x) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    Real.exp (-x) ≤ x ^ (-β) := by
  have h : x ^ β ≤ Real.exp x := by
    rcases le_or_gt x 1 with h1 | h1
    · calc x ^ β ≤ 1 := Real.rpow_le_one hx.le h1 hβ0
        _ ≤ Real.exp x := Real.one_le_exp hx.le
    · calc x ^ β ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1.le hβ1
        _ = x := Real.rpow_one x
        _ ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  rw [Real.exp_neg, Real.rpow_neg hx.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx _) h

lemma exp_neg_le_pow (x : ℝ) (hx : 0 < x) (k : ℕ) :
    Real.exp (-x) ≤ (k.factorial : ℝ) / x ^ k := by
  have h := Real.pow_div_factorial_le_exp x hx.le k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [Real.exp_neg, le_div_iff₀ (by positivity)]
  rw [div_le_iff₀ hf] at h
  calc (Real.exp x)⁻¹ * x ^ k ≤ (Real.exp x)⁻¹ * (Real.exp x * k.factorial) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = k.factorial := by field_simp

/-- The tail of `Σ_n f(n) n⁻¹ e^{−n/M}` when `|f(n)| ≤ c n²`. -/
lemma tail_bound (f : ℕ → ℂ) (c : ℝ) (hc : 0 ≤ c) (hf : ∀ n, ‖f n‖ ≤ c * (n : ℝ) ^ 2)
    (M : ℝ) (hM : 0 < M) (k : ℕ) (hk : 3 ≤ k) (N : ℕ) (hN : 1 ≤ N) :
    Summable (fun n => f (n + N) * wM M (n + N)) ∧
      ‖∑' n, f (n + N) * wM M (n + N)‖ ≤
        3 * c * k.factorial * M ^ k * ((N : ℝ) ^ 3 / (N : ℝ) ^ k) := by
  set K : ℝ := c * k.factorial * M ^ k * ((N : ℝ) ^ 3 / (N : ℝ) ^ k)
  have hK0 : 0 ≤ K := by positivity
  have hterm : ∀ n : ℕ, ‖f (n + N) * wM M (n + N)‖ ≤ K * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    intro n
    set m : ℝ := ((n + N : ℕ) : ℝ)
    have hm1 : (N : ℝ) ≤ m := by simp [m]
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hm0 : 0 < m := by linarith
    have hmn : (((n + 1 : ℕ) : ℝ)) ≤ m := by simp [m]; exact_mod_cast hN
    rw [norm_mul, wM, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hexp := exp_neg_le_pow (m / M) (by positivity) k
    have hfm := hf (n + N)
    calc ‖f (n + N)‖ * ((((n + N : ℕ) : ℝ))⁻¹ * Real.exp (-(((n + N : ℕ) : ℝ)) / M))
        ≤ (c * m ^ 2) * (m⁻¹ * ((k.factorial : ℝ) / (m / M) ^ k)) := by
          apply mul_le_mul hfm _ (by positivity) (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [neg_div]; exact hexp
      _ = c * k.factorial * M ^ k * (m ^ 3 / m ^ k) * (m ^ 2)⁻¹ := by
          rw [div_pow]; field_simp
      _ ≤ c * k.factorial * M ^ k * ((N : ℝ) ^ 3 / (N : ℝ) ^ k) * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
          have h1 : m ^ 3 / m ^ k ≤ (N : ℝ) ^ 3 / (N : ℝ) ^ k := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have e1 : m ^ k = m ^ 3 * m ^ (k - 3) := by rw [← pow_add]; congr 1; omega
            have e2 : (N : ℝ) ^ k = (N : ℝ) ^ 3 * (N : ℝ) ^ (k - 3) := by
              rw [← pow_add]; congr 1; omega
            rw [e1, e2]
            have : (N : ℝ) ^ (k - 3) ≤ m ^ (k - 3) := pow_le_pow_left₀ (by positivity) hm1 _
            have h3 : (N : ℝ) ^ 3 ≤ m ^ 3 := pow_le_pow_left₀ (by positivity) hm1 _
            nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ m ^ 3 * (N : ℝ) ^ 3 by positivity)]
          have h2 : (m ^ 2)⁻¹ ≤ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
            inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hmn 2)
          have : 0 ≤ c * k.factorial * M ^ k := by positivity
          calc c * k.factorial * M ^ k * (m ^ 3 / m ^ k) * (m ^ 2)⁻¹
              ≤ c * k.factorial * M ^ k * ((N : ℝ) ^ 3 / (N : ℝ) ^ k) * (m ^ 2)⁻¹ := by gcongr
            _ ≤ _ := by gcongr
  have hs2 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
    simpa using this
  have hsum : Summable (fun n => f (n + N) * wM M (n + N)) :=
    Summable.of_norm_bounded (hs2.mul_left K) hterm
  refine ⟨hsum, ?_⟩
  have hz : ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 3 := by
    have h := hasSum_zeta_two
    have hs := (hasSum_nat_add_iff' 1).mpr h
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_pow two_ne_zero,
      div_zero, sub_zero] at hs
    rw [show (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) =
      (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 2) by funext n; rw [one_div]]
    rw [hs.tsum_eq]
    have := Real.pi_le_four
    nlinarith [Real.pi_pos]
  calc ‖∑' n, f (n + N) * wM M (n + N)‖ ≤ ∑' n, ‖f (n + N) * wM M (n + N)‖ :=
        norm_tsum_le_tsum_norm (Summable.of_norm_bounded (hs2.mul_left K) (fun n => by
          rw [norm_norm]; exact hterm n))
    _ ≤ ∑' n : ℕ, K * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
        (Summable.of_norm_bounded (hs2.mul_left K) (fun n => by rw [norm_norm]; exact hterm n)).tsum_le_tsum
          hterm (hs2.mul_left K)
    _ = K * ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := tsum_mul_left
    _ ≤ K * 3 := mul_le_mul_of_nonneg_left hz hK0
    _ = 3 * c * k.factorial * M ^ k * ((N : ℝ) ^ 3 / (N : ℝ) ^ k) := by simp only [K]; ring

/-! ## Lemma 9 -/

lemma term_rpow_exp_le (ε' : ℝ) (h0 : 0 < ε') (h1 : ε' ≤ 1 / 4) (M : ℝ) (hM : 1 ≤ M) (n : ℕ) :
    (n : ℝ)⁻¹ * Real.exp (-(n : ℝ) / M) * (n : ℝ) ^ (1 / 2 + ε') ≤
      M ^ (1 / 2 + 2 * ε') * ((n : ℝ) ^ (1 + ε'))⁻¹ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hM0 : 0 < M := by linarith
  have hx : 0 < (n : ℝ) / M := by positivity
  have he := exp_neg_le_rpow ((n : ℝ) / M) (1 / 2 + 2 * ε') hx (by linarith) (by linarith)
  rw [← neg_div] at he
  have hcomb : (n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-(1 / 2 + 2 * ε')) * (n : ℝ) ^ (1 / 2 + ε') =
      (n : ℝ) ^ (-(1 + ε')) := by
    rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]; ring_nf
  calc (n : ℝ)⁻¹ * Real.exp (-(n : ℝ) / M) * (n : ℝ) ^ (1 / 2 + ε')
      ≤ (n : ℝ)⁻¹ * ((n : ℝ) / M) ^ (-(1 / 2 + 2 * ε')) * (n : ℝ) ^ (1 / 2 + ε') := by gcongr
    _ = M ^ (1 / 2 + 2 * ε') * ((n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-(1 / 2 + 2 * ε')) *
          (n : ℝ) ^ (1 / 2 + ε')) := by
        rw [Real.div_rpow hn0.le hM0.le, Real.rpow_neg hM0.le (1 / 2 + 2 * ε'), div_inv_eq_mul,
          Real.rpow_neg_one]
        ring
    _ = M ^ (1 / 2 + 2 * ε') * ((n : ℝ) ^ (1 + ε'))⁻¹ := by
        rw [hcomb, Real.rpow_neg hn0.le]

set_option maxHeartbeats 1000000 in
/-- **Lemma 9** (the averaged series), from `PrimeSumsGRH` and Lemma 8. -/
theorem lemma9 (hyp : PrimeSumsGRH) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) (A : ℝ) (hA : 1 ≤ A)
    (k : ℕ) (hk : 3 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y₁ Y₂ : ℝ), 2 ≤ Y₁ → Y₁ ≤ Y₂ → Y₂ ≤ A * Y₁ →
      ∀ (g : ℝ → ℝ) (B : ℝ), TestFn g Y₁ Y₂ B → ∀ (t : ℤ) (M : ℝ), 1 ≤ M →
        ‖∑ p ∈ primesUpTo Y₂, (Real.log p : ℂ) * (g p : ℂ) * SM t p M -
            FM t M * ((∫ x in Y₁..Y₂, g x : ℝ) : ℂ)‖ ≤
          C * B * Real.sqrt Y₂ * Real.log Y₂ ^ 2 * M ^ (1 / 2 + ε) +
            12 * k.factorial * B * M ^ k * Y₂ * (Real.log Y₂ + 1) / Y₁ ^ (k - 3) := by
  classical
  obtain ⟨C1, hC1, hP⟩ := hyp A hA
  set ε' := ε / 2 with hε'
  have hε'0 : 0 < ε' := by positivity
  have hε'1 : ε' ≤ 1 / 4 := by linarith
  obtain ⟨C2, hC2, hahat⟩ := sum_norm_ahat ε' hε'0
  set Z := ∑' n : ℕ, ((n : ℝ) ^ (1 + ε'))⁻¹
  have hZs : Summable (fun n : ℕ => ((n : ℝ) ^ (1 + ε'))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  have hZ0 : 0 ≤ Z := tsum_nonneg (fun _ => by positivity)
  refine ⟨4 * C1 * C2 * Z + 1, by positivity, ?_⟩
  intro Y₁ Y₂ hY₁ hY₁₂ hA₁ g B hT t M hM
  obtain ⟨hgC, hgs, hgB, hgV⟩ := hT
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hgB 0)
  have hM0 : 0 < M := by linarith
  have hY₂ : 2 ≤ Y₂ := by linarith
  set I : ℝ := ∫ x in Y₁..Y₂, g x with hI
  set N : ℕ := ⌈Y₁⌉₊ with hNdef
  have hN1 : 1 ≤ N := by
    have : (0 : ℝ) < Y₁ := by linarith
    exact Nat.one_le_iff_ne_zero.mpr (by simpa [hNdef] using Nat.ceil_pos.mpr this |>.ne')
  have hNY : Y₁ ≤ N := Nat.le_ceil _
  have hnN : ∀ n, n < N → (n : ℝ) < Y₁ := fun n hn => Nat.lt_ceil.mp hn
  set P := primesUpTo Y₂
  have hPmem : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ Y₂ := by
    intro p hp
    simp only [P, primesUpTo, mem_filter, mem_range] at hp
    refine ⟨hp.2, ?_⟩
    have : p ≤ ⌊Y₂⌋₊ := by omega
    exact (Nat.cast_le.mpr this).trans (Nat.floor_le (by linarith))
  -- the coefficients and their tails
  set ap : ℕ → ℕ → ℂ := fun p n => (aDelta (t ^ 2 - 4 * (p : ℤ) ^ 3) n : ℂ)
  have hap : ∀ p n, ‖ap p n‖ ≤ 2 * (n : ℝ) ^ 2 := by
    intro p n
    simp only [ap, Complex.norm_intCast]
    exact_mod_cast abs_aDelta_le _ n
  have htp := fun p => tail_bound (ap p) 2 (by norm_num) (hap p) M hM0 k hk N hN1
  have htd := tail_bound (fun n => δA t n) 1 zero_le_one (fun n => by simpa using norm_δA_le t n)
    M hM0 k hk N hN1
  have hsplitp : ∀ p, SM t p M = ∑ n ∈ range N, ap p n * wM M n + ∑' n, ap p (n + N) * wM M (n + N) :=
    fun p => ((summable_nat_add_iff N).mp (htp p).1).sum_add_tsum_nat_add N |>.symm
  have hsplitd : FM t M = ∑ n ∈ range N, δA t n * wM M n + ∑' n, δA t (n + N) * wM M (n + N) :=
    ((summable_nat_add_iff N).mp htd.1).sum_add_tsum_nat_add N |>.symm
  set Tp : ℕ → ℂ := fun p => ∑' n, ap p (n + N) * wM M (n + N)
  set Td : ℂ := ∑' n, δA t (n + N) * wM M (n + N)
  set L : ℕ → ℂ := fun p => (Real.log p : ℂ)
  -- the decomposition
  have hdecomp : ∑ p ∈ P, L p * (g p : ℂ) * SM t p M - FM t M * (I : ℂ) =
      ∑ n ∈ range N, wM M n * (∑ p ∈ P, L p * (g p : ℂ) * ap p n - δA t n * (I : ℂ)) +
        (∑ p ∈ P, L p * (g p : ℂ) * Tp p - Td * (I : ℂ)) := by
    have e1 : ∑ p ∈ P, L p * (g p : ℂ) * SM t p M =
        ∑ p ∈ P, L p * (g p : ℂ) * (∑ n ∈ range N, ap p n * wM M n) +
          ∑ p ∈ P, L p * (g p : ℂ) * Tp p := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by rw [hsplitp p, mul_add]
    have e2 : ∑ p ∈ P, L p * (g p : ℂ) * (∑ n ∈ range N, ap p n * wM M n) =
        ∑ n ∈ range N, wM M n * ∑ p ∈ P, L p * (g p : ℂ) * ap p n := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun p _ => by ring
    have e3 : FM t M * (I : ℂ) = ∑ n ∈ range N, wM M n * (δA t n * (I : ℂ)) + Td * (I : ℂ) := by
      rw [hsplitd, add_mul, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [e1, e2, e3]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    ring
  rw [hdecomp]
  -- the main part, term by term
  have hlogY : 0 ≤ Real.log Y₂ := Real.log_nonneg (by linarith)
  set E : ℝ := 4 * C1 * C2 * B * Real.sqrt Y₂ * Real.log Y₂ ^ 2
  have hE0 : 0 ≤ E := by positivity
  have hmain : ∀ n ∈ range N, ‖wM M n * (∑ p ∈ P, L p * (g p : ℂ) * ap p n - δA t n * (I : ℂ))‖ ≤
      E * ((n : ℝ)⁻¹ * Real.exp (-(n : ℝ) / M) * (n : ℝ) ^ (1 / 2 + ε')) := by
    intro n hn
    have hnN' := hnN n (mem_range.mp hn)
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp [wM]
    haveI : NeZero n := ⟨hn0.ne'⟩
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    -- character expansion
    have hexp : ∑ p ∈ P, L p * (g p : ℂ) * ap p n =
        ∑ χ : DirichletCharacter ℂ n, ahat n t χ *
          ∑ p ∈ P, (Real.log p : ℂ) * χ p * (g p : ℂ) := by
      have hper : ∀ p ∈ P, L p * (g p : ℂ) * ap p n =
          ∑ χ : DirichletCharacter ℂ n, ahat n t χ * ((Real.log p : ℂ) * χ p * (g p : ℂ)) := by
        intro p hp
        by_cases hg0 : g p = 0
        · simp [hg0]
        have hpY := (hgs p hg0).1
        have hpp := (hPmem p hp).1
        have hnp : n < p := by exact_mod_cast lt_of_lt_of_le hnN' hpY
        have hcop : p.Coprime n :=
          (Nat.Prime.coprime_iff_not_dvd hpp).mpr (fun h => by
            have := Nat.le_of_dvd hn0 h; omega)
        have hinv := ahat_inversion n t (ZMod.unitOfCoprime p hcop)
        rw [ZMod.coe_unitOfCoprime] at hinv
        simp only [ap, L]
        rw [aDelta_eq_aCoef, hinv, Finset.mul_sum]
        refine Finset.sum_congr rfl fun χ _ => by ring
      rw [Finset.sum_congr rfl hper, Finset.sum_comm]
      refine Finset.sum_congr rfl fun χ _ => by rw [Finset.mul_sum]
    set Pχ : DirichletCharacter ℂ n → ℂ := fun χ => ∑ p ∈ P, (Real.log p : ℂ) * χ p * (g p : ℂ)
    have hlog : Real.log (n * Y₂) ^ 2 ≤ 4 * Real.log Y₂ ^ 2 := by
      have hnY : (n : ℝ) ≤ Y₂ := by linarith
      have h1 : 0 ≤ Real.log (n * Y₂) :=
        Real.log_nonneg (one_le_mul_of_one_le_of_one_le hnR (by linarith))
      have h2 : Real.log (n * Y₂) ≤ 2 * Real.log Y₂ := by
        rw [← Real.log_rpow (by linarith), Real.rpow_two, sq]
        exact Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right hnY (by linarith))
      calc Real.log (n * Y₂) ^ 2 ≤ (2 * Real.log Y₂) ^ 2 := pow_le_pow_left₀ h1 h2 2
        _ = 4 * Real.log Y₂ ^ 2 := by ring
    set E1 : ℝ := C1 * B * Real.sqrt Y₂ * (4 * Real.log Y₂ ^ 2)
    have hE1 : 0 ≤ E1 := by positivity
    have hlogE : C1 * B * Real.sqrt Y₂ * Real.log (n * Y₂) ^ 2 ≤ E1 :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    have hb1 : ‖Pχ 1 - (I : ℂ)‖ ≤ E1 :=
      ((hP n 1 Y₁ Y₂ hY₁ hY₁₂ hA₁ g B ⟨hgC, hgs, hgB, hgV⟩).1 rfl).trans hlogE
    have hb2 : ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ n)).erase 1, ‖Pχ χ‖ ≤ E1 := fun χ hχ =>
      ((hP n χ Y₁ Y₂ hY₁ hY₁₂ hA₁ g B ⟨hgC, hgs, hgB, hgV⟩).2 (Finset.ne_of_mem_erase hχ)).trans hlogE
    have hkey : ∑ χ : DirichletCharacter ℂ n, ahat n t χ * Pχ χ - δA t n * (I : ℂ) =
        ahat n t 1 * (Pχ 1 - (I : ℂ)) +
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ n)).erase 1, ahat n t χ * Pχ χ := by
      rw [← Finset.add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ n)), δA_eq_δn, ← ahat_one]
      ring
    rw [hexp, hkey]
    have s1 : ‖ahat n t 1 * (Pχ 1 - (I : ℂ)) +
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ n)).erase 1, ahat n t χ * Pχ χ‖ ≤
        ‖ahat n t 1‖ * E1 + ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ n)).erase 1,
          ‖ahat n t χ‖ * E1 := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_left hb1 (norm_nonneg _)
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ hχ => ?_)
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb2 χ hχ) (norm_nonneg _)
    have s2 : ‖ahat n t 1‖ * E1 + ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ n)).erase 1,
          ‖ahat n t χ‖ * E1 = (∑ χ : DirichletCharacter ℂ n, ‖ahat n t χ‖) * E1 := by
      rw [Finset.sum_mul]
      exact Finset.add_sum_erase _ (fun χ => ‖ahat n t χ‖ * E1) (mem_univ 1)
    have s3 := mul_le_mul_of_nonneg_right (hahat n t) hE1
    have hsum : ‖ahat n t 1 * (Pχ 1 - (I : ℂ)) +
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ n)).erase 1, ahat n t χ * Pχ χ‖ ≤
        C2 * (n : ℝ) ^ (1 / 2 + ε') * E1 := by
      rw [s2] at s1; exact s1.trans s3
    rw [norm_mul]
    have hw : ‖wM M n‖ = (n : ℝ)⁻¹ * Real.exp (-(n : ℝ) / M) := by
      rw [wM, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
    rw [hw]
    calc (n : ℝ)⁻¹ * Real.exp (-(n : ℝ) / M) * ‖ahat n t 1 * (Pχ 1 - (I : ℂ)) +
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ n)).erase 1, ahat n t χ * Pχ χ‖
        ≤ (n : ℝ)⁻¹ * Real.exp (-(n : ℝ) / M) * (C2 * (n : ℝ) ^ (1 / 2 + ε') * E1) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = E * ((n : ℝ)⁻¹ * Real.exp (-(n : ℝ) / M) * (n : ℝ) ^ (1 / 2 + ε')) := by
          simp only [E, E1]; ring
  have hmainsum : ‖∑ n ∈ range N, wM M n * (∑ p ∈ P, L p * (g p : ℂ) * ap p n - δA t n * (I : ℂ))‖ ≤
      E * Z * M ^ (1 / 2 + ε) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hmain).trans ?_)
    rw [← Finset.mul_sum, show E * Z * M ^ (1 / 2 + ε) = E * (Z * M ^ (1 / 2 + ε)) by ring]
    apply mul_le_mul_of_nonneg_left _ hE0
    calc ∑ n ∈ range N, (n : ℝ)⁻¹ * Real.exp (-(n : ℝ) / M) * (n : ℝ) ^ (1 / 2 + ε')
        ≤ ∑ n ∈ range N, M ^ (1 / 2 + 2 * ε') * ((n : ℝ) ^ (1 + ε'))⁻¹ :=
          Finset.sum_le_sum fun n _ => term_rpow_exp_le ε' hε'0 hε'1 M hM n
      _ = M ^ (1 / 2 + 2 * ε') * ∑ n ∈ range N, ((n : ℝ) ^ (1 + ε'))⁻¹ := by rw [Finset.mul_sum]
      _ ≤ M ^ (1 / 2 + 2 * ε') * Z :=
          mul_le_mul_of_nonneg_left (hZs.sum_le_tsum _ (fun _ _ => by positivity)) (by positivity)
      _ = Z * M ^ (1 / 2 + ε) := by rw [show 2 * ε' = ε by simp [hε']; ring]; ring
  -- the tails
  set R : ℝ := (N : ℝ) ^ 3 / (N : ℝ) ^ k
  have hR0 : 0 ≤ R := by positivity
  have hRle : R ≤ 1 / Y₁ ^ (k - 3) := by
    have hNpos : (0 : ℝ) < N := by linarith
    have e2 : (N : ℝ) ^ k = (N : ℝ) ^ 3 * (N : ℝ) ^ (k - 3) := by rw [← pow_add]; congr 1; omega
    simp only [R]
    rw [e2, div_mul_eq_div_div, div_self (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity), one_mul, one_mul]
    exact pow_le_pow_left₀ (by linarith) hNY _
  have hlogp : ∀ p ∈ P, ‖L p‖ ≤ Real.log Y₂ := by
    intro p hp
    simp only [L, Complex.norm_real, Real.norm_eq_abs]
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hPmem p hp).1.two_le
    rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
    exact Real.log_le_log (by linarith) (hPmem p hp).2
  have hcardP : (#P : ℝ) ≤ 2 * Y₂ := by
    have : #P ≤ ⌊Y₂⌋₊ + 1 := (card_filter_le _ _).trans (by rw [card_range])
    have h2 : (⌊Y₂⌋₊ : ℝ) ≤ Y₂ := Nat.floor_le (by linarith)
    calc (#P : ℝ) ≤ (⌊Y₂⌋₊ + 1 : ℕ) := by exact_mod_cast this
      _ ≤ 2 * Y₂ := by push_cast; linarith
  have hIle : ‖(I : ℂ)‖ ≤ B * Y₂ := by
    rw [Complex.norm_real]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := Y₁) (b := Y₂) (f := g)
      (C := B) (fun x _ => by rw [Real.norm_eq_abs]; exact hgB x)
    rw [← hI] at this
    refine this.trans ?_
    rw [abs_of_nonneg (by linarith)]
    nlinarith
  have htail : ‖∑ p ∈ P, L p * (g p : ℂ) * Tp p - Td * (I : ℂ)‖ ≤
      12 * k.factorial * B * M ^ k * Y₂ * (Real.log Y₂ + 1) * R := by
    have hT1 : ∀ p ∈ P, ‖L p * (g p : ℂ) * Tp p‖ ≤
        Real.log Y₂ * B * (3 * 2 * k.factorial * M ^ k * R) := by
      intro p hp
      rw [norm_mul, norm_mul]
      have := (htp p).2
      have hg' : ‖((g p : ℝ) : ℂ)‖ ≤ B := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hgB p
      exact mul_le_mul (mul_le_mul (hlogp p hp) hg' (norm_nonneg _) hlogY) this (norm_nonneg _)
        (by positivity)
    have hT2 : ‖Td * (I : ℂ)‖ ≤ 3 * 1 * k.factorial * M ^ k * R * (B * Y₂) := by
      rw [norm_mul]
      exact mul_le_mul htd.2 hIle (norm_nonneg _) (by positivity)
    calc ‖∑ p ∈ P, L p * (g p : ℂ) * Tp p - Td * (I : ℂ)‖
        ≤ ‖∑ p ∈ P, L p * (g p : ℂ) * Tp p‖ + ‖Td * (I : ℂ)‖ := norm_sub_le _ _
      _ ≤ ∑ p ∈ P, ‖L p * (g p : ℂ) * Tp p‖ + ‖Td * (I : ℂ)‖ := by gcongr; exact norm_sum_le _ _
      _ ≤ ∑ _p ∈ P, Real.log Y₂ * B * (3 * 2 * k.factorial * M ^ k * R) +
            3 * 1 * k.factorial * M ^ k * R * (B * Y₂) := by gcongr with p hp; exact hT1 p hp
      _ = #P * (Real.log Y₂ * B * (6 * k.factorial * M ^ k * R)) +
            3 * k.factorial * M ^ k * R * (B * Y₂) := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ (2 * Y₂) * (Real.log Y₂ * B * (6 * k.factorial * M ^ k * R)) +
            3 * k.factorial * M ^ k * R * (B * Y₂) := by gcongr
      _ ≤ 12 * k.factorial * B * M ^ k * Y₂ * (Real.log Y₂ + 1) * R := by
          have : 0 ≤ k.factorial * B * M ^ k * Y₂ * R := by positivity
          nlinarith
  calc ‖∑ n ∈ range N, wM M n * (∑ p ∈ P, L p * (g p : ℂ) * ap p n - δA t n * (I : ℂ)) +
        (∑ p ∈ P, L p * (g p : ℂ) * Tp p - Td * (I : ℂ))‖
      ≤ E * Z * M ^ (1 / 2 + ε) + 12 * k.factorial * B * M ^ k * Y₂ * (Real.log Y₂ + 1) * R :=
        (norm_add_le _ _).trans (add_le_add hmainsum htail)
    _ ≤ (4 * C1 * C2 * Z + 1) * B * Real.sqrt Y₂ * Real.log Y₂ ^ 2 * M ^ (1 / 2 + ε) +
          12 * k.factorial * B * M ^ k * Y₂ * (Real.log Y₂ + 1) / Y₁ ^ (k - 3) := by
        apply add_le_add
        · simp only [E]
          have : 0 ≤ B * Real.sqrt Y₂ * Real.log Y₂ ^ 2 * M ^ (1 / 2 + ε) := by positivity
          nlinarith
        · rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_left hRle (by positivity)

end CubeMurmurations
