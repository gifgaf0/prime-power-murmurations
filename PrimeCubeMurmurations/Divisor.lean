import PrimeCubeMurmurations.ImportsE

/-!
# A divisor-type bound

`factorization_prod_le`: if `0 ≤ h k ≤ A (k + 1)^D` for every `k`, then for every `ε > 0` there is
`C` with `∏_{p^k ∥ n} h(k) ≤ C n^ε` for all `n ≥ 1`. The classical proof: for `p^ε ≥ A 2^D` each
factor is at most `p^{kε}`; for the finitely many smaller primes each factor is at most a constant
times `p^{kε}`, because `(k + 1)^D 2^{−kε}` is bounded.

`card_divisors_le`: in particular `τ(n) ≤ C n^ε`.
-/

open Finset Filter Topology

namespace CubeMurmurations

/-- `(k + 1)^D ≤ M r^k` for every `k`, if `r > 1`. -/
lemma poly_le_exp (D : ℕ) {r : ℝ} (hr : 1 < r) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ k : ℕ, ((k : ℝ) + 1) ^ D ≤ M * r ^ k := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt D hr
  have ht' : Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ D / r ^ (k + 1)) atTop (𝓝 0) := by
    have := ht.comp (tendsto_add_atTop_nat 1)
    convert this using 2 with k
    simp [Function.comp]
  obtain ⟨M0, hM0⟩ := ht'.bddAbove_range
  have hr0 : 0 < r := by linarith
  refine ⟨max (M0 * r) 1, le_max_right _ _, fun k => ?_⟩
  have hk : ((k : ℝ) + 1) ^ D / r ^ (k + 1) ≤ M0 := hM0 ⟨k, rfl⟩
  have hpos : 0 < r ^ (k + 1) := pow_pos hr0 _
  rw [div_le_iff₀ hpos] at hk
  calc ((k : ℝ) + 1) ^ D ≤ M0 * r ^ (k + 1) := hk
    _ = (M0 * r) * r ^ k := by ring
    _ ≤ max (M0 * r) 1 * r ^ k :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_pos hr0 _).le

/-- **A divisor-type bound.** -/
theorem factorization_prod_le (h : ℕ → ℝ) (h0 : ∀ k, 0 ≤ h k) (A : ℝ) (hA : 1 ≤ A) (D : ℕ)
    (hh : ∀ k, h k ≤ A * ((k : ℝ) + 1) ^ D) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 →
      ∏ p ∈ n.primeFactors, h (n.factorization p) ≤ C * (n : ℝ) ^ ε := by
  have hr : (1 : ℝ) < 2 ^ ε := Real.one_lt_rpow (by norm_num) hε
  obtain ⟨M, hM1, hM⟩ := poly_le_exp D hr
  set B : ℝ := A * 2 ^ D with hB
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ (by norm_num))
  set P0 : ℕ := ⌈B ^ (1 / ε)⌉₊ with hP0
  set L : ℝ := A * M with hL
  have hL1 : 1 ≤ L := one_le_mul_of_one_le_of_one_le hA hM1
  refine ⟨L ^ P0, pow_pos (by linarith) _, fun n hn => ?_⟩
  -- the factor bound at each prime
  have hfac : ∀ p ∈ n.primeFactors, h (n.factorization p) ≤
      (if p < P0 then L else 1) * ((p : ℝ) ^ (n.factorization p)) ^ ε := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    set k := n.factorization p
    have hk1 : 1 ≤ k := (Nat.Prime.factorization_pos_of_dvd hpp hn (Nat.dvd_of_mem_primeFactors hp))
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hp0 : (0 : ℝ) ≤ p := by linarith
    have hpow : ((p : ℝ) ^ k) ^ ε = ((p : ℝ) ^ ε) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp0, mul_comm, Real.rpow_mul hp0, Real.rpow_natCast]
    rw [hpow]
    split_ifs with hsmall
    · -- small prime
      calc h k ≤ A * ((k : ℝ) + 1) ^ D := hh k
        _ ≤ A * (M * (2 ^ ε) ^ k) := mul_le_mul_of_nonneg_left (hM k) (by linarith)
        _ = L * (2 ^ ε) ^ k := by rw [hL]; ring
        _ ≤ L * ((p : ℝ) ^ ε) ^ k := by
            apply mul_le_mul_of_nonneg_left _ (by linarith)
            exact pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hp2 hε.le) k
    · -- large prime: `p^ε ≥ B`
      have hpB : B ≤ (p : ℝ) ^ ε := by
        have h1 : B ^ (1 / ε) ≤ (p : ℝ) := by
          have := Nat.le_ceil (B ^ (1 / ε))
          have hP : (P0 : ℝ) ≤ p := by exact_mod_cast not_lt.mp hsmall
          linarith
        have := Real.rpow_le_rpow (by positivity) h1 hε.le
        rwa [← Real.rpow_mul (by linarith), one_div_mul_cancel hε.ne', Real.rpow_one] at this
      have hk2 : ((k : ℝ) + 1) ≤ 2 ^ k := by
        have : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
        exact_mod_cast this
      calc h k ≤ A * ((k : ℝ) + 1) ^ D := hh k
        _ ≤ A ^ k * (2 ^ k) ^ D := by
            apply mul_le_mul (le_self_pow₀ hA (by omega))
              (pow_le_pow_left₀ (by positivity) hk2 D) (by positivity) (by positivity)
        _ = B ^ k := by rw [hB, mul_pow, ← pow_mul, ← pow_mul, mul_comm D k]
        _ ≤ ((p : ℝ) ^ ε) ^ k := pow_le_pow_left₀ (by linarith) hpB k
        _ = 1 * ((p : ℝ) ^ ε) ^ k := (one_mul _).symm
  calc ∏ p ∈ n.primeFactors, h (n.factorization p)
      ≤ ∏ p ∈ n.primeFactors, ((if p < P0 then L else 1) * ((p : ℝ) ^ (n.factorization p)) ^ ε) :=
        Finset.prod_le_prod₀ (fun p _ => h0 _) hfac
    _ = (∏ p ∈ n.primeFactors, (if p < P0 then L else 1)) *
          (∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p))) ^ ε := by
        rw [Finset.prod_mul_distrib, Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    _ = (∏ p ∈ n.primeFactors, (if p < P0 then L else 1)) * (n : ℝ) ^ ε := by
        congr 2
        have := Nat.prod_factorization_pow_eq_self hn
        rw [Nat.prod_factorization_eq_prod_primeFactors] at this
        exact_mod_cast this
    _ ≤ L ^ P0 * (n : ℝ) ^ ε := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        apply pow_le_pow_right₀ hL1
        calc #(n.primeFactors.filter (· < P0)) ≤ #(range P0) := by
              apply Finset.card_le_card
              intro p hp
              simp only [mem_filter] at hp
              exact mem_range.mpr hp.2
          _ = P0 := card_range P0

/-- **The divisor bound** `τ(n) ≤ C n^ε`. -/
theorem card_divisors_le (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 → (#n.divisors : ℝ) ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨C, hC, hb⟩ := factorization_prod_le (fun k => (k : ℝ) + 1) (fun k => by positivity)
    1 le_rfl 1 (fun k => by simp) ε hε
  refine ⟨C, hC, fun n hn => ?_⟩
  rw [Nat.card_divisors hn]
  push_cast
  exact hb n hn

end CubeMurmurations
