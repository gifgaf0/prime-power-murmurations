import EvenPowerMurmurations.TZero
import EvenPowerMurmurations.CurveFour
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Even exponents, `t = 0`: the ordered-sum limit `Σ_{c ≤ C} W^{(2m)}(c, 0) → π/4`

This file closes the ordered-sum limit for every even exponent `j = 2m` directly inside
`EvenPowerMurmurations`:

* `Wj_two_zero_eq_wA`: `W^{(2)}(c, 0) = wA c` for every `c : ℕ`, proved by comparing multiplicative
  functions on prime powers via `card_zero_even`, `card_sqrt`, `ν_succ`, and `Wj_prime_pow_vanish`.
* `tendsto_sum_wA`: `Σ_{c ≤ C} wA c → π/4` via the Dirichlet convolution `wA = hA ∗ (χ₋₄(n)/n)`
  with `Σ |hA| < ∞`, `Σ hA = 1`, and Leibniz's series for `π/4`.
* **`tendsto_sum_Wj_even_zero`**: `Σ_{c ∈ Icc 1 C} W^{(2m)}(c, 0) → π/4` for every `m : ℕ`.
-/

open Finset CubeMurmurations OddMurmurations ArithmeticFunction

namespace EvenMurmurations

set_option linter.unusedSectionVars false
set_option linter.deprecated false

section LocalPiFour

/-- The non-principal character modulo `4`, `χ₋₄`. -/
private def chi4 (l : ℕ) : ℤ := if l % 4 = 1 then 1 else if l % 4 = 3 then -1 else 0

private def localK (p k : ℕ) : ℤ :=
  if k = 0 then 1
  else if p = 2 then (if k = 1 then 1 else if k = 2 then -4 else 0)
  else (if k = 1 then chi4 p * p + 1 else 0)

private noncomputable def localG (p k : ℕ) : ℝ :=
  if k = 0 then 1 else (localK p k : ℝ) /
    ((p : ℝ) ^ (k - 1) * ((p : ℝ) - 1) * (p : ℝ) ^ (2 * k) * (1 - 1 / (p : ℝ) ^ 2))

private noncomputable def Gc (c : ℕ) : ℝ := c.factorization.prod localG

private lemma Gc_one : Gc 1 = 1 := by simp [Gc]

private lemma Gc_mul {m n : ℕ} (h : m.Coprime n) : Gc (m * n) = Gc m * Gc n := by
  unfold Gc
  rw [Nat.factorization_mul_of_coprime h,
    Finsupp.prod_add_index_of_disjoint h.disjoint_primeFactors]

private lemma Gc_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : Gc (p ^ k) = localG p k := by
  unfold Gc
  rw [hp.factorization_pow, Finsupp.prod_single_index (by simp [localG])]

private lemma sum_le_of_multiplicative {F : ℕ → ℝ} (hF0 : ∀ n, 0 ≤ F n) (hFz : F 0 = 0)
    (hF1 : F 1 = 1) (hFmul : ∀ {m n : ℕ}, m.Coprime n → F (m * n) = F m * F n)
    (hfin : ∀ {p : ℕ}, p.Prime → ∀ e, 4 ≤ e → F (p ^ e) = 0) {B : ℝ}
    (hB : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∏ p ∈ S, ∑ e ∈ Finset.range 4, F (p ^ e) ≤ B)
    (u : Finset ℕ) : ∑ c ∈ u, F c ≤ B := by
  have hFp : ∀ {p : ℕ}, p.Prime → Summable (fun e : ℕ => ‖F (p ^ e)‖) := fun hp =>
    summable_of_ne_finset_zero (s := Finset.range 4) (fun e he => by
      rw [hfin hp e (by simp at he; omega), norm_zero])
  set N := u.sup id + 1
  obtain ⟨-, hsum⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    hF1 hFmul hFp N
  have hmem : ∀ c ∈ u, F c ≠ 0 → c ∈ N.smoothNumbers := fun c hc hFc => by
    have hc0 : c ≠ 0 := by rintro rfl; exact hFc hFz
    refine Nat.mem_smoothNumbers.mpr ⟨hc0, fun p hp => ?_⟩
    have h1 := Nat.le_of_mem_primeFactorsList hp
    have h2 : c ≤ u.sup id := Finset.le_sup (f := id) hc
    omega
  have hfac : ∀ p ∈ N.primesBelow, ∑' e, F (p ^ e) = ∑ e ∈ Finset.range 4, F (p ^ e) :=
    fun p hp => tsum_eq_sum (fun e he =>
      hfin (Nat.prime_of_mem_primesBelow hp) e (by simp at he; omega))
  calc ∑ c ∈ u, F c = ∑ c ∈ u with c ∈ N.smoothNumbers, F c :=
        (Finset.sum_filter_of_ne hmem).symm
    _ = ∑ c ∈ u.subtype (· ∈ N.smoothNumbers), F c := (Finset.sum_subtype_eq_sum_filter _).symm
    _ ≤ ∏ p ∈ N.primesBelow, ∑' e, F (p ^ e) := sum_le_hasSum _ (fun _ _ => hF0 _) hsum
    _ = ∏ p ∈ N.primesBelow, ∑ e ∈ Finset.range 4, F (p ^ e) := Finset.prod_congr rfl hfac
    _ ≤ B := hB _ (fun p hp => Nat.prime_of_mem_primesBelow hp)

private noncomputable def Cser : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2

private lemma summable_Cser : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
  have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  simpa using this

private lemma sum_primes_le_Cser {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ∑ p ∈ S, 1 / (((p - 2 : ℕ) : ℝ) + 1) ^ 2 ≤ Cser := by
  rw [← Finset.sum_image (g := fun p => p - 2) (f := fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2)
    (fun x hx y hy hxy => by
      have := (hS x hx).two_le
      have := (hS y hy).two_le
      simp only at hxy
      omega)]
  exact summable_Cser.sum_le_tsum _ (fun n _ => by positivity)

private lemma prod_le_of_local {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (x d : ℕ → ℝ) {x₂ K : ℝ}
    (hx₂ : 1 ≤ x₂) (hK : 0 ≤ K) (hx0 : ∀ p ∈ S, 0 ≤ x p) (hd : ∀ p ∈ S, 0 ≤ d p)
    (hx : ∀ p ∈ S, x p ≤ (if p = 2 then x₂ else 1) * d p *
      (1 + K * (1 / (((p - 2 : ℕ) : ℝ) + 1) ^ 2))) :
    ∏ p ∈ S, x p ≤ x₂ * (∏ p ∈ S, d p) * Real.exp (K * Cser) := by
  have hh0 : ∀ p : ℕ, 0 ≤ 1 / (((p - 2 : ℕ) : ℝ) + 1) ^ 2 := fun p => by positivity
  calc ∏ p ∈ S, x p ≤ ∏ p ∈ S, ((if p = 2 then x₂ else 1) * d p *
        (1 + K * (1 / (((p - 2 : ℕ) : ℝ) + 1) ^ 2))) := Finset.prod_le_prod₀ hx0 hx
    _ = (∏ p ∈ S, (if p = 2 then x₂ else 1)) * (∏ p ∈ S, d p) *
        ∏ p ∈ S, (1 + K * (1 / (((p - 2 : ℕ) : ℝ) + 1) ^ 2)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    _ ≤ x₂ * (∏ p ∈ S, d p) * Real.exp (K * Cser) := by
        have h1 : ∏ p ∈ S, (if p = 2 then x₂ else 1) ≤ x₂ := by
          rw [Finset.prod_ite_eq']
          split_ifs
          · exact le_rfl
          · exact hx₂
        have h2 : ∏ p ∈ S, (1 + K * (1 / (((p - 2 : ℕ) : ℝ) + 1) ^ 2)) ≤ Real.exp (K * Cser) := by
          calc ∏ p ∈ S, (1 + K * (1 / (((p - 2 : ℕ) : ℝ) + 1) ^ 2))
              ≤ ∏ p ∈ S, Real.exp (K * (1 / (((p - 2 : ℕ) : ℝ) + 1) ^ 2)) :=
                Finset.prod_le_prod₀ (fun p _ => by have := hh0 p; positivity)
                  (fun p _ => by
                    linarith [Real.add_one_le_exp (K * (1 / (((p - 2 : ℕ) : ℝ) + 1) ^ 2))])
            _ = Real.exp (K * ∑ p ∈ S, 1 / (((p - 2 : ℕ) : ℝ) + 1) ^ 2) := by
                rw [Finset.mul_sum, Real.exp_sum]
            _ ≤ Real.exp (K * Cser) :=
                Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sum_primes_le_Cser hS) hK)
        have hd0 : 0 ≤ ∏ p ∈ S, d p := Finset.prod_nonneg hd
        have h10 : 0 ≤ ∏ p ∈ S, (if p = 2 then x₂ else 1) :=
          Finset.prod_nonneg (fun p _ => by split_ifs <;> linarith)
        have h20 : 0 ≤ ∏ p ∈ S, (1 + K * (1 / (((p - 2 : ℕ) : ℝ) + 1) ^ 2)) :=
          Finset.prod_nonneg (fun p _ => by have := hh0 p; positivity)
        gcongr

private lemma chi4_mul (m n : ℕ) : chi4 (m * n) = chi4 m * chi4 n := by
  unfold chi4
  have hm := Nat.mod_lt m (show 4 > 0 by norm_num)
  have hn := Nat.mod_lt n (show 4 > 0 by norm_num)
  rw [Nat.mul_mod]
  interval_cases h1 : m % 4 <;> interval_cases h2 : n % 4 <;> simp

private noncomputable def chiA : ArithmeticFunction ℝ := ⟨fun n => (chi4 n : ℝ) / n, by simp⟩

private lemma chiA_apply (n : ℕ) : chiA n = (chi4 n : ℝ) / n := rfl

private lemma chiA_mul (m n : ℕ) : chiA (m * n) = chiA m * chiA n := by
  rw [chiA_apply, chiA_apply, chiA_apply, chi4_mul]
  push_cast
  rw [div_mul_div_comm]

private lemma chiA_one : chiA 1 = 1 := by
  rw [chiA_apply]; norm_num [chi4]

private lemma isMultiplicative_chiA : chiA.IsMultiplicative := ⟨chiA_one, fun _ => chiA_mul _ _⟩

private noncomputable def chiInv : ArithmeticFunction ℝ :=
  (moebius : ArithmeticFunction ℝ).pmul chiA

private lemma chiInv_apply (n : ℕ) : chiInv n = ((moebius n : ℤ) : ℝ) * chiA n := by
  rw [chiInv, pmul_apply, intCoe_apply]

private lemma chiA_mul_chiInv : chiA * chiInv = 1 := by
  ext n
  rw [ArithmeticFunction.mul_apply]
  have h1 : ∀ x ∈ n.divisorsAntidiagonal, chiA x.1 * chiInv x.2 =
      chiA n * ((zeta : ArithmeticFunction ℤ) x.1 * moebius x.2 : ℤ) := by
    intro x hx
    rw [Nat.mem_divisorsAntidiagonal] at hx
    have hx1 : x.1 ≠ 0 := by
      rintro h; rw [h, zero_mul] at hx; exact hx.2 hx.1.symm
    rw [chiInv_apply, ← hx.1, chiA_mul, natCoe_apply, zeta_apply]
    simp only [hx1, ite_false]
    push_cast
    ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  have h2 : ∑ x ∈ n.divisorsAntidiagonal,
      (((zeta : ArithmeticFunction ℤ) x.1 * moebius x.2 : ℤ) : ℝ)
      = (((zeta : ArithmeticFunction ℤ) * moebius) n : ℝ) := by
    rw [ArithmeticFunction.mul_apply]; push_cast; rfl
  rw [h2, coe_zeta_mul_moebius, ArithmeticFunction.one_apply, ArithmeticFunction.one_apply]
  split_ifs with h
  · subst h; rw [chiA_one]; norm_num
  · simp

private noncomputable def wA : ArithmeticFunction ℝ := ⟨fun n => Gc n * (Nat.totient n : ℝ), by simp⟩

private lemma wA_apply (n : ℕ) : wA n = Gc n * (Nat.totient n : ℝ) := rfl

private lemma isMultiplicative_wA : wA.IsMultiplicative := by
  refine ⟨by simp [wA_apply, Gc_one], fun {m n} h => ?_⟩
  rw [wA_apply, wA_apply, wA_apply, Gc_mul h, Nat.totient_mul h]
  push_cast
  ring

private noncomputable def hA : ArithmeticFunction ℝ := chiInv * wA

private lemma isMultiplicative_chiInv : chiInv.IsMultiplicative :=
  isMultiplicative_moebius.intCast.pmul isMultiplicative_chiA

private lemma isMultiplicative_hA : hA.IsMultiplicative :=
  isMultiplicative_chiInv.mul isMultiplicative_wA

private lemma wA_eq : wA = hA * chiA := by
  rw [hA, mul_comm chiInv wA, mul_assoc, mul_comm chiInv chiA, chiA_mul_chiInv, mul_one]

private lemma conv_prime_pow (f g : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (f * g) (p ^ k) = ∑ i ∈ Finset.range (k + 1), f (p ^ i) * g (p ^ (k - i)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => f a * g b),
    Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  simp only [Function.Embedding.coeFn_mk]
  rw [Nat.pow_div (by simp at hi; omega) hp.pos]

private lemma localG_eq_zero {p k : ℕ} (hk : 3 ≤ k ∨ (p ≠ 2 ∧ 2 ≤ k)) : localG p k = 0 := by
  have hK : localK p k = 0 := by
    unfold localK
    rcases hk with hk | ⟨hp2, hk⟩
    · by_cases hp2 : p = 2
      · simp [hp2, show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega]
      · simp [hp2, show k ≠ 0 by omega, show k ≠ 1 by omega]
    · simp [hp2, show k ≠ 0 by omega, show k ≠ 1 by omega]
  simp [localG, show k ≠ 0 by omega, hK]

private lemma wA_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    wA (p ^ k) = localG p k * (Nat.totient (p ^ k) : ℝ) := by
  rw [wA_apply, Gc_prime_pow hp]

private lemma chiInv_prime_pow_zero {p : ℕ} (hp : p.Prime) {i : ℕ} (hi : 2 ≤ i) :
    chiInv (p ^ i) = 0 := by
  rw [chiInv_apply, moebius_apply_prime_pow hp (by omega)]
  simp [show i ≠ 1 by omega]

private lemma hA_prime_pow_zero {p : ℕ} (hp : p.Prime) {e : ℕ} (he : 4 ≤ e) : hA (p ^ e) = 0 := by
  rw [hA, conv_prime_pow _ _ hp]
  refine Finset.sum_eq_zero (fun i hi => ?_)
  by_cases h : 2 ≤ i
  · rw [chiInv_prime_pow_zero hp h, zero_mul]
  · rw [wA_prime_pow hp, localG_eq_zero (Or.inl (by simp at hi; omega)), zero_mul, mul_zero]

private lemma hA_local (p : ℕ) (hp : p.Prime) :
    hA (p ^ 1) = wA (p ^ 1) - chi4 p / p ∧
    hA (p ^ 2) = wA (p ^ 2) - chi4 p / p * wA (p ^ 1) ∧
    hA (p ^ 3) = - (chi4 p / p * wA (p ^ 2)) := by
  have c0 : chiInv (p ^ 0) = 1 := by rw [pow_zero, chiInv_apply, moebius_apply_one, chiA_one]; simp
  have c1 : chiInv (p ^ 1) = - (chi4 p / p) := by
    rw [pow_one, chiInv_apply, moebius_apply_prime hp, chiA_apply]; push_cast; ring
  have c2 := chiInv_prime_pow_zero hp (le_refl 2)
  have c3 := chiInv_prime_pow_zero hp (show 2 ≤ 3 by norm_num)
  have w0 : wA (p ^ 0) = 1 := by rw [pow_zero, wA_apply, Gc_one]; simp
  have w3 : wA (p ^ 3) = 0 := by rw [wA_prime_pow hp, localG_eq_zero (Or.inl le_rfl), zero_mul]
  simp only [hA, conv_prime_pow _ _ hp, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.reduceSub, Nat.sub_zero, Nat.sub_self, c0, c1, c2, c3, w0, w3]
  refine ⟨by ring, by ring, by ring⟩

private lemma chi4_odd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : chi4 p = 1 ∨ chi4 p = -1 := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  unfold chi4
  have : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases this with h | h <;> simp [h]

private lemma wA_one_odd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    wA (p ^ 1) = ((chi4 p : ℝ) * p + 1) / ((p : ℝ) ^ 2 - 1) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rw [wA_prime_pow hp, Nat.totient_prime_pow hp (by norm_num)]
  unfold localG localK
  simp only [one_ne_zero, ite_false, hp2, ite_true, Nat.sub_self, pow_zero, one_mul, mul_one]
  rw [Nat.cast_sub hp.one_le]
  push_cast
  have hq : (p : ℝ) - 1 ≠ 0 := by linarith
  have hq2 : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  field_simp

private lemma hA_euler (p : ℕ) (hp : p.Prime) : ∑ e ∈ Finset.range 4, hA (p ^ e) = 1 := by
  obtain ⟨h1, h2, h3⟩ := hA_local p hp
  have hz : hA (p ^ 0) = 1 := by rw [pow_zero]; exact isMultiplicative_hA.map_one
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hz, h1, h2, h3]
  by_cases hp2 : p = 2
  · subst hp2
    have e1 : wA (2 ^ 1) = 1 / 3 := by
      rw [wA_prime_pow Nat.prime_two]; norm_num [localG, localK]
    have e2 : wA (2 ^ 2) = -1 / 3 := by
      rw [wA_prime_pow Nat.prime_two, Nat.totient_prime_pow Nat.prime_two (by norm_num)]
      norm_num [localG, localK]
    rw [e1, e2]; norm_num [chi4]
  · have e2 : wA (p ^ 2) = 0 := by
      rw [wA_prime_pow hp, localG_eq_zero (Or.inr ⟨hp2, le_rfl⟩), zero_mul]
    rw [e2, wA_one_odd p hp hp2]
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hq2 : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    rcases chi4_odd p hp hp2 with hc | hc <;> rw [hc] <;> push_cast <;> field_simp <;> ring

private lemma hA_local_bound (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∑ e ∈ Finset.range 4, |hA (p ^ e)| ≤ 1 + 2 * (1 / (((p - 2 : ℕ) : ℝ) + 1) ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := hA_local p hp
  have hz : hA (p ^ 0) = 1 := by rw [pow_zero]; exact isMultiplicative_hA.map_one
  have e2 : wA (p ^ 2) = 0 := by
    rw [wA_prime_pow hp, localG_eq_zero (Or.inr ⟨hp2, le_rfl⟩), zero_mul]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hz, h1, h2, h3, e2,
    wA_one_odd p hp hp2]
  have h2' : 2 ≤ p := hp.two_le
  have hp3 : (3 : ℝ) ≤ p := by
    have : 3 ≤ p := by omega
    exact_mod_cast this
  have hcast : ((p - 2 : ℕ) : ℝ) + 1 = (p : ℝ) - 1 := by
    rw [Nat.cast_sub h2']; push_cast; ring
  rw [hcast]
  have hq : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hq2 : (0 : ℝ) < (p : ℝ) ^ 2 - 1 := by nlinarith
  have hp0 : (0 : ℝ) < p := by linarith
  rcases chi4_odd p hp hp2 with hc | hc <;> rw [hc] <;> push_cast
  · have ea : (1 * (p : ℝ) + 1) / ((p : ℝ) ^ 2 - 1) - 1 / p = 1 / (p * ((p : ℝ) - 1)) := by
      field_simp; ring
    have eb : (0 : ℝ) - 1 / p * ((1 * (p : ℝ) + 1) / ((p : ℝ) ^ 2 - 1)) =
        -(1 / (p * ((p : ℝ) - 1))) := by
      field_simp; ring
    rw [ea, eb, abs_neg, mul_zero, neg_zero, abs_zero, abs_one,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (p * ((p : ℝ) - 1)))]
    have : 1 / (p * ((p : ℝ) - 1)) ≤ 1 / ((p : ℝ) - 1) ^ 2 := by
      apply one_div_le_one_div_of_le (by positivity); nlinarith
    linarith
  · have ea : (-1 * (p : ℝ) + 1) / ((p : ℝ) ^ 2 - 1) - -1 / p = 1 / (p * ((p : ℝ) + 1)) := by
      field_simp; ring
    have eb : (0 : ℝ) - -1 / p * ((-1 * (p : ℝ) + 1) / ((p : ℝ) ^ 2 - 1)) =
        -(1 / (p * ((p : ℝ) + 1))) := by
      field_simp; ring
    rw [ea, eb, abs_neg, mul_zero, neg_zero, abs_zero, abs_one,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (p * ((p : ℝ) + 1)))]
    have : 1 / (p * ((p : ℝ) + 1)) ≤ 1 / ((p : ℝ) - 1) ^ 2 := by
      apply one_div_le_one_div_of_le (by positivity); nlinarith
    linarith

private lemma sum_abs_hA_le (u : Finset ℕ) :
    ∑ c ∈ u, |hA c| ≤ (∑ e ∈ Finset.range 4, |hA (2 ^ e)| + 1) * 1 * Real.exp (2 * Cser) := by
  refine sum_le_of_multiplicative (F := fun c => |hA c|) (fun _ => abs_nonneg _)
    (by simp) (by simp [isMultiplicative_hA.map_one])
    (fun h => by simp only [isMultiplicative_hA.map_mul_of_coprime h, abs_mul])
    (fun hp e he => by simp [hA_prime_pow_zero hp he]) (fun S hS => ?_) u
  have hb := prod_le_of_local hS (fun p => ∑ e ∈ Finset.range 4, |hA (p ^ e)|) (fun _ => 1)
    (x₂ := ∑ e ∈ Finset.range 4, |hA (2 ^ e)| + 1) (K := 2)
    (by have : 0 ≤ ∑ e ∈ Finset.range 4, |hA (2 ^ e)| :=
          Finset.sum_nonneg (fun _ _ => abs_nonneg _)
        linarith) (by norm_num)
    (fun p _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (fun _ _ => zero_le_one)
    (fun p hp => ?_)
  · simpa using hb
  · have hh0 : 0 ≤ 1 / (((p - 2 : ℕ) : ℝ) + 1) ^ 2 := by positivity
    by_cases hp2 : p = 2
    · subst hp2
      simp only [ite_true, mul_one]
      set y := 1 / (((2 - 2 : ℕ) : ℝ) + 1) ^ 2
      have hx : 0 ≤ ∑ e ∈ Finset.range 4, |hA (2 ^ e)| :=
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have : (∑ e ∈ Finset.range 4, |hA (2 ^ e)| + 1) * 1 ≤
          (∑ e ∈ Finset.range 4, |hA (2 ^ e)| + 1) * (1 + 2 * y) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    · simp only [hp2, ite_false, one_mul]
      exact hA_local_bound p (hS p hp) hp2

private lemma summable_abs_hA : Summable (fun n => |hA n|) :=
  summable_of_sum_le (fun _ => abs_nonneg _) sum_abs_hA_le

private lemma tsum_hA : ∑' n, hA n = 1 := by
  have h := EulerProduct.eulerProduct_tprod (f := fun n => hA n) isMultiplicative_hA.map_one
    (fun h => isMultiplicative_hA.map_mul_of_coprime h)
    (by simpa [Real.norm_eq_abs] using summable_abs_hA) (by simp)
  rw [← h]
  have : ∀ p : Nat.Primes, ∑' e, hA ((p : ℕ) ^ e) = 1 := fun p => by
    rw [tsum_eq_sum (s := Finset.range 4) (fun e he =>
      hA_prime_pow_zero p.2 (by simp at he; omega))]
    exact hA_euler p p.2
  simp only [this, tprod_one]

private noncomputable def Achi (X : ℕ) : ℝ := ∑ m ∈ Finset.Ioc 0 X, chiA m

private lemma Achi_eq (X : ℕ) :
    Achi X = ∑ i ∈ Finset.range ((X + 1) / 2), (-1 : ℝ) ^ i / (2 * i + 1) := by
  induction X with
  | zero => simp [Achi]
  | succ X ih =>
    rw [Achi, Finset.sum_Ioc_succ_top (Nat.zero_le X), ← Achi, ih]
    obtain ⟨j, rfl | rfl⟩ : ∃ j, X = 2 * j ∨ X = 2 * j + 1 := ⟨X / 2, by omega⟩
    · rw [show (2 * j + 1) / 2 = j by omega, show (2 * j + 1 + 1) / 2 = j + 1 by omega,
        Finset.sum_range_succ, chiA_apply]
      congr 1
      have hc : (chi4 (2 * j + 1) : ℝ) = (-1) ^ j := by
        rcases Nat.even_or_odd j with ⟨r, hr⟩ | ⟨r, hr⟩
        · subst hr
          rw [Even.neg_one_pow ⟨r, rfl⟩]
          norm_num [chi4, show (2 * (r + r) + 1) % 4 = 1 by omega]
        · subst hr
          rw [Odd.neg_one_pow ⟨r, rfl⟩]
          norm_num [chi4, show (2 * (2 * r + 1) + 1) % 4 = 3 by omega]
      rw [hc]
      push_cast
      ring
    · rw [show (2 * j + 1 + 1) / 2 = j + 1 by omega, show (2 * j + 1 + 1 + 1) / 2 = j + 1 by omega,
        chiA_apply]
      have hc : chi4 (2 * j + 1 + 1) = 0 := by
        unfold chi4
        simp only [show ¬ ((2 * j + 1 + 1) % 4 = 1) by omega,
          show ¬ ((2 * j + 1 + 1) % 4 = 3) by omega, ite_false]
      rw [hc]
      simp

private lemma tendsto_Achi : Filter.Tendsto Achi Filter.atTop (nhds (Real.pi / 4)) := by
  rw [show Achi = fun X => ∑ i ∈ Finset.range ((X + 1) / 2), (-1 : ℝ) ^ i / (2 * i + 1) from
    funext Achi_eq]
  exact Real.tendsto_sum_pi_div_four.comp
    (Filter.tendsto_atTop_atTop.mpr (fun b => ⟨2 * b, fun a ha => by omega⟩))

private lemma tendsto_sum_wA :
    Filter.Tendsto (fun C => ∑ c ∈ Finset.Ioc 0 C, wA c) Filter.atTop (nhds (Real.pi / 4)) := by
  obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto Achi tendsto_Achi).exists_norm_le
  have hM' : ∀ X, |Achi X| ≤ M := fun X => by
    simpa [Real.norm_eq_abs] using hM (Achi X) ⟨X, rfl⟩
  have hsplit : ∀ C, ∑ c ∈ Finset.Ioc 0 C, wA c = ∑' n, hA n * Achi (C / n) := by
    intro C
    rw [wA_eq, sum_Ioc_mul_eq_sum_sum]
    rw [tsum_eq_sum (s := Finset.Ioc 0 C) (fun n hn => ?_)]
    · rfl
    · rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp
      · have : C < n := by simp at hn; omega
        rw [Nat.div_eq_of_lt this]
        simp [Achi]
  simp_rw [hsplit]
  have hlim : Real.pi / 4 = ∑' n, hA n * (Real.pi / 4) := by
    rw [tsum_mul_right, tsum_hA, one_mul]
  rw [hlim]
  refine tendsto_tsum_of_dominated_convergence (bound := fun n => |hA n| * M)
    (summable_abs_hA.mul_right M) (fun n => ?_) (Filter.Eventually.of_forall (fun C n => ?_))
  · rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp
    · exact (tendsto_Achi.comp (Nat.tendsto_div_const_atTop hn0.ne')).const_mul (hA n)
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hM' _) (abs_nonneg _)

end LocalPiFour

section Bridge

private lemma ν_two_zero_eq (p : ℕ) [hp : Fact p.Prime] (i : ℕ) :
    ν p 2 i 0 = (#{β : ZMod (p ^ i) | β * (0 - β) = 1} : ℂ) := by
  have : NeZero (p ^ i) := ⟨pow_ne_zero i hp.out.ne_zero⟩
  unfold ν cnt
  simp only [Int.cast_zero]
  have hcongr : ∀ b : (ZMod (p ^ i))ˣ,
      #{α : ZMod (p ^ i) | α * (0 - α) = (b : ZMod (p ^ i)) ^ 2} =
      #{β : ZMod (p ^ i) | β * (0 - β) = 1} := fun b => by
    simpa using card_zero_even (q := p ^ i) 1 b
  simp_rw [hcongr]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, smul_eq_mul]
  push_cast
  have hφ : (Nat.totient (p ^ i) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (pow_pos hp.out.pos i)).ne'
  field_simp [hφ]

private lemma zmod4_no_neg_one_sq : ∀ x : ZMod 4, x * (0 - x) ≠ 1 := by decide

private lemma card_neg_one_sq_two_one : #{β : ZMod (2 ^ 1) | β * (0 - β) = 1} = 1 := by decide

private lemma card_neg_one_sq_two_ge_two {i : ℕ} (hi : 2 ≤ i) :
    #{β : ZMod (2 ^ i) | β * (0 - β) = 1} = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro β _ hβ
  have hdvd : (4 : ℕ) ∣ 2 ^ i := by
    change 2 ^ 2 ∣ 2 ^ i
    exact Nat.pow_dvd_pow 2 hi
  let f : ZMod (2 ^ i) →+* ZMod 4 := ZMod.castHom hdvd (ZMod 4)
  have hf := congrArg f hβ
  simp only [map_mul, map_sub, _root_.map_zero, map_one] at hf
  exact zmod4_no_neg_one_sq (f β) hf

private lemma Wj_two_zero_two_pow (k : ℕ) (hk : 1 ≤ k) :
    Wj 2 0 (2 ^ k) = (wA (2 ^ k) : ℂ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hν0 : ν 2 2 0 0 = 1 := ν_zero 2 2 0
  have hν1 : ν 2 2 1 0 = 1 := by
    rw [ν_two_zero_eq 2 1, card_neg_one_sq_two_one]; norm_num
  have hνge2 : ∀ i, 2 ≤ i → ν 2 2 i 0 = 0 := fun i hi => by
    rw [ν_two_zero_eq 2 i, card_neg_one_sq_two_ge_two hi]; norm_num
  rcases k with _ | _ | _ | k
  · omega
  · have hsucc := ν_succ 2 2 0 0
    rw [hν1, hν0] at hsucc
    simp only [ite_true] at hsucc
    have hR : Rn 2 2 1 0 = 1 := by linear_combination 2 * hsucc.symm
    rw [Wj_prime_pow 2 0 2 1 le_rfl, hR, wA_prime_pow Nat.prime_two 1]
    unfold Gt localG localK
    norm_num
  · have hsucc := ν_succ 2 2 1 0
    rw [hνge2 2 le_rfl, hν1] at hsucc
    simp only [Nat.one_ne_zero, ite_false, one_mul] at hsucc
    have hR : Rn 2 2 2 0 = -4 := by linear_combination 4 * hsucc.symm
    rw [Wj_prime_pow 2 0 2 2 (by omega), hR, wA_prime_pow Nat.prime_two 2,
      Nat.totient_prime_pow Nat.prime_two (by omega)]
    unfold Gt localG localK
    norm_num
  · have hsucc := ν_succ 2 2 (k + 2) 0
    rw [hνge2 (k + 3) (by omega), hνge2 (k + 2) (by omega)] at hsucc
    simp only [show k + 2 ≠ 0 by omega, ite_false, mul_zero, zero_add] at hsucc
    have hinv : ((2 : ℂ)⁻¹) ^ (k + 3) ≠ 0 := pow_ne_zero _ (inv_ne_zero (by norm_num))
    have hR : Rn 2 2 (k + 3) 0 = 0 := by
      rcases mul_eq_zero.mp hsucc.symm with h | h
      · exact h
      · exact absurd h hinv
    rw [Wj_prime_pow 2 0 2 (k + 3) (by omega), hR, mul_zero, wA_prime_pow Nat.prime_two (k + 3),
      localG_eq_zero (Or.inl (by omega)), zero_mul, Complex.ofReal_zero]

private lemma card_neg_one_sq_cast {n m : ℕ} [NeZero n] [NeZero m] (h : n = m) :
    #{β : ZMod n | β * (0 - β) = 1} = #{β : ZMod m | β * (0 - β) = 1} := by
  subst h; rfl

private lemma card_neg_one_sq_odd_prime (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    (#{β : ZMod p | β * (0 - β) = 1} : ℤ) = chi4 p + 1 := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
  have h2z : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    have hge := hp.out.two_le
    omega
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hmod with h1 | h3
  · have hsq : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    obtain ⟨s, hs'⟩ := hsq
    have hs : s ^ 2 = -1 := by linear_combination -hs'
    have hs0 : s ≠ 0 := by
      intro h; rw [h, zero_pow two_ne_zero] at hs; exact zero_ne_one (by linear_combination -hs)
    have hne : s ≠ -s := by
      intro h
      have : (2 : ZMod p) * s = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h2 | hs'
      · exact h2z h2
      · exact hs0 hs'
    have hset : ({β : ZMod p | β * (0 - β) = 1} : Finset (ZMod p)) = {s, -s} := by
      ext β
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hβ
        have hdiff : (β - s) * (β + s) = 0 := by linear_combination -hβ - hs
        rcases mul_eq_zero.mp hdiff with h | h
        · left; linear_combination h
        · right; linear_combination h
      · rintro (rfl | rfl) <;> linear_combination -hs
    rw [hset, Finset.card_pair hne]
    simp [chi4, h1]
  · have hnsq : ¬ ∃ s : ZMod p, s ^ 2 = -1 := by
      rintro ⟨s, hs⟩
      have : IsSquare (-1 : ZMod p) := ⟨s, by linear_combination -hs⟩
      rw [ZMod.exists_sq_eq_neg_one_iff] at this
      omega
    have hset : ({β : ZMod p | β * (0 - β) = 1} : Finset (ZMod p)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro β _ hβ
      exact hnsq ⟨β, by linear_combination -hβ⟩
    rw [hset, Finset.card_empty]
    simp [chi4, h3]

private lemma Wj_two_zero_odd_pow (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ) (hk : 1 ≤ k) :
    Wj 2 0 (p ^ k) = (wA (p ^ k) : ℂ) := by
  rcases k with _ | _ | k
  · omega
  · have : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.out.ne_zero⟩
    have hcard_int : (#{β : ZMod (p ^ 1) | β * (0 - β) = 1} : ℤ) = chi4 p + 1 := by
      rw [card_neg_one_sq_cast (pow_one p), card_neg_one_sq_odd_prime p hp2]
    have hν1 : ν p 2 1 0 = (chi4 p : ℂ) + 1 := by
      rw [ν_two_zero_eq p 1]
      exact_mod_cast hcard_int
    have hsucc := ν_succ p 2 0 0
    rw [hν1, ν_zero p 2 0] at hsucc
    simp only [ite_true, mul_one] at hsucc
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hR : Rn p 2 1 0 = (chi4 p : ℂ) * p + 1 := by
      have h1 : Rn p 2 1 0 * (p : ℂ)⁻¹ = (chi4 p : ℂ) + (p : ℂ)⁻¹ := by
        linear_combination -hsucc
      have h2 := congrArg (fun z => z * (p : ℂ)) h1
      rw [mul_assoc, inv_mul_cancel₀ hp0, mul_one, add_mul, inv_mul_cancel₀ hp0] at h2
      exact h2
    rw [Wj_prime_pow 2 0 p 1 le_rfl, hR, wA_one_odd p hp.out hp2]
    unfold Gt
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    have hq2r : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    have hq2c : (p : ℂ) ^ 2 - 1 ≠ 0 := by exact_mod_cast hq2r
    push_cast
    field_simp [hp0, hq2c]
  · have hndvd : ¬ p ∣ 2 := fun h => hp2 (Nat.Prime.eq_two_or_odd hp.out |>.resolve_right (by
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h
      have hge := hp.out.two_le
      omega))
    have hsb : sBound p 2 = 1 := by unfold sBound; rw [if_pos hndvd]
    rw [Wj_prime_pow_vanish 2 0 p (by norm_num) (k + 2) (by omega),
      wA_prime_pow hp.out (k + 2), localG_eq_zero (Or.inr ⟨hp2, by omega⟩),
      zero_mul, Complex.ofReal_zero]

/-- `W^{(2)}(c, 0) = wA(c)` for every `c : ℕ`. -/
theorem Wj_two_zero_eq_wA (c : ℕ) : Wj 2 0 c = (wA c : ℂ) := by
  induction c using Nat.recOnPosPrimePosCoprime with
  | zero => simp [Wj_zero]
  | one => simp [Wj_one, isMultiplicative_wA.map_one]
  | prime_pow p k hp hk =>
      have : Fact p.Prime := ⟨hp⟩
      by_cases hp2 : p = 2
      · subst hp2; exact Wj_two_zero_two_pow k hk
      · exact Wj_two_zero_odd_pow p hp2 k hk
  | coprime a b ha hb hcop iha ihb =>
      rw [Wj_mul 2 0 hcop, iha, ihb, isMultiplicative_wA.map_mul_of_coprime hcop]
      push_cast; rfl

/-- **Ordered-sum limit at `t = 0` for every even exponent `j = 2m`**:
`Σ_{c ≤ C} W^{(2m)}(c, 0) → π/4` as `C → ∞`. -/
theorem tendsto_sum_Wj_even_zero (m : ℕ) :
    Filter.Tendsto (fun C => ∑ c ∈ Finset.Icc 1 C, Wj (2 * m) 0 c)
      Filter.atTop (nhds ((Real.pi / 4 : ℝ) : ℂ)) := by
  have heq : (fun C => ∑ c ∈ Finset.Icc 1 C, Wj (2 * m) 0 c) =
      fun C => ((∑ c ∈ Finset.Ioc 0 C, wA c : ℝ) : ℂ) := by
    ext C
    rw [sum_Wj_even_zero, show Finset.Icc 1 C = Finset.Ioc 0 C by ext x; simp; omega]
    push_cast
    exact Finset.sum_congr rfl fun c _ => Wj_two_zero_eq_wA c
  rw [heq]
  exact (Complex.continuous_ofReal.tendsto (Real.pi / 4)).comp tendsto_sum_wA

end Bridge

end EvenMurmurations
