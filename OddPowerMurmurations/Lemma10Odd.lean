import OddPowerMurmurations.GlobalOdd
import OddPowerMurmurations.SecondMomentOdd
import PrimeCubeMurmurations.FMLimit

/-!
# Lemma 10 for every odd exponent `j`: `F^{(j)}_M(t) → f_j(t)`, uniformly in `t`

`F^{(j)}_M(t) = Σ_n δ^{(j)}_t(n) n⁻¹ e^{−n/M}` (`FMj`), with `δ^{(j)}_t = λ ∗ ν^{(j)}_t` (`δAj`, equal to
the `δnj` of `SecondMomentOdd`). `lemma10j`: for odd `j` and `0 < ε < 1/2` there is `C` with
`|F^{(j)}_M(t) − f_j(t)| ≤ C M^{−1/2+ε}` for every `t ∈ ℤ` and `M > 0`.

The proof is the one of `FMLimit` (`j = 3`) with three changes:
* `ν^{(j)}_t` is multiplicative for every `j` (`cntj_mul`), so `δ^{(j)}_t = h ∗ 𝟙_□` (`δAj_eq_conv`);
* `h(pᵉ) = 0` for `e > sBound p j` (`hlocj_vanish`), so at most the levels `e < j + 3` occur;
* `|h(p)| ≤ 2j p^{−1/2}` for every odd prime `p` (`norm_hlocj_one_le`), from the Gauss-sum formula
  of `GaussGeneral`; the primes `p ∣ 2j` contribute a constant `A_j` each.
The square sum, the weight bound `1 − e^{−y} ≤ y^{1/2−ε}` and the rearrangement are reused.
`f_j(t) = Σ_n δ^{(j)}_t(n)/n` comes from Theorem D for odd `j` (`fj_eq_tsum`).
-/

open Finset CubeMurmurations

namespace OddMurmurations

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false

/-! ## Multiplicativity of the local count, for every `j` -/

/-- **`ν^{(j)}_t` is multiplicative**: the local count is multiplicative in the modulus. -/
theorem cntj_mul {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁.Coprime q₂) (j : ℕ) (t : ℤ) :
    cnt (q := q₁ * q₂) j (t : ZMod (q₁ * q₂)) =
      cnt (q := q₁) j (t : ZMod q₁) * cnt (q := q₂) j (t : ZMod q₂) := by
  set e := ZMod.chineseRemainder h
  let E : (ZMod (q₁ * q₂))ˣ ≃ (ZMod q₁)ˣ × (ZMod q₂)ˣ :=
    ((Units.mapEquiv e.toMulEquiv).trans MulEquiv.prodUnits).toEquiv
  have hE : ∀ x : (ZMod (q₁ * q₂))ˣ, ((E x).1 : ZMod q₁) = (e x).1 ∧ ((E x).2 : ZMod q₂) = (e x).2 :=
    fun x => ⟨rfl, rfl⟩
  have hT : e (t : ZMod (q₁ * q₂)) = ((t : ZMod q₁), (t : ZMod q₂)) := by
    rw [map_intCast]; rfl
  unfold cnt
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← Fintype.sum_equiv E
    (fun x => #{α : ZMod q₁ | α * ((t : ZMod q₁) - α) = ((E x).1 : ZMod q₁) ^ j} *
      #{α : ZMod q₂ | α * ((t : ZMod q₂) - α) = ((E x).2 : ZMod q₂) ^ j}) _ (fun x => rfl)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [card_hyp_mul h, hT, map_pow, (hE x).1, (hE x).2]
  rfl

/-! ## `ν^{(j)}`, `δ^{(j)}` as arithmetic functions -/

/-- `ν^{(j)}_t(q)` (`0` at `q = 0`). -/
noncomputable def νcj (j : ℕ) (t : ℤ) (q : ℕ) : ℂ :=
  if h : q = 0 then 0 else
    haveI : NeZero q := ⟨h⟩
    (cnt (q := q) j (t : ZMod q) : ℂ) / (q.totient : ℂ)

lemma νcj_eq (j : ℕ) (t : ℤ) (q : ℕ) [NeZero q] :
    νcj j t q = (cnt (q := q) j (t : ZMod q) : ℂ) / (q.totient : ℂ) := by
  unfold νcj; rw [dif_neg (NeZero.ne q)]

lemma νcj_one (j : ℕ) (t : ℤ) : νcj j t 1 = 1 := by
  rw [νcj_eq]
  unfold cnt
  have hu : (univ : Finset (ZMod 1)ˣ) = {1} := by decide
  rw [hu, sum_singleton, Finset.filter_true_of_mem (fun x _ => Subsingleton.elim _ _), card_univ,
    ZMod.card]
  simp

lemma νcj_mul (j : ℕ) (t : ℤ) {m n : ℕ} (h : m.Coprime n) :
    νcj j t (m * n) = νcj j t m * νcj j t n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.coprime_zero_left] at h; subst h; simp [νcj]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.coprime_zero_right] at h; subst h; simp [νcj]
  haveI : NeZero m := ⟨hm.ne'⟩
  haveI : NeZero n := ⟨hn.ne'⟩
  rw [νcj_eq, νcj_eq, νcj_eq, cntj_mul h, Nat.totient_mul h]
  push_cast
  rw [div_mul_div_comm]

lemma νcj_prime_pow (j : ℕ) (t : ℤ) (p : ℕ) [Fact p.Prime] (e : ℕ) :
    νcj j t (p ^ e) = ν p j e t := by
  rw [νcj_eq]; rfl

lemma norm_νcj_le (j : ℕ) (t : ℤ) (q : ℕ) : ‖νcj j t q‖ ≤ q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [νcj]
  haveI : NeZero q := ⟨hq.ne'⟩
  rw [νcj_eq, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [div_le_iff₀ hφ]
  have : cnt (q := q) j (t : ZMod q) ≤ q.totient * q := by
    unfold cnt
    calc ∑ b : (ZMod q)ˣ, #{α : ZMod q | α * ((t : ZMod q) - α) = (b : ZMod q) ^ j}
        ≤ ∑ _b : (ZMod q)ˣ, q := Finset.sum_le_sum fun b _ => by
          calc _ ≤ #(univ : Finset (ZMod q)) := Finset.card_le_univ _
            _ = q := by rw [card_univ, ZMod.card]
      _ = q.totient * q := by rw [sum_const, card_univ, ZMod.card_units_eq_totient, smul_eq_mul]
  calc (cnt (q := q) j (t : ZMod q) : ℝ) ≤ (q.totient * q : ℕ) := by exact_mod_cast this
    _ = q * q.totient := by push_cast; ring

/-- `ν^{(j)}_t` as an arithmetic function. -/
noncomputable def νAj (j : ℕ) (t : ℤ) : ArithmeticFunction ℂ := ⟨νcj j t, by simp [νcj]⟩

lemma νAj_mult (j : ℕ) (t : ℤ) : (νAj j t).IsMultiplicative :=
  ⟨νcj_one j t, fun h => νcj_mul j t h⟩

/-- `δ^{(j)}_t = λ ∗ ν^{(j)}_t`. -/
noncomputable def δAj (j : ℕ) (t : ℤ) : ArithmeticFunction ℂ := lA * νAj j t

lemma δAj_mult (j : ℕ) (t : ℤ) : (δAj j t).IsMultiplicative := lA_mult.mul (νAj_mult j t)

/-- `δAj` agrees with the `δnj` of `SecondMomentOdd`. -/
lemma δAj_eq_δnj (j : ℕ) (t : ℤ) (n : ℕ) [NeZero n] : δAj j t n = δnj n j t := by
  unfold δAj δnj
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' (f := fun a b => lA a * νAj j t b)]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq0 : q ≠ 0 := (Nat.pos_of_mem_divisors hq).ne'
  have hnq : n / q ≠ 0 := (Nat.div_pos (Nat.divisor_le hq) (Nat.pos_of_ne_zero hq0)).ne'
  rw [dif_neg hq0]
  show (if n / q = 0 then 0 else (liouv (n / q) : ℂ)) * νcj j t q = _
  rw [if_neg hnq, νcj, dif_neg hq0]

/-- At prime powers, `δAj` is the `δ` of Theorem C. -/
lemma δAj_prime_pow (j : ℕ) (t : ℤ) (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    δAj j t (p ^ k) = δ p j k t := by
  unfold δAj δ
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' (f := fun a b => lA a * νAj j t b),
    Nat.divisors_prime_pow hp.out, Finset.sum_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
  simp only [Function.Embedding.coeFn_mk]
  rw [Nat.pow_div hik hp.out.pos]
  show (if p ^ (k - i) = 0 then 0 else (liouv (p ^ (k - i)) : ℂ)) * νcj j t (p ^ i) = _
  rw [if_neg (pow_ne_zero _ hp.out.ne_zero), νcj_prime_pow]
  unfold liouv
  rw [ArithmeticFunction.cardFactors_apply_prime_pow hp.out]
  push_cast; ring

/-! ## `δ^{(j)}_t = h ∗ 𝟙_□` -/

/-- The local factor of `h`: `h(pᵉ) = ν_t(pᵉ) − ν_t(pᵉ⁻¹)`, `h(1) = 1`. -/
noncomputable def hlocj (j : ℕ) (t : ℤ) (p e : ℕ) : ℂ :=
  if e = 0 then 1 else νcj j t (p ^ e) - νcj j t (p ^ (e - 1))

noncomputable def hAj (j : ℕ) (t : ℤ) : ArithmeticFunction ℂ := ofLocal (hlocj j t)

lemma hlocj_zero (j : ℕ) (t : ℤ) (p : ℕ) : hlocj j t p 0 = 1 := by simp [hlocj]

/-- **`δ^{(j)}_t = h ∗ 𝟙_□`**. -/
theorem δAj_eq_conv (j : ℕ) (t : ℤ) : δAj j t = hAj j t * sqA := by
  refine (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ (δAj_mult j t) _
    ((ofLocal_mult _).mul (ofLocal_mult _))).mpr
    (fun p k hp => ?_)
  haveI : Fact p.Prime := ⟨hp⟩
  rw [δAj_prime_pow, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (f := fun a b => ofLocal (hlocj j t) a * ofLocal sqloc b),
    Nat.divisors_prime_pow hp, Finset.sum_map]
  unfold δ
  rw [← conv_local (fun i => ν p j i t) (ν_zero p j t) k]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
  simp only [Function.Embedding.coeFn_mk]
  rw [Nat.pow_div hik hp.pos, ofLocal_prime_pow _ (hlocj_zero j t) hp,
    ofLocal_prime_pow _ sqloc_zero hp, hlocj, sqloc]
  split_ifs <;> simp_all [νcj_prime_pow]

/-! ## Bounds for `h` -/

/-- `h(pᵉ) = 0` beyond the level cutoff of Lemma 3. -/
lemma hlocj_vanish {j : ℕ} (hj : 0 < j) (t : ℤ) (p : ℕ) [Fact p.Prime] (e : ℕ)
    (he : sBound p j + 1 ≤ e) : hlocj j t p e = 0 := by
  have h1 := one_le_sBound p j
  rw [hlocj, if_neg (by omega), νcj_prime_pow, νcj_prime_pow,
    ν_stable_general p j hj t e (by omega), ν_stable_general p j hj t (e - 1) (by omega), sub_self]

lemma norm_hlocj_le (j : ℕ) (t : ℤ) (p e : ℕ) (hp : 1 ≤ p) (he : 1 ≤ e) :
    ‖hlocj j t p e‖ ≤ 2 * (p : ℝ) ^ e := by
  rw [hlocj, if_neg (by omega)]
  calc ‖νcj j t (p ^ e) - νcj j t (p ^ (e - 1))‖ ≤ ‖νcj j t (p ^ e)‖ + ‖νcj j t (p ^ (e - 1))‖ :=
        norm_sub_le _ _
    _ ≤ (p ^ e : ℕ) + (p ^ (e - 1) : ℕ) := add_le_add (norm_νcj_le _ _ _) (norm_νcj_le _ _ _)
    _ ≤ 2 * (p : ℝ) ^ e := by
        push_cast
        have : (p : ℝ) ^ (e - 1) ≤ (p : ℝ) ^ e :=
          pow_le_pow_right₀ (by exact_mod_cast hp) (by omega)
        linarith

/-- `|R_p(t)|/φ(p) ≤ ((p − 1) + (j − 1) p √p)/(p − 1)` for odd `j`, from the Gauss-sum formula. -/
lemma norm_Rn_one_le {j : ℕ} (hj : Odd j) (t : ℤ) (p : ℕ) (hp : p.Prime) [Fact p.Prime] :
    ‖Rn p j 1 t‖ ≤ (((p : ℝ) - 1) + ((j : ℝ) - 1) * p * Real.sqrt p) / ((p : ℝ) - 1) := by
  have : Fact (p ^ 1).Prime := ⟨by rw [pow_one]; exact hp⟩
  set d := Nat.gcd j (p ^ 1 - 1) with hd
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_right j (by have := hp.two_le; rw [pow_one]; omega)
  have hdodd : Odd d := hj.of_dvd_nat (Nat.gcd_dvd_left j _)
  have hdj : d ≤ j := Nat.le_of_dvd hj.pos (Nat.gcd_dvd_left j _)
  obtain ⟨χ, hχ⟩ := exists_chi_order (l := p ^ 1) (Nat.gcd_dvd_right j _) hd0
  have hR := norm_Rsum_prime_general (l := p ^ 1) j d hd hd0 hdodd χ hχ
    (ZMod.stdAddChar (N := p ^ 1)) (ZMod.isPrimitive_stdAddChar _) (norm_std _) (t : ZMod (p ^ 1))
  rw [show ((p ^ 1 : ℕ) : ℝ) = (p : ℝ) by norm_num] at hR
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hφ : (Nat.totient (p ^ 1) : ℝ) = (p : ℝ) - 1 := by
    rw [pow_one, Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le]; simp
  have hDJ : (d : ℝ) ≤ j := by exact_mod_cast hdj
  have hps : 0 ≤ (p : ℝ) * Real.sqrt p := by positivity
  have hm := mul_le_mul_of_nonneg_right (sub_le_sub_right hDJ 1) hps
  unfold Rn
  rw [norm_div, Complex.norm_natCast, hφ]
  refine div_le_div_of_nonneg_right (hR.trans ?_) (by linarith)
  nlinarith

/-- `|h(p)| ≤ 2j p^{−1/2}` for every odd prime `p`. -/
lemma norm_hlocj_one_le {j : ℕ} (hj : Odd j) (t : ℤ) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ‖hlocj j t p 1‖ ≤ 2 * j / Real.sqrt p := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hRn := norm_Rn_one_le hj t p hp
  have hq : (3 : ℝ) ≤ p := by
    have := hp.two_le
    exact_mod_cast (show 3 ≤ p by omega)
  have hν1 : ν p j 1 t = (1 - (p : ℂ)⁻¹) + Rn p j 1 t * (p : ℂ)⁻¹ := by
    have := ν_succ p j 0 t
    rw [if_pos rfl, ν_zero, mul_one, zero_add, pow_one] at this
    exact this
  have hh : hlocj j t p 1 = (Rn p j 1 t - 1) * (p : ℂ)⁻¹ := by
    rw [hlocj, if_neg one_ne_zero, Nat.sub_self, pow_zero, νcj_one, νcj_prime_pow, hν1]
    ring
  rw [hh, norm_mul, norm_inv, Complex.norm_natCast]
  have hJ : (1 : ℝ) ≤ j := by exact_mod_cast hj.pos
  set s := Real.sqrt (p : ℝ)
  set J : ℝ := (j : ℝ)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hss : s ^ 2 = p := Real.sq_sqrt (by linarith)
  have hs1 : 1 ≤ s := by nlinarith
  have hp1 : (0 : ℝ) < p - 1 := by linarith
  have h1 : ‖Rn p j 1 t - 1‖ ≤ 2 + (J - 1) * p * s / ((p : ℝ) - 1) := by
    calc ‖Rn p j 1 t - 1‖ ≤ ‖Rn p j 1 t‖ + 1 := by
          have := norm_sub_le (Rn p j 1 t) 1; simpa using this
      _ ≤ (((p : ℝ) - 1) + (J - 1) * p * s) / ((p : ℝ) - 1) + 1 := by linarith
      _ = 2 + (J - 1) * p * s / ((p : ℝ) - 1) := by rw [add_div, div_self hp1.ne']; ring
  have e : (2 + (J - 1) * p * s / ((p : ℝ) - 1)) * (p : ℝ)⁻¹ =
      2 * (p : ℝ)⁻¹ + (J - 1) * s / ((p : ℝ) - 1) := by
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    field_simp
  have a : 2 * (p : ℝ)⁻¹ ≤ 2 / s := by
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) hs0 (by nlinarith)
  have b : (J - 1) * s / ((p : ℝ) - 1) ≤ 2 * (J - 1) / s := by
    rw [div_le_div_iff₀ hp1 hs0]
    have : (J - 1) * s * s = (J - 1) * p := by rw [← hss]; ring
    rw [this]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ J - 1) (by linarith : (0 : ℝ) ≤ (p : ℝ) - 2)]
  calc ‖Rn p j 1 t - 1‖ * (p : ℝ)⁻¹ ≤ (2 + (J - 1) * p * s / ((p : ℝ) - 1)) * (p : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 2 * (p : ℝ)⁻¹ + (J - 1) * s / ((p : ℝ) - 1) := e
    _ ≤ 2 / s + 2 * (J - 1) / s := add_le_add a b
    _ = 2 * J / s := by ring

/-- `F(b) = |h(b)| b^{−σ}`. -/
noncomputable def hwj (j : ℕ) (t : ℤ) (σ : ℝ) (b : ℕ) : ℝ := ‖hAj j t b‖ * ((b : ℝ) ^ σ)⁻¹

/-- The constant of a prime `p ∣ 2j`: `A_j = (j + 3) · 2 (2j)^{j+2}`. -/
noncomputable def Aj (j : ℕ) : ℝ := ((j : ℝ) + 3) * (2 * (2 * (j : ℝ)) ^ (j + 2))

/-- The comparison constant `B_{j,ε} = A_j^{2j+1} exp(2j Σ n^{−1−ε})`. -/
noncomputable def Bεj (j : ℕ) (ε : ℝ) : ℝ :=
  Aj j ^ (2 * j + 1) * Real.exp (2 * (j : ℝ) * ∑' n : ℕ, ((n : ℝ) ^ (1 + ε))⁻¹)

lemma one_le_Aj {j : ℕ} (hj : 0 < j) : 1 ≤ Aj j := by
  unfold Aj
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h1 : (1 : ℝ) ≤ (2 * (j : ℝ)) ^ (j + 2) := one_le_pow₀ (by linarith)
  nlinarith

section Bounds

variable (ε : ℝ) (hε : 0 < ε)
include hε

lemma hwj_prime_pow (j : ℕ) (t : ℤ) (p : ℕ) (hp : p.Prime) (e : ℕ) :
    hwj j t (1 / 2 + ε) (p ^ e) = ‖hlocj j t p e‖ * (((p : ℝ) ^ (1 / 2 + ε)) ^ e)⁻¹ := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [hwj, hAj, ofLocal_prime_pow _ (hlocj_zero j t) hp]
  push_cast
  rw [pow_rpow_swap hp0.le]

lemma local_hwj_le {j : ℕ} (hj : Odd j) (t : ℤ) (p : ℕ) (hp : p.Prime) :
    ∑ e ∈ range (j + 3), hwj j t (1 / 2 + ε) (p ^ e) ≤
      (if p ∣ 2 * j then Aj j else 1) * (1 + 2 * (j : ℝ) * ((p : ℝ) ^ (1 + ε))⁻¹) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hval := hwj_prime_pow ε hε j t p hp
  have hpow1 : ∀ e, 1 ≤ ((p : ℝ) ^ (1 / 2 + ε)) ^ e := fun e =>
    one_le_pow₀ (Real.one_le_rpow (by linarith) (by linarith))
  have hnn : 0 ≤ ((p : ℝ) ^ (1 + ε))⁻¹ := by positivity
  have hJ0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h0 : hwj j t (1 / 2 + ε) (p ^ 0) = 1 := by rw [hval]; simp [hlocj]
  by_cases h2j : p ∣ 2 * j
  · rw [if_pos h2j]
    have hp2j : (p : ℝ) ≤ 2 * j := by
      exact_mod_cast Nat.le_of_dvd (by have := hj.pos; omega) h2j
    have hbig : (1 : ℝ) ≤ (2 * (j : ℝ)) ^ (j + 2) := one_le_pow₀ (by linarith)
    have hterm : ∀ e ∈ range (j + 3), hwj j t (1 / 2 + ε) (p ^ e) ≤ 2 * (2 * (j : ℝ)) ^ (j + 2) := by
      intro e he
      have he' : e ≤ j + 2 := by simp at he; omega
      rcases Nat.eq_zero_or_pos e with rfl | hepos
      · rw [h0]; linarith
      · rw [hval]
        calc ‖hlocj j t p e‖ * (((p : ℝ) ^ (1 / 2 + ε)) ^ e)⁻¹ ≤ ‖hlocj j t p e‖ * 1 :=
              mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (hpow1 e)) (norm_nonneg _)
          _ ≤ 2 * (p : ℝ) ^ e := by rw [mul_one]; exact norm_hlocj_le j t p e hp.one_lt.le hepos
          _ ≤ 2 * (2 * (j : ℝ)) ^ (j + 2) := by
              have a1 : (p : ℝ) ^ e ≤ (p : ℝ) ^ (j + 2) := pow_le_pow_right₀ (by linarith) he'
              have a2 : (p : ℝ) ^ (j + 2) ≤ (2 * (j : ℝ)) ^ (j + 2) :=
                pow_le_pow_left₀ hp0.le hp2j _
              linarith
    calc ∑ e ∈ range (j + 3), hwj j t (1 / 2 + ε) (p ^ e)
        ≤ ∑ _e ∈ range (j + 3), 2 * (2 * (j : ℝ)) ^ (j + 2) := Finset.sum_le_sum hterm
      _ = Aj j := by rw [sum_const, card_range, nsmul_eq_mul, Aj]; push_cast; ring
      _ ≤ Aj j * (1 + 2 * (j : ℝ) * ((p : ℝ) ^ (1 + ε))⁻¹) := by
          have := one_le_Aj hj.pos
          have hX : 0 ≤ 2 * (j : ℝ) * ((p : ℝ) ^ (1 + ε))⁻¹ := by positivity
          nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Aj j) hX]
  · rw [if_neg h2j, one_mul]
    have hpn2 : p ≠ 2 := by rintro rfl; exact h2j (dvd_mul_right 2 j)
    have hpj : ¬ p ∣ j := fun h => h2j (dvd_mul_of_dvd_right h 2)
    haveI : Fact p.Prime := ⟨hp⟩
    have hs : sBound p j = 1 := by unfold sBound; rw [if_pos hpj]
    have hsub : ∑ e ∈ range (j + 3), hwj j t (1 / 2 + ε) (p ^ e) =
        ∑ e ∈ range 2, hwj j t (1 / 2 + ε) (p ^ e) := by
      symm
      apply Finset.sum_subset
      · intro e he; simp only [mem_range] at he ⊢; omega
      · intro e _ he
        simp only [mem_range, not_lt] at he
        rw [hval, hlocj_vanish hj.pos t p e (by rw [hs]; omega), norm_zero, zero_mul]
    rw [hsub, Finset.sum_range_succ, Finset.sum_range_one, h0, hval, pow_one]
    have hb := norm_hlocj_one_le hj t p hp hpn2
    have hsq : Real.sqrt p = (p : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    have : ‖hlocj j t p 1‖ * ((p : ℝ) ^ (1 / 2 + ε))⁻¹ ≤ 2 * (j : ℝ) * ((p : ℝ) ^ (1 + ε))⁻¹ := by
      calc ‖hlocj j t p 1‖ * ((p : ℝ) ^ (1 / 2 + ε))⁻¹ ≤
            2 * j / Real.sqrt p * ((p : ℝ) ^ (1 / 2 + ε))⁻¹ :=
            mul_le_mul_of_nonneg_right hb (by positivity)
        _ = 2 * (j : ℝ) * ((p : ℝ) ^ (1 + ε))⁻¹ := by
            have key : (p : ℝ) ^ (1 + ε) = Real.sqrt p * (p : ℝ) ^ (1 / 2 + ε) := by
              rw [hsq, ← Real.rpow_add hp0]; ring_nf
            rw [key, mul_inv, div_eq_mul_inv]
            ring
    linarith

/-- **The uniform bound** `Σ_b |h(b)| b^{−1/2−ε} ≤ B_{j,ε}`, for every `t`. -/
theorem sum_hwj_le {j : ℕ} (hj : Odd j) (t : ℤ) (u : Finset ℕ) :
    ∑ b ∈ u, hwj j t (1 / 2 + ε) b ≤ Bεj j ε := by
  have hmulA := ofLocal_mult (hlocj j t)
  refine sum_le_of_multiplicative_N (j + 3) (F := hwj j t (1 / 2 + ε))
    (fun _ => by unfold hwj; positivity) (by simp [hwj]) (by simp [hwj, hAj, hmulA.map_one])
    (fun {m n} h => ?_) (fun {p} hp e he => ?_) (fun S hS => ?_) u
  · unfold hwj
    rw [show hAj j t (m * n) = hAj j t m * hAj j t n from hmulA.map_mul_of_coprime h, norm_mul]
    push_cast
    rw [Real.mul_rpow (by positivity) (by positivity), mul_inv]
    ring
  · haveI : Fact p.Prime := ⟨hp⟩
    have := sBound_le p j hj.pos
    rw [hwj_prime_pow ε hε j t p hp, hlocj_vanish hj.pos t p e (by omega)]
    simp
  · have hh0 : ∀ n : ℕ, 0 ≤ ((n : ℝ) ^ (1 + ε))⁻¹ := fun n => by positivity
    have hJ0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hA1 := one_le_Aj hj.pos
    calc ∏ p ∈ S, ∑ e ∈ range (j + 3), hwj j t (1 / 2 + ε) (p ^ e)
        ≤ ∏ p ∈ S, ((if p ∣ 2 * j then Aj j else 1) *
            (1 + 2 * (j : ℝ) * ((p : ℝ) ^ (1 + ε))⁻¹)) :=
          Finset.prod_le_prod₀ (fun p _ => Finset.sum_nonneg fun _ _ => by unfold hwj; positivity)
            (fun p hp => local_hwj_le ε hε hj t p (hS p hp))
      _ = (∏ p ∈ S, (if p ∣ 2 * j then Aj j else 1)) *
            ∏ p ∈ S, (1 + 2 * (j : ℝ) * ((p : ℝ) ^ (1 + ε))⁻¹) := Finset.prod_mul_distrib
      _ ≤ Aj j ^ (2 * j + 1) * Real.exp (2 * (j : ℝ) * ∑' n : ℕ, ((n : ℝ) ^ (1 + ε))⁻¹) := by
          have h1 : ∏ p ∈ S, (if p ∣ 2 * j then Aj j else 1) ≤ Aj j ^ (2 * j + 1) := by
            rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
            apply pow_le_pow_right₀ hA1
            calc #(S.filter (fun p => p ∣ 2 * j)) ≤ #(range (2 * j + 1)) := by
                  apply Finset.card_le_card
                  intro p hp
                  simp only [mem_filter] at hp
                  simp only [mem_range]
                  have := Nat.le_of_dvd (by have := hj.pos; omega) hp.2
                  omega
              _ = 2 * j + 1 := card_range _
          have h3 : ∏ p ∈ S, (1 + 2 * (j : ℝ) * ((p : ℝ) ^ (1 + ε))⁻¹) ≤
              Real.exp (2 * (j : ℝ) * ∑' n : ℕ, ((n : ℝ) ^ (1 + ε))⁻¹) := by
            calc ∏ p ∈ S, (1 + 2 * (j : ℝ) * ((p : ℝ) ^ (1 + ε))⁻¹)
                ≤ ∏ p ∈ S, Real.exp (2 * (j : ℝ) * ((p : ℝ) ^ (1 + ε))⁻¹) :=
                  Finset.prod_le_prod₀ (fun p _ => by have := hh0 p; positivity)
                    (fun p _ => by
                      linarith [Real.add_one_le_exp (2 * (j : ℝ) * ((p : ℝ) ^ (1 + ε))⁻¹)])
              _ = Real.exp (2 * (j : ℝ) * ∑ p ∈ S, ((p : ℝ) ^ (1 + ε))⁻¹) := by
                  rw [Finset.mul_sum, Real.exp_sum]
              _ ≤ Real.exp (2 * (j : ℝ) * ∑' n : ℕ, ((n : ℝ) ^ (1 + ε))⁻¹) := by
                  apply Real.exp_le_exp.mpr
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  exact (summable_inv_rpow ε hε).sum_le_tsum _ (fun n _ => hh0 n)
          have h30 : 0 ≤ ∏ p ∈ S, (1 + 2 * (j : ℝ) * ((p : ℝ) ^ (1 + ε))⁻¹) :=
            Finset.prod_nonneg (fun p _ => by have := hh0 p; positivity)
          exact mul_le_mul h1 h3 h30 (by positivity)
      _ = Bεj j ε := rfl

lemma summable_hwj {j : ℕ} (hj : Odd j) (t : ℤ) : Summable (hwj j t (1 / 2 + ε)) :=
  summable_of_sum_le (fun _ => by unfold hwj; positivity) (sum_hwj_le ε hε hj t)

lemma tsum_hwj_le {j : ℕ} (hj : Odd j) (t : ℤ) : ∑' b, hwj j t (1 / 2 + ε) b ≤ Bεj j ε :=
  (summable_hwj ε hε hj t).tsum_le_of_sum_le (sum_hwj_le ε hε hj t)

end Bounds

/-! ## Lemma 10 -/

/-- `F^{(j)}_M(t) = Σ_n δ^{(j)}_t(n) n⁻¹ e^{−n/M}`. -/
noncomputable def FMj (j : ℕ) (t : ℤ) (M : ℝ) : ℂ :=
  ∑' n : ℕ, δAj j t n * ((n : ℂ)⁻¹ * (Real.exp (-(n : ℝ) / M) : ℂ))

section Main

variable (ε : ℝ) (hε : 0 < ε) (hε2 : ε < 1 / 2)
include hε hε2

/-- Any weight with `|w(n)| ≤ c n^{−1}` gives a summable convolution family. -/
lemma summable_familyj {j : ℕ} (hj : Odd j) (t : ℤ) (w : ℕ → ℂ) (c : ℝ)
    (hwb : ∀ n, ‖w n‖ ≤ c * ((n : ℝ))⁻¹) :
    Summable (fun x : ℕ × ℕ => hAj j t x.1 * sqA x.2 * w (x.1 * x.2)) := by
  have h1 : Summable (fun b : ℕ => hwj j t (1 / 2 + ε) b) := summable_hwj ε hε hj t
  have h2 := (summable_sq_rpow (1 / 2 + ε) (by linarith)).1
  have hprod := Summable.mul_of_nonneg h1 h2 (fun _ => by unfold hwj; positivity)
    (fun _ => by positivity)
  refine Summable.of_norm_bounded (hprod.mul_left c) (fun x => ?_)
  obtain ⟨b, a⟩ := x
  simp only
  rw [norm_mul, norm_mul]
  have hc : 0 ≤ c := by
    have := hwb 1; simp at this; linarith [norm_nonneg (w 1)]
  have hwn : ∀ b, 0 ≤ hwj j t (1 / 2 + ε) b := fun b => by unfold hwj; positivity
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp only [hAj, ofLocal, ArithmeticFunction.coe_mk, if_true, norm_zero, zero_mul]
    exact mul_nonneg hc (mul_nonneg (hwn 0) (by positivity))
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [sqA, ofLocal, ArithmeticFunction.coe_mk, if_true, norm_zero, mul_zero, zero_mul]
    exact le_rfl
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hwb' := hwb (b * a)
  push_cast at hwb'
  have hbσ : ((b : ℝ))⁻¹ ≤ ((b : ℝ) ^ (1 / 2 + ε))⁻¹ := by
    apply inv_anti₀ (by positivity)
    calc (b : ℝ) ^ (1 / 2 + ε) ≤ (b : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)
      _ = b := Real.rpow_one _
  have haσ : ((a : ℝ))⁻¹ ≤ ((a : ℝ) ^ (1 / 2 + ε))⁻¹ := by
    apply inv_anti₀ (by positivity)
    calc (a : ℝ) ^ (1 / 2 + ε) ≤ (a : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le ha1 (by linarith)
      _ = a := Real.rpow_one _
  unfold hwj
  calc ‖hAj j t b‖ * ‖sqA a‖ * ‖w (b * a)‖ ≤ ‖hAj j t b‖ * ‖sqA a‖ * (c * ((b : ℝ) * a)⁻¹) :=
        mul_le_mul_of_nonneg_left hwb' (by positivity)
    _ = c * ((‖hAj j t b‖ * (b : ℝ)⁻¹) * (‖sqA a‖ * (a : ℝ)⁻¹)) := by rw [mul_inv]; ring
    _ ≤ c * ((‖hAj j t b‖ * ((b : ℝ) ^ (1 / 2 + ε))⁻¹) *
          (‖sqA a‖ * ((a : ℝ) ^ (1 / 2 + ε))⁻¹)) := by
        gcongr
    _ = _ := rfl

lemma hasSum_FMj {j : ℕ} (hj : Odd j) (t : ℤ) (M : ℝ) (hM : 0 < M) :
    HasSum (fun n => δAj j t n * wM M n)
      (∑' x : ℕ × ℕ, hAj j t x.1 * sqA x.2 * wM M (x.1 * x.2)) := by
  rw [δAj_eq_conv]
  exact hasSum_conv _ _ _ (summable_familyj ε hε hε2 hj t _ 1 (norm_wM_le ε hε hε2 M hM))

lemma hasSum_F1j {j : ℕ} (hj : Odd j) (t : ℤ) :
    HasSum (fun n => δAj j t n * w1 n) (∑' x : ℕ × ℕ, hAj j t x.1 * sqA x.2 * w1 (x.1 * x.2)) := by
  rw [δAj_eq_conv]
  exact hasSum_conv _ _ _ (summable_familyj ε hε hε2 hj t _ 1 (norm_w1_le ε hε hε2))

/-- `|δ^{(j)}_t(n)|/n` is summable. -/
lemma summable_norm_δAj {j : ℕ} (hj : Odd j) (t : ℤ) : Summable (fun n => ‖δAj j t n * w1 n‖) := by
  let hR : ArithmeticFunction ℝ := ⟨fun n => ‖hAj j t n‖, by simp⟩
  let sR : ArithmeticFunction ℝ := ⟨fun n => ‖sqA n‖, by simp⟩
  have hfam : Summable (fun x : ℕ × ℕ => hR x.1 * sR x.2 * ((x.1 * x.2 : ℕ) : ℝ)⁻¹) := by
    have h1 := summable_hwj ε hε hj t
    have h2 := (summable_sq_rpow (1 / 2 + ε) (by linarith)).1
    have hprod := Summable.mul_of_nonneg h1 h2 (fun _ => by unfold hwj; positivity)
      (fun _ => by positivity)
    refine Summable.of_nonneg_of_le (fun x => by
      show 0 ≤ ‖hAj j t x.1‖ * ‖sqA x.2‖ * ((x.1 * x.2 : ℕ) : ℝ)⁻¹
      positivity) (fun x => ?_) hprod
    obtain ⟨b, a⟩ := x
    simp only [hR, sR, ArithmeticFunction.coe_mk, hwj]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp [hAj, ofLocal]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [sqA, ofLocal]
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hbσ : ((b : ℝ))⁻¹ ≤ ((b : ℝ) ^ (1 / 2 + ε))⁻¹ := by
      apply inv_anti₀ (by positivity)
      calc (b : ℝ) ^ (1 / 2 + ε) ≤ (b : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)
        _ = b := Real.rpow_one _
    have haσ : ((a : ℝ))⁻¹ ≤ ((a : ℝ) ^ (1 / 2 + ε))⁻¹ := by
      apply inv_anti₀ (by positivity)
      calc (a : ℝ) ^ (1 / 2 + ε) ≤ (a : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le ha1 (by linarith)
        _ = a := Real.rpow_one _
    push_cast
    rw [mul_inv]
    calc ‖hAj j t b‖ * ‖sqA a‖ * ((b : ℝ)⁻¹ * (a : ℝ)⁻¹) =
          (‖hAj j t b‖ * (b : ℝ)⁻¹) * (‖sqA a‖ * (a : ℝ)⁻¹) := by ring
      _ ≤ (‖hAj j t b‖ * ((b : ℝ) ^ (1 / 2 + ε))⁻¹) * (‖sqA a‖ * ((a : ℝ) ^ (1 / 2 + ε))⁻¹) := by
          gcongr
  have hconv := (hasSum_conv hR sR (fun n => ((n : ℕ) : ℝ)⁻¹) hfam).summable
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hconv
  rw [δAj_eq_conv, norm_mul, w1, norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  refine le_trans (norm_sum_le _ _) (le_of_eq ?_)
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [norm_mul]; rfl

/-- **`f_j(t) = Σ_n δ^{(j)}_t(n)/n`**, by comparing Euler products with Theorem D for odd `j`. -/
theorem fj_eq_tsum {j : ℕ} (hj : Odd j) (t : ℤ) : fj j t = ∑' n, δAj j t n * w1 n := by
  have hmul := δAj_mult j t
  have h1 : δAj j t 1 * w1 1 = 1 := by rw [hmul.map_one, w1]; simp
  have hm : ∀ {m n : ℕ}, m.Coprime n → δAj j t (m * n) * w1 (m * n) =
      δAj j t m * w1 m * (δAj j t n * w1 n) := by
    intro m n h
    rw [hmul.map_mul_of_coprime h, w1, w1, w1]
    push_cast
    rw [mul_inv]; ring
  have h0 : δAj j t 0 * w1 0 = 0 := by simp
  have hEP := EulerProduct.eulerProduct_hasProd (f := fun n => δAj j t n * w1 n) h1 hm
    (summable_norm_δAj ε hε hε2 hj t) h0
  have e : (fun p : Nat.Primes => ∑' e, δAj j t ((p : ℕ) ^ e) * w1 ((p : ℕ) ^ e)) = EPj j t := by
    funext p
    haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
    unfold EPj Elocj
    congr 1
    funext e
    rw [δAj_prime_pow, w1]
    push_cast
    rw [inv_pow]
  rw [e] at hEP
  exact (theoremD_odd j hj t).2.2.unique hEP

/-- **Lemma 10 for odd `j`**: for `0 < ε < 1/2` there is `C` with
`|F^{(j)}_M(t) − f_j(t)| ≤ C M^{−1/2+ε}` for every `t ∈ ℤ` and every `M > 0`. -/
theorem lemma10j {j : ℕ} (hj : Odd j) : ∃ C : ℝ, 0 < C ∧ ∀ (t : ℤ) (M : ℝ), 0 < M →
    ‖FMj j t M - fj j t‖ ≤ C * M ^ (-(1 / 2 : ℝ) + ε) := by
  have hZ := summable_sq_rpow (1 / 2 + ε) (by linarith)
  set Z := ∑' a : ℕ, ‖sqA a‖ * ((a : ℝ) ^ (1 / 2 + ε))⁻¹
  have hZ0 : 0 ≤ Z := tsum_nonneg (fun _ => by positivity)
  have hB0 : 0 ≤ Bεj j ε := by
    unfold Bεj; have := one_le_Aj hj.pos; positivity
  refine ⟨Bεj j ε * Z + 1, by positivity, fun t M hM => ?_⟩
  have hF := hasSum_FMj ε hε hε2 hj t M hM
  have h1 := hasSum_F1j ε hε hε2 hj t
  have hFM : FMj j t M = ∑' n, δAj j t n * wM M n := rfl
  rw [hFM, fj_eq_tsum ε hε hε2 hj t, hF.tsum_eq, h1.tsum_eq]
  have hsM := summable_familyj ε hε hε2 hj t _ 1 (norm_wM_le ε hε hε2 M hM)
  have hs1 := summable_familyj ε hε hε2 hj t _ 1 (norm_w1_le ε hε hε2)
  rw [← hsM.tsum_sub hs1]
  set u : ℕ → ℝ := hwj j t (1 / 2 + ε)
  set v : ℕ → ℝ := fun a => ‖sqA a‖ * ((a : ℝ) ^ (1 / 2 + ε))⁻¹
  have hu := summable_hwj ε hε hj t
  have hprod := Summable.mul_of_nonneg hu hZ.1
    (fun b => by show 0 ≤ hwj j t (1 / 2 + ε) b; unfold hwj; positivity)
    (fun _ => by positivity)
  have hbound : ∀ x : ℕ × ℕ, ‖hAj j t x.1 * sqA x.2 * wM M (x.1 * x.2) -
      hAj j t x.1 * sqA x.2 * w1 (x.1 * x.2)‖ ≤ M ^ (-(1 / 2 - ε)) * (u x.1 * v x.2) := by
    rintro ⟨b, a⟩
    simp only
    rw [← mul_sub, norm_mul, norm_mul]
    have hw' := norm_wM_sub_le ε hε hε2 M hM (b * a)
    push_cast at hw'
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp [u, hwj, hAj, ofLocal]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [v, sqA, ofLocal]
    have hb0 : (0 : ℝ) ≤ b := by positivity
    have ha0 : (0 : ℝ) ≤ a := by positivity
    rw [Real.mul_rpow hb0 ha0, mul_inv] at hw'
    calc ‖hAj j t b‖ * ‖sqA a‖ * ‖wM M (b * a) - w1 (b * a)‖
        ≤ ‖hAj j t b‖ * ‖sqA a‖ * (M ^ (-(1 / 2 - ε)) *
            (((b : ℝ) ^ (1 / 2 + ε))⁻¹ * ((a : ℝ) ^ (1 / 2 + ε))⁻¹)) :=
          mul_le_mul_of_nonneg_left hw' (by positivity)
      _ = M ^ (-(1 / 2 - ε)) * (u b * v a) := by simp only [u, v, hwj]; ring
  have hsumd : Summable (fun x : ℕ × ℕ => ‖hAj j t x.1 * sqA x.2 * wM M (x.1 * x.2) -
      hAj j t x.1 * sqA x.2 * w1 (x.1 * x.2)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound (hprod.mul_left _)
  calc ‖∑' x : ℕ × ℕ, (hAj j t x.1 * sqA x.2 * wM M (x.1 * x.2) -
        hAj j t x.1 * sqA x.2 * w1 (x.1 * x.2))‖
      ≤ ∑' x : ℕ × ℕ, ‖hAj j t x.1 * sqA x.2 * wM M (x.1 * x.2) -
          hAj j t x.1 * sqA x.2 * w1 (x.1 * x.2)‖ :=
        norm_tsum_le_tsum_norm hsumd
    _ ≤ ∑' x : ℕ × ℕ, M ^ (-(1 / 2 - ε)) * (u x.1 * v x.2) :=
        hsumd.tsum_le_tsum hbound (hprod.mul_left _)
    _ = M ^ (-(1 / 2 - ε)) * ((∑' b, u b) * (∑' a, v a)) := by
        rw [tsum_mul_left, tsum_mul_tsum_of_summable_norm
          (by simpa only [Real.norm_eq_abs] using hu.abs)
          (by simpa only [Real.norm_eq_abs] using hZ.1.abs)]
    _ ≤ M ^ (-(1 / 2 - ε)) * (Bεj j ε * Z) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right (tsum_hwj_le ε hε hj t) hZ0
    _ ≤ (Bεj j ε * Z + 1) * M ^ (-(1 / 2 : ℝ) + ε) := by
        rw [show -(1 / 2 - ε) = -(1 / 2 : ℝ) + ε by ring]
        have : 0 ≤ M ^ (-(1 / 2 : ℝ) + ε) := by positivity
        nlinarith

end Main

end OddMurmurations
