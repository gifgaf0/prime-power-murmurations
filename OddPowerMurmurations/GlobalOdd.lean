import OddPowerMurmurations.GaussGeneral
import PrimeCubeMurmurations.CurveCount

/-!
# Theorem D for every odd exponent `j`

The global objects of `murmurations_cubes` with `3` replaced by an exponent `j`:
`R^{(j)}_c(t)`, `W^{(j)}(c, t) = G̃(c) R^{(j)}_c(t)`, `E^{(j)}_ℓ(t)`, `f_j(t) = Σ_c W^{(j)}(c, t)`.

* `nu_zero_eq_one`: for odd `j`, `ν^{(j)}_0(ℓⁱ) = 1` for every prime `ℓ` and every `i`
  (`cnt_zero_odd`: for each unit `b`, `α = β b^m`, `j = 2m + 1`, turns `−α² = b^j` into
  `−β² = b`, and `β ↦ −β²` partitions the units).
* `Elocj_zero`, `fj_zero`: `E^{(j)}_ℓ(0) = (1 − ℓ⁻²)⁻¹` and `f_j(0) = ζ(2) = π²/6`.
* `norm_Wj_prime_le`: for `ℓ ∤ 2j`, `|W^{(j)}(ℓ, t)| ≤ j / ((ℓ − 1)√(ℓ − 1))`, from the Gauss-sum
  formula of `GaussGeneral` (no Hasse–Weil bound); `ℓ | t` is included.
* `sum_norm_Wj_le`, `theoremD_odd`: `Σ_c |W^{(j)}(c, t)| ≤ C_j` uniformly in `t`, and
  `f_j(t) = Π_ℓ E^{(j)}_ℓ(t)`. The primes `ℓ | 2j` are bounded through the level cutoff
  `sBound ℓ j` of `LevelsGen` (each term is at most `2`).
* `Eloc_curve_j5`: for `ℓ ∤ 10t`,
  `E^{(5)}_ℓ(t) = 1 − (a_ℓ(t) ℓ + 1)/((ℓ² − 1)(ℓ − 1))` with
  `a_ℓ(t) = ℓ − #{(X, Y) ∈ F_ℓ² : Y² = X⁵ + 256t²}` (`cnt5_add_two`: `X = −4b`, `Y = 16(2α − t)`).
-/

open Finset CubeMurmurations

namespace OddMurmurations

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! ## Character sums at a prime, for every `j` -/

section PrimeBounds

variable {l : ℕ} [hl : Fact l.Prime]

lemma inv_pow_sq_ne_one (χ : MulChar (ZMod l) ℂ) {d : ℕ} (hχ : orderOf χ = d) (hdodd : Odd d)
    (k : ℕ) (hk1 : 1 ≤ k) (hkd : k < d) : ((χ ^ k)⁻¹) ^ 2 ≠ 1 := by
  intro h
  rw [inv_pow, inv_eq_one, ← pow_mul] at h
  have hdv : d ∣ k * 2 := hχ ▸ orderOf_dvd_of_pow_eq_one h
  have hcop : Nat.Coprime d 2 := Nat.coprime_two_right.mpr hdodd
  have := Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_right hdv)
  omega

/-- `R_ℓ(t) = Σ_u ψ(ut) + Σ_{k=1}^{d−1} g(χᵏ)² Σ_u ((χᵏ)⁻¹)²(u) ψ(ut)`. -/
lemma Rsum_gauss_expand (j d : ℕ) (hd : d = Nat.gcd j (l - 1)) (hd0 : 0 < d)
    (χ : MulChar (ZMod l) ℂ) (hχ : orderOf χ = d) (ψ : AddChar (ZMod l) ℂ) (hψ : ψ.IsPrimitive)
    (t : ZMod l) :
    Rsum ψ j t = ∑ u : (ZMod l)ˣ, ψ ((u : ZMod l) * t) + ∑ k ∈ Ico 1 d,
      gaussSum (χ ^ k) ψ ^ 2 * ∑ u : (ZMod l)ˣ, (((χ ^ k)⁻¹) ^ 2) u * ψ ((u : ZMod l) * t) := by
  unfold Rsum
  simp_rw [Bsum_gauss_general j d hd hd0 χ hχ ψ hψ, add_mul, one_mul, Finset.sum_add_distrib,
    Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [MulChar.pow_apply' _ (by norm_num : (2 : ℕ) ≠ 0), map_pow]
  ring

/-- `‖R_ℓ(t)‖ φ(ℓ) ≤ (ℓ − 1) + (d − 1) ℓ √ℓ` for odd `d = gcd(j, ℓ − 1)`. -/
lemma norm_Rsum_prime_general (j d : ℕ) (hd : d = Nat.gcd j (l - 1)) (hd0 : 0 < d)
    (hdodd : Odd d) (χ : MulChar (ZMod l) ℂ) (hχ : orderOf χ = d) (ψ : AddChar (ZMod l) ℂ)
    (hψ : ψ.IsPrimitive) (hψn : ∀ x, ‖ψ x‖ = 1) (t : ZMod l) :
    ‖Rsum ψ j t‖ ≤ ((l : ℝ) - 1) + ((d : ℝ) - 1) * l * Real.sqrt l := by
  rw [Rsum_gauss_expand j d hd hd0 χ hχ ψ hψ t]
  have hcard : ((Fintype.card (ZMod l)ˣ : ℕ) : ℝ) = (l : ℝ) - 1 := by
    rw [ZMod.card_units, Nat.cast_sub hl.out.one_lt.le]; simp
  have h1 : ‖∑ u : (ZMod l)ˣ, ψ ((u : ZMod l) * t)‖ ≤ (l : ℝ) - 1 := by
    refine (norm_sum_le _ _).trans ?_
    simp only [hψn, sum_const, card_univ, nsmul_eq_mul, mul_one]
    rw [hcard]
  have h2 : ∀ k ∈ Ico 1 d, ‖gaussSum (χ ^ k) ψ ^ 2 *
      ∑ u : (ZMod l)ˣ, (((χ ^ k)⁻¹) ^ 2) u * ψ ((u : ZMod l) * t)‖ ≤ l * Real.sqrt l := by
    intro k hk
    have hk1 := (mem_Ico.mp hk).1
    have hkd := (mem_Ico.mp hk).2
    rw [norm_mul, norm_pow,
      norm_gaussSum_sq (χ ^ k) (pow_ne_one_of_lt_orderOf (by omega) (hχ ▸ hkd)) ψ hψ]
    exact mul_le_mul_of_nonneg_left
      (norm_charSum_le _ (inv_pow_sq_ne_one χ hχ hdodd k hk1 hkd) ψ hψ t) (by positivity)
  have h3 : ‖∑ k ∈ Ico 1 d, gaussSum (χ ^ k) ψ ^ 2 *
      ∑ u : (ZMod l)ˣ, (((χ ^ k)⁻¹) ^ 2) u * ψ ((u : ZMod l) * t)‖ ≤
      ((d : ℝ) - 1) * l * Real.sqrt l := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum h2).trans ?_
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ d)]
    apply le_of_eq
    push_cast
    ring
  exact (norm_add_le _ _).trans (add_le_add h1 h3)

end PrimeBounds

/-! ## The global objects for exponent `j` -/

/-- `R^{(j)}_c(t) = Σ_{u unit} B^{(j)}(c; u) e(ut/c)` (and `0` for `c = 0`). -/
noncomputable def Rcj (j : ℕ) (t : ℤ) (c : ℕ) : ℂ :=
  if h : c = 0 then 0 else
    haveI : NeZero c := ⟨h⟩
    Rsum (ZMod.stdAddChar (N := c)) j (t : ZMod c) / (Nat.totient c : ℂ)

lemma Rcj_eq (j : ℕ) (t : ℤ) (c : ℕ) [NeZero c] :
    Rcj j t c = Rsum (ZMod.stdAddChar (N := c)) j (t : ZMod c) / (Nat.totient c : ℂ) := by
  unfold Rcj
  rw [dif_neg (NeZero.ne c)]

lemma Rcj_one (j : ℕ) (t : ℤ) : Rcj j t 1 = 1 := by
  rw [Rcj_eq]
  unfold Rsum Bsum kloost
  have hu : (univ : Finset (ZMod 1)ˣ) = {1} := by decide
  simp only [hu, Finset.sum_singleton, Nat.totient_one, Nat.cast_one, div_one]
  simp only [Subsingleton.elim (_ : ZMod 1) 0, AddChar.map_zero_eq_one, mul_one]

lemma Rcj_mul (j : ℕ) (t : ℤ) {m n : ℕ} (h : m.Coprime n) :
    Rcj j t (m * n) = Rcj j t m * Rcj j t n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.coprime_zero_left] at h; subst h; simp [Rcj]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.coprime_zero_right] at h; subst h; simp [Rcj]
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  rw [Rcj_eq, Rcj_eq, Rcj_eq, Rsum_mul h (ZMod.stdAddChar (N := m * n)) j (t : ZMod (m * n)),
    map_intCast,
    Rsum_indep m (ZMod.isPrimitive_stdAddChar m)
      (ψ₁_isPrimitive h _ (ZMod.isPrimitive_stdAddChar _)),
    Rsum_indep n (ZMod.isPrimitive_stdAddChar n)
      (ψ₂_isPrimitive h _ (ZMod.isPrimitive_stdAddChar _)),
    Nat.totient_mul h]
  have e1 : ((t : ZMod m × ZMod n)).1 = (t : ZMod m) := by simp
  have e2 : ((t : ZMod m × ZMod n)).2 = (t : ZMod n) := by simp
  rw [e1, e2]
  push_cast
  ring

/-- `W^{(j)}(c, t) = G̃(c) R^{(j)}_c(t)`. -/
noncomputable def Wj (j : ℕ) (t : ℤ) (c : ℕ) : ℂ := Gtc c * Rcj j t c

lemma Wj_zero (j : ℕ) (t : ℤ) : Wj j t 0 = 0 := by simp [Wj, Rcj]

lemma Wj_one (j : ℕ) (t : ℤ) : Wj j t 1 = 1 := by simp [Wj, Gtc_one, Rcj_one]

lemma Wj_mul (j : ℕ) (t : ℤ) {m n : ℕ} (h : m.Coprime n) :
    Wj j t (m * n) = Wj j t m * Wj j t n := by
  unfold Wj
  rw [Gtc_mul h, Rcj_mul j t h]
  ring

lemma Wj_prime_pow (j : ℕ) (t : ℤ) (p : ℕ) [hp : Fact p.Prime] (k : ℕ) (hk : 1 ≤ k) :
    Wj j t (p ^ k) = Gt p k * Rn p j k t := by
  unfold Wj
  rw [Gtc_prime_pow hp.out, Gloc, if_neg (by omega), Rcj_eq]
  rfl

lemma Wj_prime_pow_vanish (j : ℕ) (t : ℤ) (p : ℕ) [hp : Fact p.Prime] (hj : 0 < j) (k : ℕ)
    (hk : sBound p j < k) : Wj j t (p ^ k) = 0 := by
  rw [Wj_prime_pow j t p k (by have := one_le_sBound p j; omega),
    Rn_vanish_general p j hj t k hk, mul_zero]

/-- The Euler factor `E^{(j)}_p(t) = Σ_n δ_t(pⁿ) p⁻ⁿ`. -/
noncomputable def Elocj (j p : ℕ) [Fact p.Prime] (t : ℤ) : ℂ :=
  ∑' n, δ p j n t * (p : ℂ)⁻¹ ^ n

lemma tsum_Wj_prime_pow (j : ℕ) (t : ℤ) (p : ℕ) [hp : Fact p.Prime] (hj : 0 < j) :
    ∑' e, Wj j t (p ^ e) = Elocj j p t := by
  have hC := (theoremC_general p j hj t).tsum_eq
  unfold Elocj
  rw [hC, tsum_eq_sum (s := Finset.range (sBound p j + 1))
    (fun e he => Wj_prime_pow_vanish j t p hj e (by simp at he; omega))]
  have hsplit : range (sBound p j + 1) = insert 0 (Icc 1 (sBound p j)) := by
    ext e; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [hsplit, sum_insert (by simp), pow_zero, Wj_one]
  congr 1
  exact Finset.sum_congr rfl fun e he => Wj_prime_pow j t p e (mem_Icc.mp he).1

/-- `E^{(j)}_p(t) = 1 + G̃(p) R_1(t)` when `p ∤ j`. -/
lemma Elocj_eq_of_not_dvd (j p : ℕ) [hp : Fact p.Prime] (t : ℤ) (hpj : ¬ p ∣ j) (hj : 0 < j) :
    Elocj j p t = 1 + Gt p 1 * Rn p j 1 t := by
  have hC := (theoremC_general p j hj t).tsum_eq
  unfold Elocj
  rw [hC]
  have hs : sBound p j = 1 := by unfold sBound; rw [if_pos hpj]
  rw [hs, Finset.Icc_self, Finset.sum_singleton]

/-! ## Bounds -/

lemma norm_Rcj_le (j : ℕ) (t : ℤ) (c : ℕ) : ‖Rcj j t c‖ ≤ (Nat.totient c : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp [Rcj]
  have : NeZero c := ⟨hc.ne'⟩
  have hφ : (0 : ℝ) < Nat.totient c := by exact_mod_cast Nat.totient_pos.mpr hc
  rw [Rcj_eq, norm_div, Complex.norm_natCast, div_le_iff₀ hφ]
  have hcard : (Fintype.card (ZMod c)ˣ : ℝ) = Nat.totient c := by
    rw [ZMod.card_units_eq_totient]
  have hK : ∀ m n : ZMod c, ‖kloost (ZMod.stdAddChar (N := c)) m n‖ ≤ Nat.totient c := by
    intro m n
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_std, sum_const, card_univ, nsmul_eq_mul, mul_one, hcard, le_refl]
  have hB : ∀ u : ZMod c, ‖Bsum (ZMod.stdAddChar (N := c)) j u‖ ≤ (Nat.totient c : ℝ) ^ 2 := by
    intro u
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun b _ => hK _ _).trans ?_
    simp only [sum_const, card_univ, nsmul_eq_mul, hcard]
    ring_nf; exact le_refl _
  unfold Rsum
  calc ‖∑ u : (ZMod c)ˣ, Bsum (ZMod.stdAddChar (N := c)) j (u : ZMod c) *
        ZMod.stdAddChar (N := c) ((u : ZMod c) * (t : ZMod c))‖
      ≤ ∑ u : (ZMod c)ˣ, ‖Bsum (ZMod.stdAddChar (N := c)) j (u : ZMod c) *
        ZMod.stdAddChar (N := c) ((u : ZMod c) * (t : ZMod c))‖ := norm_sum_le _ _
    _ ≤ ∑ u : (ZMod c)ˣ, (Nat.totient c : ℝ) ^ 2 :=
        Finset.sum_le_sum fun u _ => by rw [norm_mul, norm_std, mul_one]; exact hB _
    _ = (Nat.totient c : ℝ) ^ 2 * Nat.totient c := by
        rw [sum_const, card_univ, nsmul_eq_mul, hcard]; ring

/-- `|G̃(pᵏ)| (pᵏ)² = (1 − p⁻²)⁻¹ ≤ 2`. -/
lemma norm_Gt_mul_le (p : ℕ) (hp : p.Prime) (k : ℕ) : ‖Gt p k‖ * ((p : ℝ) ^ k) ^ 2 ≤ 2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hx0 : 0 < (p : ℝ)⁻¹ := by positivity
  have hxp : (p : ℝ)⁻¹ * p = 1 := inv_mul_cancel₀ (by positivity)
  have hx2 : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hden : 1 / 2 ≤ 1 - ((p : ℝ)⁻¹) ^ 2 := by nlinarith
  rw [Gt_real, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (by positivity) (by linarith))]
  have e : ((p : ℝ)⁻¹) ^ (2 * k) * ((p : ℝ) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm k 2, ← mul_pow, hxp, one_pow]
  rw [div_mul_eq_mul_div, e, div_le_iff₀ (by linarith)]
  linarith

lemma norm_Wj_prime_pow_le_two (j : ℕ) (t : ℤ) (p : ℕ) (hp : p.Prime) (e : ℕ) :
    ‖Wj j t (p ^ e)‖ ≤ 2 := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · rw [pow_zero, Wj_one, norm_one]; norm_num
  · unfold Wj
    rw [Gtc_prime_pow hp, Gloc, if_neg (by omega), norm_mul]
    have h1 := norm_Rcj_le j t (p ^ e)
    have hφ : (Nat.totient (p ^ e) : ℝ) ≤ (p : ℝ) ^ e := by
      exact_mod_cast Nat.totient_le (p ^ e)
    have h2 : (Nat.totient (p ^ e) : ℝ) ^ 2 ≤ ((p : ℝ) ^ e) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hφ 2
    calc ‖Gt p e‖ * ‖Rcj j t (p ^ e)‖ ≤ ‖Gt p e‖ * ((p : ℝ) ^ e) ^ 2 :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (norm_nonneg _)
      _ ≤ 2 := norm_Gt_mul_le p hp e

/-- **The prime bound for odd `j`**: `|W^{(j)}(ℓ, t)| ≤ j / ((ℓ − 1)√(ℓ − 1))` for `ℓ ∤ 2j`. -/
lemma norm_Wj_prime_le (j : ℕ) (hj : Odd j) (t : ℤ) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ‖Wj j t p‖ ≤ (j : ℝ) / (((p : ℝ) - 1) * Real.sqrt ((p : ℝ) - 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (p ^ 1).Prime := ⟨by rw [pow_one]; exact hp⟩
  have hW := Wj_prime_pow j t p 1 le_rfl
  rw [pow_one] at hW
  rw [hW, norm_mul]
  have hG := norm_Gt_le p hp 1 le_rfl
  set d := Nat.gcd j (p ^ 1 - 1) with hd
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_right j (by have := hp.two_le; rw [pow_one]; omega)
  have hdodd : Odd d := hj.of_dvd_nat (Nat.gcd_dvd_left j _)
  have hdj : d ≤ j := Nat.le_of_dvd hj.pos (Nat.gcd_dvd_left j _)
  obtain ⟨χ, hχ⟩ := exists_chi_order (l := p ^ 1) (Nat.gcd_dvd_right j _) hd0
  have hR := norm_Rsum_prime_general (l := p ^ 1) j d hd hd0 hdodd χ hχ
    (ZMod.stdAddChar (N := p ^ 1)) (ZMod.isPrimitive_stdAddChar _) (norm_std _) (t : ZMod (p ^ 1))
  rw [show ((p ^ 1 : ℕ) : ℝ) = (p : ℝ) by norm_num] at hR
  have hq3 : (3 : ℝ) ≤ p := by
    have := hp.two_le
    exact_mod_cast (show 3 ≤ p by omega)
  have hφ : (Nat.totient (p ^ 1) : ℝ) = (p : ℝ) - 1 := by
    rw [pow_one, Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le]; simp
  have hRn : ‖Rn p j 1 t‖ ≤ (((p : ℝ) - 1) + ((d : ℝ) - 1) * p * Real.sqrt p) / ((p : ℝ) - 1) := by
    unfold Rn
    rw [norm_div, Complex.norm_natCast, hφ]
    exact div_le_div_of_nonneg_right hR (by linarith)
  set q : ℝ := (p : ℝ) with hqdef
  set r := Real.sqrt (q - 1) with hrdef
  set s := Real.sqrt q with hsdef
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hss : s ^ 2 = q := Real.sq_sqrt (by linarith)
  have hrr : r ^ 2 = q - 1 := Real.sq_sqrt (by linarith)
  have hq1 : 0 < q - 1 := by linarith
  have hq2 : 0 < q ^ 2 - 1 := by nlinarith
  have hD1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  have hDJ : (d : ℝ) ≤ j := by exact_mod_cast hdj
  have hr_le : r ≤ q + 1 := by
    rw [hrdef, show q + 1 = Real.sqrt ((q + 1) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hA : (q - 1) * r ≤ q ^ 2 - 1 := by
    calc (q - 1) * r ≤ (q - 1) * (q + 1) := mul_le_mul_of_nonneg_left hr_le hq1.le
      _ = q ^ 2 - 1 := by ring
  have hB : q * s * r ≤ q ^ 2 - 1 := by
    have hX2 : (q * s * r) ^ 2 ≤ (q ^ 2 - 1) ^ 2 := by
      have e : (q * s * r) ^ 2 = q ^ 2 * s ^ 2 * r ^ 2 := by ring
      rw [e, hss, hrr]
      nlinarith [mul_nonneg (sq_nonneg q) (show (0 : ℝ) ≤ q - 2 by linarith)]
    have hX0 : 0 ≤ q * s * r := by positivity
    nlinarith
  have key : ((q - 1) + ((d : ℝ) - 1) * q * s) * r ≤ (j : ℝ) * (q ^ 2 - 1) := by
    have e : ((q - 1) + ((d : ℝ) - 1) * q * s) * r = (q - 1) * r + ((d : ℝ) - 1) * (q * s * r) := by
      ring
    have h1 : ((d : ℝ) - 1) * (q * s * r) ≤ ((d : ℝ) - 1) * (q ^ 2 - 1) :=
      mul_le_mul_of_nonneg_left hB (by linarith)
    have h2 : (d : ℝ) * (q ^ 2 - 1) ≤ (j : ℝ) * (q ^ 2 - 1) :=
      mul_le_mul_of_nonneg_right hDJ hq2.le
    rw [e]
    nlinarith
  calc ‖Gt p 1‖ * ‖Rn p j 1 t‖
      ≤ 1 / (q ^ 2 - 1) * (((q - 1) + ((d : ℝ) - 1) * q * s) / (q - 1)) :=
        mul_le_mul hG hRn (norm_nonneg _) (div_nonneg zero_le_one hq2.le)
    _ ≤ (j : ℝ) / ((q - 1) * r) := by
        rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (mul_pos hq2 hq1) (mul_pos hq1 hr0)]
        have e1 : ((q - 1) + ((d : ℝ) - 1) * q * s) * ((q - 1) * r) =
            (q - 1) * (((q - 1) + ((d : ℝ) - 1) * q * s) * r) := by ring
        have e2 : (j : ℝ) * ((q ^ 2 - 1) * (q - 1)) = (q - 1) * ((j : ℝ) * (q ^ 2 - 1)) := by
          ring
        rw [e1, e2]
        exact mul_le_mul_of_nonneg_left key hq1.le

lemma lt_pow_self' (p v : ℕ) (hp : 2 ≤ p) : v < p ^ v := by
  induction v with
  | zero => simp
  | succ n ih => rw [pow_succ]; nlinarith

lemma sBound_le (p : ℕ) [hp : Fact p.Prime] (j : ℕ) (hj : 0 < j) : sBound p j ≤ j + 2 := by
  have hv : padicValNat p j ≤ j :=
    le_of_lt (lt_of_lt_of_le (lt_pow_self' p _ hp.out.two_le)
      (Nat.le_of_dvd hj pow_padicValNat_dvd))
  unfold sBound
  split_ifs <;> omega

/-- The local sum over the levels `pᵉ`, `e < j + 3`. -/
lemma local_sum_le_j (j : ℕ) (hj : Odd j) (t : ℤ) (p : ℕ) (hp : p.Prime) :
    ∑ e ∈ Finset.range (j + 3), ‖Wj j t (p ^ e)‖ ≤
      (if p ∣ 2 * j then 2 * ((j : ℝ) + 3) else 1) * (1 + j * hser (p - 2)) := by
  have hh0 : 0 ≤ hser (p - 2) := by unfold hser; positivity
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  by_cases h2j : p ∣ 2 * j
  · rw [if_pos h2j]
    calc ∑ e ∈ Finset.range (j + 3), ‖Wj j t (p ^ e)‖ ≤ ∑ e ∈ Finset.range (j + 3), (2 : ℝ) :=
          Finset.sum_le_sum fun e _ => norm_Wj_prime_pow_le_two j t p hp e
      _ = 2 * ((j : ℝ) + 3) := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 * ((j : ℝ) + 3) * (1 + j * hser (p - 2)) := by
          nlinarith [mul_nonneg (mul_nonneg hj0 hh0) (by positivity : (0 : ℝ) ≤ (j : ℝ) + 3)]
  · rw [if_neg h2j, one_mul]
    have hp2 : p ≠ 2 := by rintro rfl; exact h2j (dvd_mul_right 2 j)
    have hpj : ¬ p ∣ j := fun h => h2j (dvd_mul_of_dvd_right h 2)
    have : Fact p.Prime := ⟨hp⟩
    have hs : sBound p j = 1 := by unfold sBound; rw [if_pos hpj]
    have hsub : ∑ e ∈ Finset.range (j + 3), ‖Wj j t (p ^ e)‖ =
        ∑ e ∈ Finset.range 2, ‖Wj j t (p ^ e)‖ := by
      symm
      apply Finset.sum_subset
      · intro e he; simp only [mem_range] at he ⊢; omega
      · intro e _ he
        simp only [mem_range, not_lt] at he
        rw [Wj_prime_pow_vanish j t p hj.pos e (by rw [hs]; omega), norm_zero]
    rw [hsub, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, Wj_one, norm_one, pow_one]
    have hb := norm_Wj_prime_le j hj t p hp hp2
    have hcast : hser (p - 2) = 1 / (((p : ℝ) - 1) * Real.sqrt ((p : ℝ) - 1)) := by
      unfold hser
      rw [Nat.cast_sub (by have := hp.two_le; omega)]
      push_cast
      ring_nf
    rw [hcast]
    have : (j : ℝ) / (((p : ℝ) - 1) * Real.sqrt ((p : ℝ) - 1)) =
        j * (1 / (((p : ℝ) - 1) * Real.sqrt ((p : ℝ) - 1))) := by ring
    linarith

lemma sum_le_of_multiplicative_N {F : ℕ → ℝ} (N : ℕ) (hF0 : ∀ n, 0 ≤ F n) (hFz : F 0 = 0)
    (hF1 : F 1 = 1) (hFmul : ∀ {m n : ℕ}, m.Coprime n → F (m * n) = F m * F n)
    (hfin : ∀ {p : ℕ}, p.Prime → ∀ e, N ≤ e → F (p ^ e) = 0) {B : ℝ}
    (hB : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∏ p ∈ S, ∑ e ∈ Finset.range N, F (p ^ e) ≤ B)
    (u : Finset ℕ) : ∑ c ∈ u, F c ≤ B := by
  have hFp : ∀ {p : ℕ}, p.Prime → Summable (fun e : ℕ => ‖F (p ^ e)‖) := fun hp =>
    summable_of_ne_finset_zero (s := Finset.range N) (fun e he => by
      rw [hfin hp e (by simp at he; omega), norm_zero])
  set M := u.sup id + 1
  obtain ⟨-, hsum⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    hF1 hFmul hFp M
  have hmem : ∀ c ∈ u, F c ≠ 0 → c ∈ M.smoothNumbers := fun c hc hFc => by
    have hc0 : c ≠ 0 := by rintro rfl; exact hFc hFz
    refine Nat.mem_smoothNumbers.mpr ⟨hc0, fun p hp => ?_⟩
    have h1 := Nat.le_of_mem_primeFactorsList hp
    have h2 : c ≤ u.sup id := Finset.le_sup (f := id) hc
    omega
  have hfac : ∀ p ∈ M.primesBelow, ∑' e, F (p ^ e) = ∑ e ∈ Finset.range N, F (p ^ e) :=
    fun p hp => tsum_eq_sum (fun e he =>
      hfin (Nat.prime_of_mem_primesBelow hp) e (by simp at he; omega))
  calc ∑ c ∈ u, F c = ∑ c ∈ u with c ∈ M.smoothNumbers, F c :=
        (Finset.sum_filter_of_ne hmem).symm
    _ = ∑ c ∈ u.subtype (· ∈ M.smoothNumbers), F c := (Finset.sum_subtype_eq_sum_filter _).symm
    _ ≤ ∏ p ∈ M.primesBelow, ∑' e, F (p ^ e) := sum_le_hasSum _ (fun _ _ => hF0 _) hsum
    _ = ∏ p ∈ M.primesBelow, ∑ e ∈ Finset.range N, F (p ^ e) := Finset.prod_congr rfl hfac
    _ ≤ B := hB _ (fun p hp => Nat.prime_of_mem_primesBelow hp)

/-- The constant `C_j = (2(j + 3))^{2j+1} exp(j Σ_n 1/((n+1)√(n+1)))`. -/
noncomputable def Cj (j : ℕ) : ℝ :=
  (2 * ((j : ℝ) + 3)) ^ (2 * j + 1) * Real.exp ((j : ℝ) * ∑' n, hser n)

/-- **The uniform bound for odd `j`**: `Σ_{c ∈ u} |W^{(j)}(c, t)| ≤ C_j` for every finite `u`
and every `t`. -/
theorem sum_norm_Wj_le (j : ℕ) (hj : Odd j) (t : ℤ) (u : Finset ℕ) :
    ∑ c ∈ u, ‖Wj j t c‖ ≤ Cj j := by
  refine sum_le_of_multiplicative_N (j + 3) (F := fun c => ‖Wj j t c‖) (fun _ => norm_nonneg _)
    (by simp [Wj_zero]) (by simp [Wj_one]) (fun h => by simp only [Wj_mul j t h, norm_mul])
    (fun {p} hp e he => by
      have : Fact p.Prime := ⟨hp⟩
      show ‖Wj j t (p ^ e)‖ = 0
      rw [Wj_prime_pow_vanish j t p hj.pos e (by have := sBound_le p j hj.pos; omega),
        norm_zero]) (fun S hS => ?_) u
  have hh0 : ∀ n, 0 ≤ hser n := fun n => by unfold hser; positivity
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  calc ∏ p ∈ S, ∑ e ∈ Finset.range (j + 3), ‖Wj j t (p ^ e)‖
      ≤ ∏ p ∈ S, ((if p ∣ 2 * j then 2 * ((j : ℝ) + 3) else 1) * (1 + j * hser (p - 2))) :=
        Finset.prod_le_prod₀ (fun p _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (fun p hp => local_sum_le_j j hj t p (hS p hp))
    _ = (∏ p ∈ S, (if p ∣ 2 * j then 2 * ((j : ℝ) + 3) else 1)) *
          ∏ p ∈ S, (1 + j * hser (p - 2)) := Finset.prod_mul_distrib
    _ ≤ (2 * ((j : ℝ) + 3)) ^ (2 * j + 1) * Real.exp ((j : ℝ) * ∑' n, hser n) := by
        have h1 : ∏ p ∈ S, (if p ∣ 2 * j then 2 * ((j : ℝ) + 3) else 1) ≤
            (2 * ((j : ℝ) + 3)) ^ (2 * j + 1) := by
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
          apply pow_le_pow_right₀ (by linarith)
          calc #(S.filter (fun p => p ∣ 2 * j)) ≤ #(range (2 * j + 1)) := by
                apply Finset.card_le_card
                intro p hp
                simp only [mem_filter] at hp
                simp only [mem_range]
                have := Nat.le_of_dvd (by have := hj.pos; omega) hp.2
                omega
            _ = 2 * j + 1 := card_range _
        have h3 : ∏ p ∈ S, (1 + j * hser (p - 2)) ≤ Real.exp ((j : ℝ) * ∑' n, hser n) := by
          calc ∏ p ∈ S, (1 + j * hser (p - 2)) ≤ ∏ p ∈ S, Real.exp (j * hser (p - 2)) :=
                Finset.prod_le_prod₀ (fun p _ => by have := hh0 (p - 2); positivity)
                  (fun p _ => by linarith [Real.add_one_le_exp ((j : ℝ) * hser (p - 2))])
            _ = Real.exp (j * ∑ p ∈ S, hser (p - 2)) := by
                rw [Finset.mul_sum, Real.exp_sum]
            _ ≤ Real.exp ((j : ℝ) * ∑' n, hser n) := by
                apply Real.exp_le_exp.mpr
                apply mul_le_mul_of_nonneg_left _ hj0
                rw [← Finset.sum_image (g := fun p => p - 2) (f := hser) (fun x hx y hy hxy => by
                  have := (hS x hx).two_le
                  have := (hS y hy).two_le
                  simp only at hxy
                  omega)]
                exact summable_hser.sum_le_tsum _ (fun n _ => hh0 n)
        have h30 : 0 ≤ ∏ p ∈ S, (1 + j * hser (p - 2)) :=
          Finset.prod_nonneg (fun p _ => by have := hh0 (p - 2); positivity)
        exact mul_le_mul h1 h3 h30 (by positivity)
    _ = Cj j := rfl

/-! ## Theorem D -/

/-- `f_j(t) = Σ_c W^{(j)}(c, t)`. -/
noncomputable def fj (j : ℕ) (t : ℤ) : ℂ := ∑' c, Wj j t c

/-- The Euler factor at a prime, as a function on `Nat.Primes`. -/
noncomputable def EPj (j : ℕ) (t : ℤ) (p : Nat.Primes) : ℂ := @Elocj j p ⟨p.2⟩ t

/-- **Theorem D for odd `j`**: `Σ_c W^{(j)}(c, t)` converges absolutely, with
`Σ_c |W^{(j)}(c, t)| ≤ C_j` independently of `t`, and `f_j(t) = Π_ℓ E^{(j)}_ℓ(t)`. -/
theorem theoremD_odd (j : ℕ) (hj : Odd j) (t : ℤ) :
    Summable (fun c => ‖Wj j t c‖) ∧ ∑' c, ‖Wj j t c‖ ≤ Cj j ∧ HasProd (EPj j t) (fj j t) := by
  have hs : Summable (fun c => ‖Wj j t c‖) :=
    summable_of_sum_le (fun _ => norm_nonneg _) (sum_norm_Wj_le j hj t)
  refine ⟨hs, hs.tsum_le_of_sum_le (sum_norm_Wj_le j hj t), ?_⟩
  have h := EulerProduct.eulerProduct_hasProd (f := Wj j t) (Wj_one j t) (fun h => Wj_mul j t h) hs
    (Wj_zero j t)
  have e : (fun p : Nat.Primes => ∑' e, Wj j t ((p : ℕ) ^ e)) = EPj j t := by
    funext p
    exact @tsum_Wj_prime_pow j t p ⟨p.2⟩ hj.pos
  rw [e] at h
  exact h

/-! ## `t = 0`: `ν = 1` and `f_j(0) = ζ(2)` -/

/-- For odd `j`, `#{(α, b) : −α² = b^j} = φ(q)`: the local count at `t = 0` is `φ(q)`. -/
lemma cnt_zero_odd {q : ℕ} [NeZero q] {j : ℕ} (hj : Odd j) :
    cnt (q := q) j (0 : ZMod q) = Nat.totient q := by
  obtain ⟨m, rfl⟩ := hj
  unfold cnt
  have step1 : ∀ b : (ZMod q)ˣ, #{α : ZMod q | α * (0 - α) = (b : ZMod q) ^ (2 * m + 1)} =
      #{β : ZMod q | β * (0 - β) = (b : ZMod q)} := by
    intro b
    have hBm := Units.mul_inv (b ^ m)
    have hj' : (b : ZMod q) ^ (2 * m + 1) = (b : ZMod q) * ((b ^ m : (ZMod q)ˣ) : ZMod q) ^ 2 := by
      rw [Units.val_pow_eq_pow_val]; ring
    refine Finset.card_nbij' (fun α => α * (((b ^ m)⁻¹ : (ZMod q)ˣ) : ZMod q))
      (fun β => β * ((b ^ m : (ZMod q)ˣ) : ZMod q)) ?_ ?_ ?_ ?_
    · intro α hα
      simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hα ⊢
      linear_combination (((b ^ m)⁻¹ : (ZMod q)ˣ) : ZMod q) ^ 2 * hα +
        (((b ^ m)⁻¹ : (ZMod q)ˣ) : ZMod q) ^ 2 * hj' +
        (b : ZMod q) * ((((b ^ m)⁻¹ : (ZMod q)ˣ) : ZMod q) * ((b ^ m : (ZMod q)ˣ) : ZMod q) + 1) *
          hBm
    · intro β hβ
      simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hβ ⊢
      linear_combination ((b ^ m : (ZMod q)ˣ) : ZMod q) ^ 2 * hβ - hj'
    · intro α _
      dsimp only
      linear_combination α * Units.inv_mul (b ^ m)
    · intro β _
      dsimp only
      linear_combination β * hBm
  have step2 : ∀ b : (ZMod q)ˣ, #{β : ZMod q | β * (0 - β) = (b : ZMod q)} =
      #{w : (ZMod q)ˣ | -(w ^ 2) = b} := by
    intro b
    refine Finset.card_nbij' (fun β => if h : IsUnit β then h.unit else 1)
      (fun w => (w : ZMod q)) ?_ ?_ ?_ ?_
    · intro β hβ
      simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hβ ⊢
      have hu : IsUnit β := isUnit_of_mul_isUnit_left (hβ ▸ b.isUnit)
      rw [dif_pos hu]
      ext
      push_cast
      rw [IsUnit.unit_spec]
      linear_combination hβ
    · intro w hw
      simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hw ⊢
      have := congrArg Units.val hw
      push_cast at this
      linear_combination this
    · intro β hβ
      simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hβ
      have hu : IsUnit β := isUnit_of_mul_isUnit_left (hβ ▸ b.isUnit)
      simp only [dif_pos hu, IsUnit.unit_spec]
    · intro w _
      simp only [dif_pos w.isUnit]
      ext
      simp
  rw [Finset.sum_congr rfl (fun b _ => (step1 b).trans (step2 b)), ← ZMod.card_units_eq_totient,
    ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := fun w : (ZMod q)ˣ => -(w ^ 2))
      (fun _ _ => mem_univ _)]

/-- **`nu_zero_eq_one`**: for odd `j`, every prime `p` and every `i`, `ν^{(j)}_0(pⁱ) = 1`. -/
theorem nu_zero_eq_one (p : ℕ) [hp : Fact p.Prime] (j : ℕ) (hj : Odd j) (i : ℕ) :
    ν p j i 0 = 1 := by
  rcases Nat.eq_zero_or_pos i with rfl | _
  · exact ν_zero p j 0
  · unfold ν
    rw [Int.cast_zero, cnt_zero_odd hj]
    have : (Nat.totient (p ^ i) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (pow_pos hp.out.pos i)).ne'
    exact div_self this

lemma delta_zero (p : ℕ) [hp : Fact p.Prime] (j : ℕ) (hj : Odd j) (n : ℕ) :
    δ p j n 0 = (1 + (-1 : ℂ) ^ n) / 2 := by
  unfold δ
  simp_rw [nu_zero_eq_one p j hj, mul_one]
  induction n with
  | zero => norm_num [Finset.sum_range_one]
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero]
    have h : ∑ i ∈ range (n + 1), (-1 : ℂ) ^ (n + 1 - i) =
        -∑ i ∈ range (n + 1), (-1 : ℂ) ^ (n - i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [show n + 1 - i = (n - i) + 1 by have := mem_range.mp hi; omega, pow_succ]
      ring
    rw [h, ih, pow_succ]
    ring

/-- `E^{(j)}_p(0) = (1 − p⁻²)⁻¹` for odd `j`, at every prime. -/
theorem Elocj_zero (j : ℕ) (hj : Odd j) (p : ℕ) [hp : Fact p.Prime] :
    Elocj j p 0 = (1 - ((p : ℂ)⁻¹) ^ 2)⁻¹ := by
  unfold Elocj
  simp_rw [delta_zero p j hj]
  set x : ℂ := (p : ℂ)⁻¹ with hx
  have hxn : ‖x‖ < 1 := by
    rw [hx, norm_inv, Complex.norm_natCast]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have hnx : ‖-x‖ < 1 := by rwa [norm_neg]
  have h3 := ((hasSum_geometric_of_norm_lt_one hxn).add
    (hasSum_geometric_of_norm_lt_one hnx)).div_const 2
  have e : (fun n : ℕ => (1 + (-1 : ℂ) ^ n) / 2 * x ^ n) = fun n => (x ^ n + (-x) ^ n) / 2 := by
    funext n; rw [neg_pow]; ring
  rw [e, h3.tsum_eq]
  have h1x : (1 : ℂ) - x ≠ 0 := by
    intro h
    have : x = 1 := by linear_combination -h
    rw [this] at hxn; simp at hxn
  have h1x' : (1 : ℂ) - -x ≠ 0 := by
    intro h
    have : x = -1 := by linear_combination h
    rw [this] at hxn; simp at hxn
  have h1x'' : (1 : ℂ) + x ≠ 0 := by
    intro h
    have : x = -1 := by linear_combination h
    rw [this] at hxn; simp at hxn
  have h1x2 : (1 : ℂ) - x ^ 2 ≠ 0 := by
    have : (1 : ℂ) - x ^ 2 = (1 - x) * (1 - -x) := by ring
    rw [this]; exact mul_ne_zero h1x h1x'
  field_simp
  ring

/-- **`fj_zero`**: `f_j(0) = ζ(2) = π²/6` for every odd `j`. -/
theorem fj_zero (j : ℕ) (hj : Odd j) : fj j 0 = (Real.pi : ℂ) ^ 2 / 6 := by
  have hD := (theoremD_odd j hj 0).2.2
  have hz := riemannZeta_eulerProduct_hasProd (s := 2) (by norm_num)
  have e : (fun p : Nat.Primes => (1 - (p : ℂ) ^ (-(2 : ℂ)))⁻¹) = EPj j 0 := by
    funext p
    unfold EPj
    rw [@Elocj_zero j hj p ⟨p.2⟩]
    congr 2
    rw [Complex.cpow_neg, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast, inv_pow]
  rw [e] at hz
  rw [hD.unique hz, riemannZeta_two]

/-! ## `j = 5`: the genus-2 curve `Y² = X⁵ + 256t²` -/

section CurveFive

variable (p : ℕ) [hp : Fact p.Prime]

/-- The number of affine points of `C_t : Y² = X⁵ + 256t²` over `F_ℓ`. -/
noncomputable def curvePoints5 (t : ℤ) : ℕ :=
  #{q : ZMod (p ^ 1) × ZMod (p ^ 1) | q.2 ^ 2 = q.1 ^ 5 + 256 * (t : ZMod (p ^ 1)) ^ 2}

/-- `a_ℓ(t) = ℓ − #C_t(F_ℓ)_aff`. -/
noncomputable def aCurve5 (t : ℤ) : ℤ := (p : ℤ) - curvePoints5 p t

lemma two_ne_zero_of_ne_two (hp2 : p ≠ 2) : (2 : ZMod (p ^ 1)) ≠ 0 := by
  rw [Ne, show (2 : ZMod (p ^ 1)) = ((2 : ℕ) : ZMod (p ^ 1)) by norm_cast,
    ZMod.natCast_eq_zero_iff, pow_one]
  intro h
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h)

/-- `(ℓ − 1) ν_t(ℓ) + 2` is the number of affine points of `C_t` over `F_ℓ`, for `ℓ ∤ 2t`. -/
theorem cnt5_add_two (hp2 : p ≠ 2) (t : ℤ) (ht : ¬ (p : ℤ) ∣ t) :
    cnt (q := p ^ 1) 5 (t : ZMod (p ^ 1)) + 2 = curvePoints5 p t := by
  have : Fact (p ^ 1).Prime := ⟨by rw [pow_one]; exact hp.out⟩
  set T : ZMod (p ^ 1) := (t : ZMod (p ^ 1)) with hTdef
  have hT : T ≠ 0 := by
    intro h
    apply ht
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd t (p ^ 1)).mp h
    push_cast at this; rwa [pow_one] at this
  have h2 := two_ne_zero_of_ne_two p hp2
  have h4 : (4 : ZMod (p ^ 1)) ≠ 0 := by
    rw [show (4 : ZMod (p ^ 1)) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have h16 : (16 : ZMod (p ^ 1)) ≠ 0 := by
    rw [show (16 : ZMod (p ^ 1)) = 4 * 4 by norm_num]; exact mul_ne_zero h4 h4
  have h32 : (32 : ZMod (p ^ 1)) ≠ 0 := by
    rw [show (32 : ZMod (p ^ 1)) = 2 * 16 by norm_num]; exact mul_ne_zero h2 h16
  have h1024 : (-1024 : ZMod (p ^ 1)) ≠ 0 := by
    rw [neg_ne_zero, show (1024 : ZMod (p ^ 1)) = 2 ^ 10 by norm_num]; exact pow_ne_zero _ h2
  have iden : ∀ a c : ZMod (p ^ 1),
      (16 * (2 * a - T)) ^ 2 - ((-4 * c) ^ 5 + 256 * T ^ 2) = -1024 * (a * (T - a) - c ^ 5) :=
    fun a c => by ring
  have hcnt : cnt (q := p ^ 1) 5 T =
      #{q : ZMod (p ^ 1) × (ZMod (p ^ 1))ˣ | q.1 * (T - q.1) = (q.2 : ZMod (p ^ 1)) ^ 5} := by
    unfold cnt
    symm
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  unfold curvePoints5
  rw [← hTdef, ← Finset.card_filter_add_card_filter_not
    (s := univ.filter (fun q : ZMod (p ^ 1) × ZMod (p ^ 1) => q.2 ^ 2 = q.1 ^ 5 + 256 * T ^ 2))
    (fun q => q.1 ≠ 0), Finset.filter_filter, Finset.filter_filter]
  congr 1
  · rw [hcnt]
    refine Finset.card_nbij' (fun q => (-4 * (q.2 : ZMod (p ^ 1)), 16 * (2 * q.1 - T)))
      (fun q => ((q.2 / 16 + T) / 2, if h : q.1 = 0 then 1 else Units.mk0 (-q.1 / 4) (by
        intro h0; apply h; field_simp at h0; linear_combination -h0))) ?_ ?_ ?_ ?_
    · intro q hq
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq ⊢
      refine ⟨by linear_combination (-1024) * hq, ?_⟩
      exact mul_ne_zero (neg_ne_zero.mpr h4) q.2.ne_zero
    · intro q hq
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq ⊢
      obtain ⟨hq1, hq2⟩ := hq
      rw [dif_neg hq2, Units.val_mk0]
      have hX : -4 * (-q.1 / 4) = q.1 := by field_simp
      have hY : 16 * (2 * ((q.2 / 16 + T) / 2) - T) = q.2 := by field_simp; ring
      have e := iden ((q.2 / 16 + T) / 2) (-q.1 / 4)
      rw [hX, hY, hq1, sub_self] at e
      exact sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left h1024)
    · intro q _
      simp only
      have hne : -4 * (q.2 : ZMod (p ^ 1)) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr h4) q.2.ne_zero
      rw [dif_neg hne]
      ext
      · simp only; field_simp; ring
      · simp only [Units.val_mk0]; field_simp
    · intro q hq
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq
      obtain ⟨-, hq2⟩ := hq
      simp only [dif_neg hq2, Units.val_mk0]
      ext
      · simp only; field_simp
      · simp only; field_simp; ring
  · have hset : univ.filter (fun q : ZMod (p ^ 1) × ZMod (p ^ 1) =>
        q.2 ^ 2 = q.1 ^ 5 + 256 * T ^ 2 ∧ ¬ q.1 ≠ 0) = {(0, 16 * T), (0, -(16 * T))} := by
      ext q
      simp only [mem_filter, mem_univ, true_and, not_not, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hq, hq0⟩
        rw [hq0] at hq
        have : (q.2 - 16 * T) * (q.2 + 16 * T) = 0 := by linear_combination hq
        rcases mul_eq_zero.mp this with h | h
        · left; ext; exact hq0; linear_combination h
        · right; ext; exact hq0; linear_combination h
      · rintro (rfl | rfl)
        · exact ⟨by ring, rfl⟩
        · exact ⟨by ring, rfl⟩
    rw [hset, Finset.card_pair]
    intro h
    have := congrArg Prod.snd h
    simp only at this
    have h32T : 32 * T = 0 := by linear_combination this
    exact mul_ne_zero h32 hT h32T

/-- **`Eloc_curve_j5`**: for a prime `ℓ ∤ 10t`,
`E^{(5)}_ℓ(t) = 1 − (a_ℓ(t) ℓ + 1)/((ℓ² − 1)(ℓ − 1))` with
`a_ℓ(t) = ℓ − #{(X, Y) : Y² = X⁵ + 256t²}`. -/
theorem Eloc_curve_j5 (hp2 : p ≠ 2) (hp5 : p ≠ 5) (t : ℤ) (ht : ¬ (p : ℤ) ∣ t) :
    Elocj 5 p t = 1 - ((aCurve5 p t : ℂ) * p + 1) / (((p : ℂ) ^ 2 - 1) * ((p : ℂ) - 1)) := by
  have hp5' : ¬ p ∣ 5 := fun h =>
    hp5 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_five).mp h)
  rw [Elocj_eq_of_not_dvd 5 p t hp5' (by norm_num)]
  have hrec := ν_succ p 5 0 t
  rw [if_pos rfl, ν_zero, mul_one, zero_add, pow_one] at hrec
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hp1 : (p : ℂ) - 1 ≠ 0 := by
    intro h; have h' : (p : ℂ) = 1 := by linear_combination h
    norm_cast at h'; have := hp.out.one_lt; omega
  have hpp : (p : ℂ) ^ 2 - 1 ≠ 0 := by
    have : (p : ℂ) ^ 2 - 1 = ((p : ℂ) - 1) * ((p : ℂ) + 1) := by ring
    rw [this]
    refine mul_ne_zero hp1 ?_
    intro h; have h' : (p : ℂ) = -1 := by linear_combination h
    have := congrArg Complex.re h'; simp at this; linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  have hR : Rn p 5 1 t = (p : ℂ) * ν p 5 1 t - ((p : ℂ) - 1) := by
    rw [hrec]; field_simp; ring
  have hν : ν p 5 1 t = ((curvePoints5 p t : ℂ) - 2) / ((p : ℂ) - 1) := by
    unfold ν
    have hc := cnt5_add_two p hp2 t ht
    have hc' : (cnt (q := p ^ 1) 5 (t : ZMod (p ^ 1)) : ℂ) = (curvePoints5 p t : ℂ) - 2 := by
      rw [← hc]; push_cast; ring
    rw [hc', pow_one, Nat.totient_prime hp.out, Nat.cast_sub hp.out.one_lt.le, Nat.cast_one]
  rw [hR, hν]
  have hq : 1 - ((p : ℂ)⁻¹) ^ 2 ≠ 0 := by
    have e : 1 - ((p : ℂ)⁻¹) ^ 2 = ((p : ℂ) ^ 2 - 1) / (p : ℂ) ^ 2 := by field_simp
    rw [e]; exact div_ne_zero hpp (pow_ne_zero _ hp0)
  unfold Gt aCurve5
  push_cast
  field_simp
  ring

end CurveFive

end OddMurmurations
