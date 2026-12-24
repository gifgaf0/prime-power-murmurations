import PrimeCubeMurmurations.TheoremC

/-!
# Lemma 3 in general: the levels stop at every prime, for every exponent `j`

Let `e = v_ℓ(j)` with `j ≥ 1`. Then `B(ℓⁿ; ·) = 0` for
* `n ≥ e + 2` if `ℓ` is odd,
* `n ≥ e + 3` if `ℓ = 2`
(and for `n ≥ 2` if `ℓ ∤ j`, which is `Bsum_prime_pow_vanish`).

The proof generalizes the substitution of `Levels.lean`. Put `m = n − 1 − e ≥ 1`. Every binomial
term `C(j,k) ℓ^{km}`, `k ≥ 2`, is divisible by `ℓⁿ` (because `v_ℓ(C(j,k)) ≥ e − v_ℓ(k)`), so
`(1 + ℓ^m y)^j = 1 + j ℓ^m y` in `ZMod ℓⁿ`, and `j ℓ^m` is `ℓ^{n−1}` times a unit. Substituting
`b ↦ b(1 + ℓ^m y)` and averaging over `y` kills `Σ_b ψ(c b^j)`.

This is a different route from the paper, which passes through the `ν` side; here the `ν` side
(`ν_stable_general`) and Theorem C for every `j` at every prime (`theoremC_general`) follow.
-/

open Finset

namespace CubeMurmurations

set_option linter.unusedSectionVars false
set_option linter.deprecated false

section Generic

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {q : ℕ} [NeZero q]

/-- The inner sum `Σ_b ψ(c b^j)` vanishes when `b ↦ b(1 + hy)` multiplies `b^j` by `1 + jhy`. -/
lemma inner_vanish_gen (ψ : AddChar (ZMod q) R) (hψ : ψ.IsPrimitive) (j : ℕ) (h : ZMod q)
    (hunit : ∀ y : ZMod q, IsUnit (1 + h * y))
    (hpow : ∀ y : ZMod q, (1 + h * y) ^ j = 1 + j * h * y)
    (hne : ∀ w : (ZMod q)ˣ, (j : ZMod q) * h * w ≠ 0)
    (c : (ZMod q)ˣ) : ∑ b : (ZMod q)ˣ, ψ (c * (b : ZMod q) ^ j) = 0 := by
  set S := ∑ b : (ZMod q)ˣ, ψ (c * (b : ZMod q) ^ j) with hS
  have hshift : ∀ y : ZMod q, S = ∑ b : (ZMod q)ˣ,
      ψ (c * (b : ZMod q) ^ j) * ψ (y * ((j : ZMod q) * h * (c * (b : ZMod q) ^ j))) := by
    intro y
    have e1 : S = ∑ b : (ZMod q)ˣ, ψ (c * (((b * (hunit y).unit : (ZMod q)ˣ) : ZMod q)) ^ j) :=
      (Fintype.sum_equiv (Equiv.mulRight (hunit y).unit) _ _ (fun b => rfl)).symm
    rw [e1]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← AddChar.map_add_eq_mul]
    congr 1
    simp only [Units.val_mul, IsUnit.unit_spec, mul_pow, hpow]
    ring
  have hsum : (Fintype.card (ZMod q) : R) * S = 0 := by
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    rw [Finset.sum_congr rfl (fun y _ => hshift y), Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hb : (j : ZMod q) * h * (c * (b : ZMod q) ^ j) ≠ 0 := by
      have := hne (c * b ^ j)
      simpa [mul_assoc] using this
    rw [← Finset.mul_sum, AddChar.sum_mulShift _ hψ]
    simp only [hb, ite_false, Nat.cast_zero, mul_zero]
  have hc : (Fintype.card (ZMod q) : R) ≠ 0 := by
    rw [ZMod.card]; exact_mod_cast NeZero.ne q
  exact (mul_eq_zero.mp hsum).resolve_left hc

/-- The same conclusion for the twisted average `B(q; u)`. -/
theorem Bsum_vanish_gen (ψ : AddChar (ZMod q) R) (hψ : ψ.IsPrimitive) (j : ℕ) (h : ZMod q)
    (hunit : ∀ y : ZMod q, IsUnit (1 + h * y))
    (hpow : ∀ y : ZMod q, (1 + h * y) ^ j = 1 + j * h * y)
    (hne : ∀ w : (ZMod q)ˣ, (j : ZMod q) * h * w ≠ 0)
    (u : (ZMod q)ˣ) : Bsum ψ j u = 0 := by
  unfold Bsum kloost
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp_rw [AddChar.map_add_eq_mul]
  rw [← Finset.sum_mul]
  have := inner_vanish_gen ψ hψ j h hunit hpow hne (u ^ 2 * x)
  simp only [Units.val_mul, Units.val_pow_eq_pow_val] at this
  rw [Finset.sum_congr rfl (g := fun b : (ZMod q)ˣ => ψ ((u : ZMod q) ^ 2 * x * (b : ZMod q) ^ j))
    (fun b _ => by congr 1; ring), this, zero_mul]

end Generic

/-! ## The binomial estimate -/

section Binomial

variable (l : ℕ) [hl : Fact l.Prime]

lemma lt_two_pow_pred (k : ℕ) (hk : 3 ≤ k) : k < 2 ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]
    omega

/-- `(k − 1) m ≥ v_ℓ(k) + 1` for `2 ≤ k`, `m ≥ 1`, with `m ≥ 2` if `ℓ = 2`. -/
lemma val_bound (k m : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) (h2 : l = 2 → 2 ≤ m) :
    padicValNat l k + 1 ≤ (k - 1) * m := by
  have hk0 : k ≠ 0 := by omega
  rcases Nat.lt_or_ge k 3 with h | h
  · obtain rfl : k = 2 := by omega
    by_cases hl2 : l = 2
    · subst hl2; rw [padicValNat_self]; have := h2 rfl; omega
    · have : padicValNat l 2 = 0 := by
        apply padicValNat.eq_zero_of_not_dvd
        intro hd
        exact hl2 ((Nat.prime_dvd_prime_iff_eq hl.out Nat.prime_two).mp hd)
      rw [this]; omega
  · have hle : l ^ padicValNat l k ≤ k := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    have h2le : 2 ^ padicValNat l k ≤ k :=
      le_trans (Nat.pow_le_pow_left hl.out.two_le _) hle
    have hv : padicValNat l k ≤ k - 2 := by
      by_contra hc
      have : 2 ^ (k - 1) ≤ 2 ^ padicValNat l k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have := lt_two_pow_pred k h
      omega
    have : k - 1 ≤ (k - 1) * m := Nat.le_mul_of_pos_right _ (by omega)
    omega

/-- `ℓ^{m+1+e} ∣ C(j,k) ℓ^{km}` for `2 ≤ k ≤ j`, `e = v_ℓ(j)`. -/
lemma dvd_choose_mul (j k m : ℕ) (hj : 0 < j) (hk : 2 ≤ k) (hkj : k ≤ j) (hm : 1 ≤ m)
    (h2 : l = 2 → 2 ≤ m) :
    l ^ (m + 1 + padicValNat l j) ∣ j.choose k * l ^ (k * m) := by
  have hC : j.choose k ≠ 0 := (Nat.choose_pos hkj).ne'
  have hlpos : l ^ (k * m) ≠ 0 := pow_ne_zero _ hl.out.ne_zero
  rw [padicValNat_dvd_iff_le (mul_ne_zero hC hlpos), padicValNat.mul hC hlpos,
    padicValNat.prime_pow]
  -- `k C(j,k) = j C(j−1,k−1)`
  have hkC : k * j.choose k = j * (j - 1).choose (k - 1) := by
    have := Nat.add_one_mul_choose_eq (j - 1) (k - 1)
    rw [show j - 1 + 1 = j by omega, show k - 1 + 1 = k by omega] at this
    rw [this, mul_comm]
  have hval : padicValNat l j ≤ padicValNat l k + padicValNat l (j.choose k) := by
    have hC' : (j - 1).choose (k - 1) ≠ 0 := (Nat.choose_pos (by omega)).ne'
    have e1 : padicValNat l (k * j.choose k) = padicValNat l k + padicValNat l (j.choose k) :=
      padicValNat.mul (by omega) hC
    have e2 : padicValNat l (j * (j - 1).choose (k - 1)) =
        padicValNat l j + padicValNat l ((j - 1).choose (k - 1)) :=
      padicValNat.mul (by omega) hC'
    rw [hkC] at e1
    omega
  have hb := val_bound l k m hk hm h2
  have : k * m = (k - 1) * m + m := by
    rw [show k = (k - 1) + 1 by omega, Nat.add_mul, one_mul]; simp
  omega

/-- `(1 + ℓ^m y)^j = 1 + j ℓ^m y` in `ZMod ℓⁿ`, `n = m + 1 + e`. -/
lemma one_add_pow_eq (j m n : ℕ) (hnm : n = m + 1 + padicValNat l j) (hj : 0 < j) (hm : 1 ≤ m)
    (h2 : l = 2 → 2 ≤ m) (y : ZMod (l ^ n)) :
    (1 + ((l ^ m : ℕ) : ZMod (l ^ n)) * y) ^ j = 1 + (j : ZMod (l ^ n)) * ((l ^ m : ℕ) : ZMod _) * y := by
  rw [add_comm (1 : ZMod (l ^ n)), add_pow]
  have hsplit : range (j + 1) = insert 0 (insert 1 (Icc 2 j)) := by
    ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [hsplit, sum_insert (by simp), sum_insert (by simp)]
  rw [Finset.sum_eq_zero (s := Icc 2 j)]
  · simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_one,
      one_pow, Nat.choose_one_right, tsub_zero]
    ring
  · intro k hk
    obtain ⟨hk2, hkj⟩ := mem_Icc.mp hk
    have hd := dvd_choose_mul l j k m hj hk2 hkj hm h2
    rw [← hnm] at hd
    have h0 : ((j.choose k * l ^ (k * m) : ℕ) : ZMod (l ^ n)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h0
    rw [one_pow, mul_one, mul_pow, Nat.cast_pow, ← pow_mul,
      show ((l : ZMod (l ^ n)) ^ (m * k) * y ^ k * (j.choose k : ZMod (l ^ n))) =
        y ^ k * ((j.choose k : ZMod (l ^ n)) * (l : ZMod (l ^ n)) ^ (k * m)) by ring, h0, mul_zero]

end Binomial

/-! ## Lemma 3, Kloosterman side, at every prime -/

section Vanish

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
variable (l : ℕ) [hl : Fact l.Prime]

/-- **Lemma 3, Kloosterman side, in general**: with `e = v_ℓ(j)`, `j ≥ 1`,
`B(ℓⁿ; ·) = 0` whenever `n ≥ e + 2` (`ℓ` odd) or `n ≥ e + 3` (`ℓ = 2`). -/
theorem Bsum_vanish_general (j : ℕ) (hj : 0 < j) (n : ℕ) (hn : padicValNat l j + 2 ≤ n)
    (h2 : l = 2 → padicValNat l j + 3 ≤ n) [NeZero (l ^ n)]
    (ψ : AddChar (ZMod (l ^ n)) R) (hψ : ψ.IsPrimitive) (u : (ZMod (l ^ n))ˣ) :
    Bsum ψ j u = 0 := by
  set e := padicValNat l j with he
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + e := ⟨n - 1 - e, by omega⟩
  have hm : 1 ≤ m := by omega
  have hm2 : l = 2 → 2 ≤ m := fun h => by have := h2 h; omega
  refine Bsum_vanish_gen ψ hψ j ((l ^ m : ℕ) : ZMod (l ^ (m + 1 + e))) ?_ ?_ ?_ u
  · intro y
    rw [add_comm (1 : ZMod (l ^ (m + 1 + e)))]
    refine IsNilpotent.isUnit_add_one ?_
    refine (Commute.all _ _).isNilpotent_mul_right ?_
    refine ⟨m + 1 + e, ?_⟩
    rw [← Nat.cast_pow, ← pow_mul, ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow l (by nlinarith)
  · intro y; exact one_add_pow_eq l j m _ rfl hj hm hm2 y
  · intro w hw
    have h0 : ((j * l ^ m : ℕ) : ZMod (l ^ (m + 1 + e))) = 0 := by
      have := congrArg (· * ((w⁻¹ : (ZMod (l ^ (m + 1 + e)))ˣ) : ZMod (l ^ (m + 1 + e)))) hw
      simp only [zero_mul, mul_assoc, Units.mul_inv, mul_one] at this
      rw [Nat.cast_mul]
      exact this
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hne : j * l ^ m ≠ 0 := mul_ne_zero (by omega) (pow_ne_zero _ hl.out.ne_zero)
    rw [padicValNat_dvd_iff_le hne, padicValNat.mul (by omega) (pow_ne_zero _ hl.out.ne_zero),
      padicValNat.prime_pow] at hd
    omega

end Vanish

/-! ## Consequences with the standard characters -/

variable (p : ℕ) [hp : Fact p.Prime] (j : ℕ)

/-- The last level that can be nonzero: `1` if `p ∤ j`; `v_p(j) + 1` for odd `p ∣ j`;
`v_2(j) + 2` for `p = 2 ∣ j`. -/
def sBound : ℕ :=
  if ¬ p ∣ j then 1 else if p = 2 then padicValNat p j + 2 else padicValNat p j + 1

lemma one_le_sBound : 1 ≤ sBound p j := by
  unfold sBound; split_ifs <;> omega

lemma Bsum_std_vanish (hj : 0 < j) (n : ℕ) (hn : sBound p j < n) (u : (ZMod (p ^ n))ˣ) :
    Bsum (std p n) j (u : ZMod (p ^ n)) = 0 := by
  unfold sBound at hn
  by_cases hpj : p ∣ j
  · rw [if_neg (not_not.mpr hpj)] at hn
    refine Bsum_vanish_general p j hj n ?_ ?_ _ (ZMod.isPrimitive_stdAddChar _) u
    · split_ifs at hn <;> omega
    · intro h2; rw [if_pos h2] at hn; omega
  · rw [if_pos hpj] at hn
    exact Bsum_prime_pow_vanish p j hpj n (by omega) _ (ZMod.isPrimitive_stdAddChar _) u

/-- `R_n(t) = 0` for every `n` beyond `sBound p j`. -/
theorem Rn_vanish_general (hj : 0 < j) (t : ℤ) (n : ℕ) (hn : sBound p j < n) :
    Rn p j n t = 0 := by
  unfold Rn Rsum
  rw [Finset.sum_eq_zero (fun u _ => by rw [Bsum_std_vanish p j hj n hn u, zero_mul]), zero_div]

/-- **Lemma 3, `ν` side, in general**: `ν_t(pⁱ)` is independent of `i` for `i ≥ sBound p j`, i.e.
`i ≥ v_p(j) + 1` (`p` odd), `i ≥ 1` (`p = 2 ∤ j`), `i ≥ v_2(j) + 2` (`p = 2 ∣ j`). -/
theorem ν_stable_general (hj : 0 < j) (t : ℤ) (i : ℕ) (hi : sBound p j ≤ i) :
    ν p j i t = ν p j (sBound p j) t := by
  have h1 := one_le_sBound p j
  have := ν_stable p j t (sBound p j) (fun n hn => Rn_vanish_general p j hj t n hn) i
    (by rw [max_eq_left h1]; exact hi)
  rwa [max_eq_left h1] at this

/-- **Theorem C for every exponent `j ≥ 1` at every prime `p`**:
`E_p(t) = 1 + Σ_{n=1}^{s} G̃(pⁿ) R_n(t)` with `s = sBound p j`. -/
theorem theoremC_general (hj : 0 < j) (t : ℤ) :
    HasSum (fun n => δ p j n t * (p : ℂ)⁻¹ ^ n)
      (1 + ∑ n ∈ Icc 1 (sBound p j), Gt p n * Rn p j n t) :=
  theoremC p j t _ (fun n hn => Rn_vanish_general p j hj t n hn)

/-- For `j = 3` the general vanishing contains `B(27; ·) = 0` (proved by `decide` in
`TwentySeven.lean`) as the case `ℓ = 3`, `n = 3`, with a general proof. -/
example (ψ : AddChar (ZMod (3 ^ 3)) ℂ) (hψ : ψ.IsPrimitive) (u : (ZMod (3 ^ 3))ˣ) :
    Bsum ψ 3 u = 0 :=
  Bsum_vanish_general 3 3 (by norm_num) 3 (by rw [padicValNat_self]) (by norm_num) ψ hψ u

end CubeMurmurations
