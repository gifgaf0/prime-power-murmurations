import PrimeCubeMurmurations.Local

/-!
# Lemma 3, Kloosterman side: which levels vanish

`Bsum_vanish`: if `h² = 0` in `ZMod q` and `j h w ≠ 0` for every unit `w`, then
`Σ_{b unit} S(u² b^j, 1; q) = 0` for every unit `u`. (Substituting `b ↦ b(1 + hy)` multiplies
`b^j` by `1 + jhy`, and averaging over `y` kills the sum.)

Consequences, for a primitive `ψ` with values in a domain of characteristic `0`:
* `Bsum_prime_pow_vanish`: `B(ℓⁿ; ·) = 0` for `n ≥ 2` whenever `ℓ ∤ j` (all `ℓ`, including `2`);
* `Bsum_three_pow_vanish`: for `j = 3`, `B(3ⁿ; ·) = 0` for `n ≥ 4`.
(`B(27; ·) = 0` is `Bsum_twentyseven` in `TwentySeven.lean`.)
-/

open Finset

namespace CubeMurmurations

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {q : ℕ} [NeZero q]

lemma one_add_pow_of_sq_eq_zero {A : Type*} [CommRing A] {h : A} (hh : h ^ 2 = 0) (y : A)
    (j : ℕ) : (1 + h * y) ^ j = 1 + j * h * y := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih]
    push_cast
    linear_combination (j * y ^ 2) * hh

/-- The inner sum `Σ_{b unit} ψ(c b^j)` vanishes for a unit `c`. -/
lemma inner_vanish_pow (ψ : AddChar (ZMod q) R) (hψ : ψ.IsPrimitive) (j : ℕ)
    (h : ZMod q) (hh : h ^ 2 = 0) (hne : ∀ w : (ZMod q)ˣ, (j : ZMod q) * h * w ≠ 0)
    (c : (ZMod q)ˣ) : ∑ b : (ZMod q)ˣ, ψ (c * (b : ZMod q) ^ j) = 0 := by
  set S := ∑ b : (ZMod q)ˣ, ψ (c * (b : ZMod q) ^ j) with hS
  have hunit : ∀ y : ZMod q, IsUnit (1 + h * y) := fun y =>
    ⟨⟨1 + h * y, 1 - h * y, by linear_combination (-y ^ 2) * hh,
      by linear_combination (-y ^ 2) * hh⟩, rfl⟩
  have hshift : ∀ y : ZMod q, S = ∑ b : (ZMod q)ˣ,
      ψ (c * (b : ZMod q) ^ j) * ψ (y * ((j : ZMod q) * h * (c * (b : ZMod q) ^ j))) := by
    intro y
    have e1 : S = ∑ b : (ZMod q)ˣ, ψ (c * (((b * (hunit y).unit : (ZMod q)ˣ) : ZMod q)) ^ j) :=
      (Fintype.sum_equiv (Equiv.mulRight (hunit y).unit) _ _ (fun b => rfl)).symm
    rw [e1]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← AddChar.map_add_eq_mul]
    congr 1
    simp only [Units.val_mul, IsUnit.unit_spec, mul_pow, one_add_pow_of_sq_eq_zero hh]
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

/-- **Vanishing of the twisted average.** -/
theorem Bsum_vanish (ψ : AddChar (ZMod q) R) (hψ : ψ.IsPrimitive) (j : ℕ)
    (h : ZMod q) (hh : h ^ 2 = 0) (hne : ∀ w : (ZMod q)ˣ, (j : ZMod q) * h * w ≠ 0)
    (u : (ZMod q)ˣ) : Bsum ψ j u = 0 := by
  unfold Bsum kloost
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp_rw [AddChar.map_add_eq_mul]
  rw [← Finset.sum_mul]
  have := inner_vanish_pow ψ hψ j h hh hne (u ^ 2 * x)
  simp only [Units.val_mul, Units.val_pow_eq_pow_val] at this
  rw [Finset.sum_congr rfl (g := fun b : (ZMod q)ˣ => ψ ((u : ZMod q) ^ 2 * x * (b : ZMod q) ^ j))
    (fun b _ => by congr 1; ring), this, zero_mul]

/-- A version with `h = ℓ^k`: if `n ≤ 2k` and `ℓⁿ ∤ j ℓ^k`, then `B(ℓⁿ; ·) = 0`. -/
theorem Bsum_vanish_pow (l : ℕ) (n k j : ℕ) [NeZero (l ^ n)] (hk : n ≤ 2 * k)
    (hdiv : ¬ l ^ n ∣ j * l ^ k) (ψ : AddChar (ZMod (l ^ n)) R) (hψ : ψ.IsPrimitive)
    (u : (ZMod (l ^ n))ˣ) : Bsum ψ j u = 0 := by
  refine Bsum_vanish ψ hψ j ((l ^ k : ℕ) : ZMod (l ^ n)) ?_ ?_ u
  · rw [← Nat.cast_pow, ← pow_mul, ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow l (by omega)
  · intro w hw
    have h0 : ((j * l ^ k : ℕ) : ZMod (l ^ n)) = 0 := by
      have := congrArg (· * ((w⁻¹ : (ZMod (l ^ n))ˣ) : ZMod (l ^ n))) hw
      simp only [zero_mul, mul_assoc, Units.mul_inv, mul_one] at this
      rw [Nat.cast_mul]
      exact this
    exact hdiv ((ZMod.natCast_eq_zero_iff _ _).mp h0)

/-- **Lemma 3, Kloosterman side, `ℓ ∤ j`**: `B(ℓⁿ; ·) = 0` for every `n ≥ 2`. For `j = 3` this
covers `ℓ = 2` and every `ℓ ≥ 5`. -/
theorem Bsum_prime_pow_vanish (l : ℕ) [Fact l.Prime] (j : ℕ) (hlj : ¬ l ∣ j) (n : ℕ) (hn : 2 ≤ n)
    [NeZero (l ^ n)] (ψ : AddChar (ZMod (l ^ n)) R) (hψ : ψ.IsPrimitive) (u : (ZMod (l ^ n))ˣ) :
    Bsum ψ j u = 0 := by
  refine Bsum_vanish_pow l n (n - 1) j (by omega) ?_ ψ hψ u
  intro hd
  apply hlj
  have hl := (Fact.out : l.Prime)
  have : l ^ (n - 1) * l ∣ l ^ (n - 1) * j := by
    rw [← pow_succ, show n - 1 + 1 = n by omega, mul_comm]; exact hd
  exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hl.pos _) this

/-- **Lemma 3, Kloosterman side, `ℓ = 3`, `j = 3`**: `B(3ⁿ; ·) = 0` for every `n ≥ 4`. -/
theorem Bsum_three_pow_vanish (n : ℕ) (hn : 4 ≤ n) [NeZero (3 ^ n)]
    (ψ : AddChar (ZMod (3 ^ n)) R) (hψ : ψ.IsPrimitive) (u : (ZMod (3 ^ n))ˣ) :
    Bsum ψ 3 u = 0 := by
  refine Bsum_vanish_pow 3 n (n - 2) 3 (by omega) ?_ ψ hψ u
  intro hd
  have e : 3 * 3 ^ (n - 2) = 3 ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [e] at hd
  have := Nat.le_of_dvd (pow_pos (by norm_num) _) hd
  have := Nat.pow_lt_pow_right (by norm_num : 1 < 3) (show n - 1 < n by omega)
  omega

end CubeMurmurations
