import OddPowerMurmurations.GlobalOdd

/-!
# Even exponents, `t = 0`: everything reduces to `j = 2`

For every `m` (so for every even exponent `j = 2m`, and trivially for `m = 0`):

* `card_zero_even`, `cnt_even_zero`: for each unit `b`, `α ↦ α (b^m)⁻¹` turns `−α² = b^{2m}` into
  `−β² = 1`, so the local count at `t = 0` does not depend on `m`:
  `cnt (2m) 0 = cnt 2 0` for every modulus `q`.
* `ν_even_zero`, `δ_even_zero`, `Elocj_even_zero`: hence `ν^{(2m)}_0(pⁿ) = ν^{(2)}_0(pⁿ)`,
  `δ^{(2m)}_0(pⁿ) = δ^{(2)}_0(pⁿ)` and `E^{(2m)}_p(0) = E^{(2)}_p(0)` at every prime `p`.
* `sum_Bsum_even`, `Rsum_even_zero`: for each unit `b`, `u ↦ u b^m` permutes the units, so
  `Σ_u B^{(2m)}(c; u) = Σ_u B^{(2)}(c; u)`, i.e. `R^{(2m)}_c(0) = R^{(2)}_c(0)`, for every modulus `c`
  and every additive character.
* `Rn_even_zero`, `Rcj_even_zero`, `Wj_even_zero`: the same for the normalized objects of
  `TheoremC` and `GlobalOdd`: `W^{(2m)}(c, 0) = W^{(2)}(c, 0)` for every `c`.

So every statement about `t = 0` for even `j` (in particular the ordered sum
`Σ_{c ≤ C} W^{(j)}(c, 0) → π/4`) is the statement for `j = 2`.

STATUS: compiled (Lean v4.36.0-rc1, Mathlib 64fa0ec); axioms `propext`, `Classical.choice`,
`Quot.sound`.
-/

open Finset CubeMurmurations OddMurmurations

namespace EvenMurmurations

set_option linter.unusedSectionVars false
set_option linter.deprecated false

section Count

variable {q : ℕ} [NeZero q]

/-- For a unit `b`, `#{α : −α² = b^{2m}} = #{β : −β² = 1}` (the bijection is `α ↦ α (b^m)⁻¹`). -/
lemma card_zero_even (m : ℕ) (b : (ZMod q)ˣ) :
    #{α : ZMod q | α * (0 - α) = (b : ZMod q) ^ (2 * m)} =
      #{β : ZMod q | β * (0 - β) = 1} := by
  have hBm := Units.mul_inv (b ^ m)
  have hj' : (b : ZMod q) ^ (2 * m) = ((b ^ m : (ZMod q)ˣ) : ZMod q) ^ 2 := by
    rw [Units.val_pow_eq_pow_val]; ring
  refine Finset.card_nbij' (fun α => α * (((b ^ m)⁻¹ : (ZMod q)ˣ) : ZMod q))
    (fun β => β * ((b ^ m : (ZMod q)ˣ) : ZMod q)) ?_ ?_ ?_ ?_
  · intro α hα
    simp only [Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hα ⊢
    linear_combination (((b ^ m)⁻¹ : (ZMod q)ˣ) : ZMod q) ^ 2 * hα +
      (((b ^ m)⁻¹ : (ZMod q)ˣ) : ZMod q) ^ 2 * hj' +
      ((((b ^ m)⁻¹ : (ZMod q)ˣ) : ZMod q) * ((b ^ m : (ZMod q)ˣ) : ZMod q) + 1) * hBm
  · intro β hβ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hβ ⊢
    linear_combination ((b ^ m : (ZMod q)ˣ) : ZMod q) ^ 2 * hβ - hj'
  · intro α _
    dsimp only
    linear_combination α * Units.inv_mul (b ^ m)
  · intro β _
    dsimp only
    linear_combination β * hBm

/-- **The local count at `t = 0` does not depend on the even exponent**: `cnt (2m) 0 = cnt 2 0`. -/
theorem cnt_even_zero (m : ℕ) : cnt (q := q) (2 * m) (0 : ZMod q) = cnt (q := q) 2 0 := by
  unfold cnt
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [card_zero_even m b]
  have h := card_zero_even (q := q) 1 b
  rw [mul_one] at h
  exact h.symm

end Count

section Kloosterman

variable {R : Type*} [CommRing R] {q : ℕ} [NeZero q]

/-- `Σ_u B^{(2k)}(q; u) = Σ_b Σ_v S(v², 1; q)` (unnormalized), for every `k`. -/
lemma sum_Bsum_even_aux (ψ : AddChar (ZMod q) R) (k : ℕ) :
    ∑ u : (ZMod q)ˣ, Bsum ψ (2 * k) (u : ZMod q) =
      ∑ _b : (ZMod q)ˣ, ∑ v : (ZMod q)ˣ, kloost ψ ((v : ZMod q) ^ 2) 1 := by
  unfold Bsum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Fintype.sum_equiv (Equiv.mulRight (b ^ k)) _ _ (fun u => ?_)
  simp only [Equiv.coe_mulRight, Units.val_mul, Units.val_pow_eq_pow_val]
  rw [show (u : ZMod q) ^ 2 * (b : ZMod q) ^ (2 * k) = ((u : ZMod q) * (b : ZMod q) ^ k) ^ 2 by ring]

/-- **`R_c(0)` does not depend on the even exponent** (unnormalized form):
`Σ_u B^{(2m)}(q; u) = Σ_u B^{(2)}(q; u)`. -/
theorem sum_Bsum_even (ψ : AddChar (ZMod q) R) (m : ℕ) :
    ∑ u : (ZMod q)ˣ, Bsum ψ (2 * m) (u : ZMod q) = ∑ u : (ZMod q)ˣ, Bsum ψ 2 (u : ZMod q) := by
  have h1 := sum_Bsum_even_aux ψ 1
  rw [mul_one] at h1
  rw [sum_Bsum_even_aux ψ m, h1]

/-- `R^{(2m)}_c(0) = R^{(2)}_c(0)` for the unnormalized `Rsum`. -/
theorem Rsum_even_zero {c : ℕ} [NeZero c] (ψ : AddChar (ZMod c) R) (m : ℕ) :
    Rsum ψ (2 * m) 0 = Rsum ψ 2 0 := by
  unfold Rsum
  simp only [mul_zero, AddChar.map_zero_eq_one, mul_one]
  exact sum_Bsum_even ψ m

end Kloosterman

/-! ## The normalized objects -/

/-- `ν^{(2m)}_0(pⁿ) = ν^{(2)}_0(pⁿ)`. -/
theorem ν_even_zero (p : ℕ) [Fact p.Prime] (m n : ℕ) : ν p (2 * m) n 0 = ν p 2 n 0 := by
  unfold ν
  rw [Int.cast_zero, cnt_even_zero]

/-- `δ^{(2m)}_0(pⁿ) = δ^{(2)}_0(pⁿ)`. -/
theorem δ_even_zero (p : ℕ) [Fact p.Prime] (m n : ℕ) : δ p (2 * m) n 0 = δ p 2 n 0 := by
  unfold δ
  simp_rw [ν_even_zero]

/-- `E^{(2m)}_p(0) = E^{(2)}_p(0)` at every prime. -/
theorem Elocj_even_zero (m p : ℕ) [Fact p.Prime] : Elocj (2 * m) p 0 = Elocj 2 p 0 := by
  unfold Elocj
  simp_rw [δ_even_zero]

/-- `R^{(2m)}_n(0) = R^{(2)}_n(0)` at every prime power. -/
theorem Rn_even_zero (p : ℕ) [Fact p.Prime] (m n : ℕ) : Rn p (2 * m) n 0 = Rn p 2 n 0 := by
  unfold Rn
  rw [Int.cast_zero, Rsum_even_zero]

/-- `R^{(2m)}_c(0) = R^{(2)}_c(0)` for every `c`. -/
theorem Rcj_even_zero (m c : ℕ) : Rcj (2 * m) 0 c = Rcj 2 0 c := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp [Rcj]
  · have : NeZero c := ⟨hc.ne'⟩
    rw [Rcj_eq, Rcj_eq, Int.cast_zero, Rsum_even_zero]

/-- **`W^{(2m)}(c, 0) = W^{(2)}(c, 0)` for every `c`**: the `t = 0` weights of every even exponent
are those of the prime squares. -/
theorem Wj_even_zero (m c : ℕ) : Wj (2 * m) 0 c = Wj 2 0 c := by
  unfold Wj
  rw [Rcj_even_zero]

/-- The partial sums at `t = 0` coincide for every even exponent, so the ordered-sum limit
`Σ_{c ≤ C} W(c, 0) → π/4` (`tendsto_sum_wA` of the prime-square formalization) transfers. -/
theorem sum_Wj_even_zero (m C : ℕ) :
    ∑ c ∈ Finset.Icc 1 C, Wj (2 * m) 0 c = ∑ c ∈ Finset.Icc 1 C, Wj 2 0 c :=
  Finset.sum_congr rfl fun c _ => Wj_even_zero m c

end EvenMurmurations
