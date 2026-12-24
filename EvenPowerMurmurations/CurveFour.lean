import EvenPowerMurmurations.ExactValues
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.JacobiSum.Basic

/-!
# The `j = 4` curve: `Y² = t² − 4X⁴` and the elliptic curve `y² = x³ − 4t²x`

`ℓ` an odd prime, `t ≠ 0` in `ZMod ℓ`, `ε` the quadratic character (`quadraticChar`, values in `ℤ`).

**`card_quartic_eq`**:
`#{(X, Y) : Y² = t² − 4X⁴} = #{(x, y) : y² = x³ − 4t²x} − ε(−1)`.

So the smooth model of the quartic has `1 + ε(−1) = 1 + χ_{−4}(ℓ)` points at infinity, against one for
the cubic, and both have the same number of projective points. The manuscript uses
`y² = x³ − 4t²x` as the model. (It is `2`-isogenous to `y² = x³ + 16t²x`, which has the same point
counts; that remark is not formalized, and was checked numerically for every `ℓ ≤ 53`, `t ≠ 0`.)

Proof, all by character sums:
* `card_sqrt`: `#{y : y² = a} = 1 + ε(a)`; `count_curve`: `#{y² = f(x)} = ℓ + Σ_x ε(f(x))`.
* `sum_sq_comp`: `Σ_X g(X²) = Σ_u (1 + ε(u)) g(u)`, so
  `Σ_X ε(t² − 4X⁴) = Σ_u ε(t² − 4u²) + Σ_u ε(u(t² − 4u²))`.
* `sum_conic`: `u = t x − t/2` gives `t² − 4u² = (2t)² x(1 − x)`, so the first sum is
  `J(ε, ε) = −ε(−1)` (Mathlib's `jacobiSum_nontrivial_inv`).
* `sum_cubic`: `u = −x/4` gives `u(t² − 4u²) = (1/4)² (x³ − 4t²x)`, so the second sum is
  `Σ_x ε(x³ − 4t²x)`.

STATUS: compiled (Lean v4.36.0-rc1, Mathlib 64fa0ec); axioms `propext`, `Classical.choice`,
`Quot.sound`.
-/

open Finset

namespace EvenMurmurations

set_option linter.unusedSectionVars false
set_option linter.deprecated false

section CurveFour

variable {l : ℕ} [hl : Fact l.Prime]

lemma two_ne_zero_zmod (hl2 : l ≠ 2) : (2 : ZMod l) ≠ 0 := by
  intro h
  have h' : ((2 : ℤ) : ZMod l) = 0 := by exact_mod_cast h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
  have h'' : l ∣ 2 := by exact_mod_cast h'
  have hle := Nat.le_of_dvd two_pos h''
  have := hl.out.two_le
  omega

lemma ringChar_ne_two (hl2 : l ≠ 2) : ringChar (ZMod l) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  exact hl2

/-- `#{y : y² = a} = ε(a) + 1`. -/
lemma card_sqrt (hl2 : l ≠ 2) (a : ZMod l) :
    (#{y : ZMod l | y ^ 2 = a} : ℤ) = quadraticChar (ZMod l) a + 1 := by
  have h2 := two_ne_zero_zmod hl2
  by_cases ha : a = 0
  · subst ha
    have hset : ({y : ZMod l | y ^ 2 = 0} : Finset (ZMod l)) = {0} := by
      ext y
      simp
    rw [hset, Finset.card_singleton, MulChar.map_zero]
    norm_num
  · by_cases hsq : IsSquare a
    · obtain ⟨s, rfl⟩ := hsq
      have hs0 : s ≠ 0 := by
        rintro rfl
        exact ha (mul_zero 0)
      have hne : s ≠ -s := by
        intro h
        apply hs0
        have h2s : 2 * s = 0 := by linear_combination h
        exact (mul_eq_zero.mp h2s).resolve_left h2
      have hset : ({y : ZMod l | y ^ 2 = s * s} : Finset (ZMod l)) = {s, -s} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hy
          have hf : (y - s) * (y + s) = 0 := by linear_combination hy
          rcases mul_eq_zero.mp hf with h | h
          · left
            linear_combination h
          · right
            linear_combination h
        · rintro (rfl | rfl) <;> ring
      rw [hset, Finset.card_pair hne, ← sq, quadraticChar_sq_one' hs0]
      norm_num
    · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun y _ hy =>
        hsq ⟨y, by rw [← hy, sq]⟩), quadraticChar_neg_one_iff_not_isSquare.mpr hsq]
      norm_num

/-- `#{(x, y) : y² = f(x)} = ℓ + Σ_x ε(f(x))`. -/
lemma count_curve (hl2 : l ≠ 2) (f : ZMod l → ZMod l) :
    (#{p : ZMod l × ZMod l | p.2 ^ 2 = f p.1} : ℤ) =
      l + ∑ x : ZMod l, quadraticChar (ZMod l) (f x) := by
  have h : #{p : ZMod l × ZMod l | p.2 ^ 2 = f p.1} =
      ∑ x : ZMod l, #{y : ZMod l | y ^ 2 = f x} := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    simp_rw [Finset.card_filter]
  rw [h]
  push_cast
  simp_rw [card_sqrt hl2]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  ring

/-- `Σ_X g(X²) = Σ_u (ε(u) + 1) g(u)`. -/
lemma sum_sq_comp (hl2 : l ≠ 2) (g : ZMod l → ℤ) :
    ∑ X : ZMod l, g (X ^ 2) = ∑ u : ZMod l, (quadraticChar (ZMod l) u + 1) * g u := by
  rw [← Finset.sum_fiberwise univ (fun X : ZMod l => X ^ 2)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => g u) (fun X hX => by rw [(mem_filter.mp hX).2]),
    sum_const, nsmul_eq_mul, card_sqrt hl2]

/-- `Σ_u ε(t² − 4u²) = J(ε, ε) = −ε(−1)` for `t ≠ 0`. -/
lemma sum_conic (hl2 : l ≠ 2) {t : ZMod l} (ht : t ≠ 0) :
    ∑ u : ZMod l, quadraticChar (ZMod l) (t ^ 2 - 4 * u ^ 2) = -quadraticChar (ZMod l) (-1) := by
  have h2 := two_ne_zero_zmod hl2
  obtain ⟨h, hh⟩ : ∃ h : ZMod l, 2 * h = 1 := ⟨2⁻¹, mul_inv_cancel₀ h2⟩
  have h2t : 2 * t ≠ 0 := mul_ne_zero h2 ht
  have hε1 : quadraticChar (ZMod l) ≠ 1 := quadraticChar_ne_one (ringChar_ne_two hl2)
  have hinv : (quadraticChar (ZMod l))⁻¹ = quadraticChar (ZMod l) :=
    (quadraticChar_isQuadratic (ZMod l)).inv
  have hJ := jacobiSum_nontrivial_inv hε1
  rw [hinv] at hJ
  rw [← hJ]
  unfold jacobiSum
  symm
  refine Fintype.sum_equiv ((Equiv.mulLeft₀ t ht).trans (Equiv.subRight (t * h))) _ _ (fun x => ?_)
  simp only [Equiv.trans_apply, Equiv.mulLeft₀_apply, Equiv.subRight_apply]
  rw [show t ^ 2 - 4 * (t * x - t * h) ^ 2 = (2 * t) ^ 2 * (x * (1 - x)) by
    linear_combination (4 * t ^ 2 * x - t ^ 2 * (1 + 2 * h)) * hh,
    map_mul, quadraticChar_sq_one' h2t, one_mul, map_mul]

/-- `Σ_u ε(u(t² − 4u²)) = Σ_x ε(x³ − 4t²x)`. -/
lemma sum_cubic (hl2 : l ≠ 2) (t : ZMod l) :
    ∑ u : ZMod l, quadraticChar (ZMod l) u * quadraticChar (ZMod l) (t ^ 2 - 4 * u ^ 2) =
      ∑ x : ZMod l, quadraticChar (ZMod l) (x ^ 3 - 4 * t ^ 2 * x) := by
  have h2 := two_ne_zero_zmod hl2
  have h4 : (4 : ZMod l) ≠ 0 := by
    rw [show (4 : ZMod l) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  obtain ⟨k, hk⟩ : ∃ k : ZMod l, 4 * k = 1 := ⟨4⁻¹, mul_inv_cancel₀ h4⟩
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hk
    exact zero_ne_one hk
  have hnk : -k ≠ 0 := neg_ne_zero.mpr hk0
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft₀ (-k) hnk)
    (fun x => quadraticChar (ZMod l) (x ^ 3 - 4 * t ^ 2 * x))
    (fun u => quadraticChar (ZMod l) u * quadraticChar (ZMod l) (t ^ 2 - 4 * u ^ 2)) (fun x => ?_)
  simp only [Equiv.mulLeft₀_apply]
  rw [← map_mul,
    show -k * x * (t ^ 2 - 4 * (-k * x) ^ 2) = k ^ 2 * (x ^ 3 - 4 * t ^ 2 * x) by
      linear_combination (k ^ 2 * x ^ 3 + k * t ^ 2 * x) * hk,
    map_mul, quadraticChar_sq_one' hk0, one_mul]

/-- **The `j = 4` point count**: for `t ≠ 0`,
`#{(X, Y) : Y² = t² − 4X⁴} = #{(x, y) : y² = x³ − 4t²x} − ε(−1)`. -/
theorem card_quartic_eq (hl2 : l ≠ 2) {t : ZMod l} (ht : t ≠ 0) :
    (#{p : ZMod l × ZMod l | p.2 ^ 2 = t ^ 2 - 4 * p.1 ^ 4} : ℤ) =
      #{p : ZMod l × ZMod l | p.2 ^ 2 = p.1 ^ 3 - 4 * t ^ 2 * p.1} -
        quadraticChar (ZMod l) (-1) := by
  have c1 := count_curve hl2 (fun X => t ^ 2 - 4 * X ^ 4)
  have c2 := count_curve hl2 (fun x => x ^ 3 - 4 * t ^ 2 * x)
  rw [c1, c2]
  have e : ∑ X : ZMod l, quadraticChar (ZMod l) (t ^ 2 - 4 * X ^ 4) =
      ∑ X : ZMod l, (fun u => quadraticChar (ZMod l) (t ^ 2 - 4 * u ^ 2)) (X ^ 2) := by
    refine Finset.sum_congr rfl fun X _ => ?_
    simp only
    rw [show (X ^ 2) ^ 2 = X ^ 4 by ring]
  rw [e, sum_sq_comp hl2 (fun u => quadraticChar (ZMod l) (t ^ 2 - 4 * u ^ 2))]
  simp only [add_mul, one_mul, Finset.sum_add_distrib]
  rw [sum_cubic hl2 t, sum_conic hl2 ht]
  ring

end CurveFour

end EvenMurmurations
