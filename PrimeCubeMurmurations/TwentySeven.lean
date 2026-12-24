import PrimeCubeMurmurations.WeightNine

set_option linter.deprecated false

/-!
# Lemma 3 at `27`: `B(27; ·) = 0` for `j = 3`

A finite computation, as for Proposition 4: the coefficients of `Σ_b S(u²b³, 1; 27)` in the
values `ψ(k)` are `9`-periodic in `k`, and a primitive character of `ZMod 27` kills every
`9`-periodic combination. Together with `Bsum_three_pow_vanish` (`n ≥ 4`) and
`Bsum_prime_pow_vanish` this gives, for `j = 3`, `B(ℓⁿ; ·) = 0` for `n ≥ 2` when `ℓ ≠ 3` and
for `n ≥ 3` when `ℓ = 3`: the only level beyond `ℓ` is `9`.
-/

open Finset

namespace CubeMurmurations

variable {R : Type*} [CommRing R] [IsDomain R]

/-- A primitive character of `ZMod 27` kills every `9`-periodic integer combination. -/
lemma sum_periodic_eq_zero27 (ψ : AddChar (ZMod 27) R) (hψ : ψ.IsPrimitive) (f : ZMod 27 → ℤ)
    (hf : ∀ k, f (k + 9) = f k) : ∑ k : ZMod 27, f k • ψ k = 0 := by
  have h3 : ψ 9 ≠ 1 := by
    intro h
    apply hψ (show (9 : ZMod 27) ≠ 0 by decide)
    ext x
    rw [AddChar.mulShift_apply, AddChar.one_apply, ← ZMod.natCast_zmod_val x, ← nsmul_one,
      mul_smul_comm, mul_one, AddChar.map_nsmul_eq_pow, h, one_pow]
  have hshift : ∑ k : ZMod 27, f k • ψ k = ψ 9 * ∑ k : ZMod 27, f k • ψ k := by
    rw [Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.subRight 9) _ _ (fun k => ?_))
    have e1 := hf (k - 9)
    rw [sub_add_cancel] at e1
    rw [Equiv.subRight_apply, mul_smul_comm, ← AddChar.map_add_eq_mul, add_sub_cancel, e1]
  have : (1 - ψ 9) * ∑ k : ZMod 27, f k • ψ k = 0 := by
    rw [sub_mul, one_mul, ← hshift, sub_self]
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm h3))

/-- The units of `ZMod 27`. On units, `x⁻¹ = x¹⁷` (`φ(27) = 18`). -/
def U27 : Finset (ZMod 27) := {1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 23, 25, 26}

lemma isUnit_iff_mem_U27 (x : ZMod 27) : IsUnit x ↔ x ∈ U27 := by
  constructor
  · intro h
    by_contra hx
    have h9 : x * 9 = 0 := by revert x; decide
    have := h.mul_right_eq_zero.mp h9
    exact absurd this (by decide)
  · intro hx
    exact IsUnit.of_mul_eq_one (x ^ 17) (by revert x; decide)

lemma units_inv_27 (x : (ZMod 27)ˣ) : ((x⁻¹ : (ZMod 27)ˣ) : ZMod 27) = (x : ZMod 27) ^ 17 := by
  apply Units.inv_eq_of_mul_eq_one_right
  have hx := (isUnit_iff_mem_U27 _).mp x.isUnit
  generalize (x : ZMod 27) = y at hx ⊢
  revert y; decide

lemma sum_units_27 {M : Type*} [AddCommMonoid M] (g : ZMod 27 → M) :
    ∑ x : (ZMod 27)ˣ, g x = ∑ x ∈ U27, g x := by
  classical
  rw [← sum_dite_isUnit (fun y : (ZMod 27)ˣ => g y), ← Finset.sum_filter_add_sum_filter_not univ
    (fun x => x ∈ U27)]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Finset.sum_eq_zero (s := filter (fun x => x ∉ U27) univ) (fun x hx => by
    rw [dif_neg (by rw [isUnit_iff_mem_U27]; exact (Finset.mem_filter.mp hx).2)]), add_zero]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [dif_pos ((isUnit_iff_mem_U27 x).mpr hx), IsUnit.unit_spec]

def phase27 (v : ZMod 27) (p : ZMod 27 × ZMod 27) : ZMod 27 :=
  v ^ 2 * p.1 ^ 3 * p.2 + 1 * p.2 ^ 17

def coeff27 (v k : ZMod 27) : ℤ := (#{p ∈ U27 ×ˢ U27 | phase27 v p = k} : ℤ)

lemma coeff27_periodic : ∀ v ∈ U27, ∀ k : ZMod 27, coeff27 v (k + 9) = coeff27 v k := by
  decide +kernel

/-- **`B(27; ·) = 0`** for `j = 3` and every primitive `ψ`. -/
theorem Bsum_twentyseven (ψ : AddChar (ZMod 27) R) (hψ : ψ.IsPrimitive) (u : (ZMod 27)ˣ) :
    Bsum ψ 3 (u : ZMod 27) = 0 := by
  have hu : (u : ZMod 27) ∈ U27 := (isUnit_iff_mem_U27 _).mp u.isUnit
  unfold Bsum kloost
  simp_rw [units_inv_27]
  rw [sum_units_27 (fun b => ∑ x : (ZMod 27)ˣ,
    ψ ((u : ZMod 27) ^ 2 * b ^ 3 * x + 1 * (x : ZMod 27) ^ 17))]
  rw [Finset.sum_congr rfl fun b _ =>
    sum_units_27 (fun x => ψ ((u : ZMod 27) ^ 2 * b ^ 3 * x + 1 * x ^ 17))]
  generalize (u : ZMod 27) = v at hu ⊢
  rw [← Finset.sum_product' (f := fun b x => ψ (v ^ 2 * b ^ 3 * x + 1 * x ^ 17))]
  have hL : ∑ p ∈ U27 ×ˢ U27, ψ (v ^ 2 * p.1 ^ 3 * p.2 + 1 * p.2 ^ 17) =
      ∑ k : ZMod 27, coeff27 v k • ψ k := by
    rw [← Finset.sum_fiberwise (U27 ×ˢ U27) (phase27 v)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => ψ k) (fun p hp => by
      rw [(Finset.mem_filter.mp hp).2.symm]; rfl), Finset.sum_const, coeff27, natCast_zsmul]
  rw [hL]
  exact sum_periodic_eq_zero27 ψ hψ (coeff27 v) (coeff27_periodic v hu)

end CubeMurmurations
