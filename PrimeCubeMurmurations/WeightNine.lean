import PrimeCubeMurmurations.Local

set_option linter.deprecated false

/-!
# Proposition 4: the weight at 9

For `j = 3` and every unit `u mod 9`, `φ(9) B(9; u) = Σ_{b unit} S(u² b³, 1; 9) = 9 (ψ(2u) + ψ(−2u))`
for every primitive additive character `ψ` of `ZMod 9` with values in a domain. With
`ψ(x) = e(x/9)` this is `B(9; u) = 3 cos(4πu/9)`.

The proof is a finite computation: both sides are integer combinations of the values `ψ(k)`,
and their difference has coefficients that are `3`-periodic in `k`, which a primitive
character kills (`sum_periodic_eq_zero`).
-/

open Finset

namespace CubeMurmurations

variable {R : Type*} [CommRing R] [IsDomain R]

/-- A primitive character of `ZMod 9` kills every `3`-periodic integer combination. -/
lemma sum_periodic_eq_zero (ψ : AddChar (ZMod 9) R) (hψ : ψ.IsPrimitive) (f : ZMod 9 → ℤ)
    (hf : ∀ k, f (k + 3) = f k) : ∑ k : ZMod 9, f k • ψ k = 0 := by
  have h3 : ψ 3 ≠ 1 := by
    intro h
    apply hψ (show (3 : ZMod 9) ≠ 0 by decide)
    ext x
    rw [AddChar.mulShift_apply, AddChar.one_apply, ← ZMod.natCast_zmod_val x, ← nsmul_one,
      mul_smul_comm, mul_one, AddChar.map_nsmul_eq_pow, h, one_pow]
  have hshift : ∑ k : ZMod 9, f k • ψ k = ψ 3 * ∑ k : ZMod 9, f k • ψ k := by
    rw [Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.subRight 3) _ _ (fun k => ?_))
    have e1 := hf (k - 3)
    rw [sub_add_cancel] at e1
    rw [Equiv.subRight_apply, mul_smul_comm, ← AddChar.map_add_eq_mul, add_sub_cancel, e1]
  have : (1 - ψ 3) * ∑ k : ZMod 9, f k • ψ k = 0 := by
    rw [sub_mul, one_mul, ← hshift, sub_self]
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm h3))

/-- The units of `ZMod 9`, as an explicit finset. On units, `x⁻¹ = x⁵` (`φ(9) = 6`). -/
def U9 : Finset (ZMod 9) := {1, 2, 4, 5, 7, 8}

lemma isUnit_iff_mem_U9 (x : ZMod 9) : IsUnit x ↔ x ∈ U9 := by
  constructor
  · intro h
    by_contra hx
    have h3 : x * 3 = 0 := by revert x; decide
    have := h.mul_right_eq_zero.mp h3
    exact absurd this (by decide)
  · intro hx
    exact IsUnit.of_mul_eq_one (x ^ 5) (by revert x; decide)

lemma units_inv_nine (x : (ZMod 9)ˣ) : ((x⁻¹ : (ZMod 9)ˣ) : ZMod 9) = (x : ZMod 9) ^ 5 := by
  apply Units.inv_eq_of_mul_eq_one_right
  have hx := (isUnit_iff_mem_U9 _).mp x.isUnit
  generalize (x : ZMod 9) = y at hx ⊢
  revert y; decide

lemma sum_units_nine {M : Type*} [AddCommMonoid M] (g : ZMod 9 → M) :
    ∑ x : (ZMod 9)ˣ, g x = ∑ x ∈ U9, g x := by
  classical
  rw [← sum_dite_isUnit (fun y : (ZMod 9)ˣ => g y), ← Finset.sum_filter_add_sum_filter_not univ
    (fun x => x ∈ U9)]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Finset.sum_eq_zero (s := filter (fun x => x ∉ U9) univ) (fun x hx => by
    rw [dif_neg (by rw [isUnit_iff_mem_U9]; exact (Finset.mem_filter.mp hx).2)]), add_zero]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [dif_pos ((isUnit_iff_mem_U9 x).mpr hx), IsUnit.unit_spec]

/-- The phase `u² b³ x + x⁻¹` of the Kloosterman sums in `B(9; u)`. -/
def phase9 (v : ZMod 9) (p : ZMod 9 × ZMod 9) : ZMod 9 := v ^ 2 * p.1 ^ 3 * p.2 + 1 * p.2 ^ 5

/-- The integer coefficient of `ψ(k)` in `Σ_b S(v²b³,1;9) − 9ψ(2v) − 9ψ(−2v)`. -/
def coeff9 (v k : ZMod 9) : ℤ :=
  (#{p ∈ U9 ×ˢ U9 | phase9 v p = k} : ℤ) - (if k = 2 * v then 9 else 0) -
    (if k = -(2 * v) then 9 else 0)

/-- The finite computation: the coefficients are `3`-periodic. -/
lemma coeff9_periodic : ∀ v ∈ U9, ∀ k : ZMod 9, coeff9 v (k + 3) = coeff9 v k := by
  decide

/-- **Proposition 4.** For every primitive additive character `ψ` of `ZMod 9` with values in a
domain and every unit `u`, `Σ_{b unit} S(u² b³, 1; 9) = 9 (ψ(2u) + ψ(−2u))`;
for `ψ(x) = e(x/9)` this reads `B(9; u) = 3 cos(4πu/9)`. -/
theorem Bsum_nine (ψ : AddChar (ZMod 9) R) (hψ : ψ.IsPrimitive) (u : (ZMod 9)ˣ) :
    Bsum ψ 3 (u : ZMod 9) = 9 * (ψ (2 * u) + ψ (-(2 * u))) := by
  have hu : (u : ZMod 9) ∈ U9 := (isUnit_iff_mem_U9 _).mp u.isUnit
  unfold Bsum kloost
  simp_rw [units_inv_nine]
  rw [sum_units_nine (fun b => ∑ x : (ZMod 9)ˣ,
    ψ ((u : ZMod 9) ^ 2 * b ^ 3 * x + 1 * (x : ZMod 9) ^ 5))]
  rw [Finset.sum_congr rfl fun b _ =>
    sum_units_nine (fun x => ψ ((u : ZMod 9) ^ 2 * b ^ 3 * x + 1 * x ^ 5))]
  generalize (u : ZMod 9) = v at hu ⊢
  rw [← Finset.sum_product' (f := fun b x => ψ (v ^ 2 * b ^ 3 * x + 1 * x ^ 5))]
  have hL : ∑ p ∈ U9 ×ˢ U9, ψ (v ^ 2 * p.1 ^ 3 * p.2 + 1 * p.2 ^ 5) =
      ∑ k : ZMod 9, (#{p ∈ U9 ×ˢ U9 | phase9 v p = k} : ℤ) • ψ k := by
    rw [← Finset.sum_fiberwise (U9 ×ˢ U9) (phase9 v)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => ψ k) (fun p hp => by
      rw [(Finset.mem_filter.mp hp).2.symm]; rfl), Finset.sum_const, natCast_zsmul]
  have hR : (9 : R) * (ψ (2 * v) + ψ (-(2 * v))) =
      ∑ k : ZMod 9, ((if k = 2 * v then 9 else 0) + (if k = -(2 * v) then 9 else 0) : ℤ) • ψ k := by
    simp only [add_smul, ite_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    ring
  rw [hL, hR, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  simp_rw [← sub_smul]
  have := sum_periodic_eq_zero ψ hψ (coeff9 v) (coeff9_periodic v hu)
  unfold coeff9 at this
  simpa [sub_sub] using this

end CubeMurmurations
