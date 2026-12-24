import PrimeCubeMurmurations.Local
import PrimeCubeMurmurations.ImportsC
import Mathlib.NumberTheory.MulChar.Lemmas

/-!
# Proposition 5: the twist is genuine

Let `ℓ` be a prime, `ψ` a primitive additive character of `F = ZMod ℓ` with values in `ℂ`.

* `Bsum_two_mod_three`: if `3 ∤ ℓ − 1`, then `Σ_{b unit} S(u²b³, 1; ℓ) = 1` for every unit `u`,
  i.e. `B(ℓ; u) = 1/(ℓ − 1)`.
* `Bsum_gauss`: if `χ` is a multiplicative character of order `3`, then
  `Σ_{b unit} S(u²b³, 1; ℓ) = 1 + χ(u) g(χ)² + χ(u)² g(χ²)²`, the Gauss-sum formula
  (`χ(u)² = χ̄(u)`, `χ² = χ̄`); with `ψ = e(·/ℓ)`, `g(χ̄)² = conj (g(χ)²)`, and this is
  `B(ℓ; u) = (1 + 2 Re(χ(u) g(χ)²))/(ℓ − 1)`.
* `Bsum_not_const`: under the same hypotheses `B(ℓ; ·)` is not constant.

The proof of non-constancy is not the paper's (cubic twists of the CM curve); it uses only that
`g(χ) ≠ 0`: if the three values `1 + ωᵏX + ω²ᵏY` agree then `X(1 − ω)³ = 0`.
-/

open Finset

namespace CubeMurmurations

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {l : ℕ} [hl : Fact l.Prime]

lemma sum_units_eq_sub (f : ZMod l → ℂ) : ∑ x : (ZMod l)ˣ, f x = ∑ x : ZMod l, f x - f 0 := by
  rw [← Finset.sum_erase_add _ _ (mem_univ (0 : ZMod l)), add_sub_cancel_right]
  refine Finset.sum_nbij' (fun u => (u : ZMod l))
    (fun x => if h : x = 0 then 1 else Units.mk0 x h) ?_ ?_ ?_ ?_ ?_
  · intro u _; simp [u.ne_zero]
  · intro x _; simp
  · intro u _; simp [u.ne_zero]
  · intro x hx
    simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true] at hx
    simp [hx]
  · intro u _; rfl

lemma sum_units_psi (ψ : AddChar (ZMod l) ℂ) (hψ : ψ.IsPrimitive) (c : ZMod l) (hc : c ≠ 0) :
    ∑ y : (ZMod l)ˣ, ψ (c * y) = -1 := by
  rw [sum_units_eq_sub (fun y => ψ ((c : ZMod l) * y))]
  simp only [mul_zero, AddChar.map_zero_eq_one]
  simp_rw [mul_comm c]
  rw [AddChar.sum_mulShift c hψ, if_neg hc]
  ring

lemma sum_units_chi (χ : MulChar (ZMod l) ℂ) (f : ZMod l → ℂ) :
    ∑ y : (ZMod l)ˣ, χ y * f y = ∑ y : ZMod l, χ y * f y := by
  rw [sum_units_eq_sub (fun y => χ y * f y), MulChar.map_zero, zero_mul, sub_zero]

lemma chi_cube (χ : MulChar (ZMod l) ℂ) (hχ : orderOf χ = 3) (y : (ZMod l)ˣ) :
    χ y ^ 3 = 1 := by
  have h := pow_orderOf_eq_one χ
  rw [hχ] at h
  have := congrArg (fun φ : MulChar (ZMod l) ℂ => φ y) h
  simp only [MulChar.pow_apply' χ (by norm_num : (3 : ℕ) ≠ 0), MulChar.one_apply_coe] at this
  exact this

lemma chi_inv (χ : MulChar (ZMod l) ℂ) (hχ : orderOf χ = 3) (y : (ZMod l)ˣ) :
    χ ((y⁻¹ : (ZMod l)ˣ) : ZMod l) = χ y ^ 2 := by
  have h1 : χ (y : ZMod l) * χ ((y⁻¹ : (ZMod l)ˣ) : ZMod l) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  linear_combination (χ y ^ 2) * h1 - (χ ((y⁻¹ : (ZMod l)ˣ) : ZMod l)) * chi_cube χ hχ y

lemma chi_sq_ne_one (χ : MulChar (ZMod l) ℂ) (hχ : orderOf χ = 3) : χ ^ 2 ≠ 1 :=
  pow_ne_one_of_lt_orderOf (by norm_num) (by omega)

lemma chi_ne_one (χ : MulChar (ZMod l) ℂ) (hχ : orderOf χ = 3) : χ ≠ 1 := by
  intro h; rw [h, orderOf_one] at hχ; norm_num at hχ

/-- The number of cube roots of a unit `y` is `1 + χ(y) + χ(y)²`. -/
lemma card_cube_roots (h3 : 3 ∣ l - 1) (χ : MulChar (ZMod l) ℂ) (hχ : orderOf χ = 3)
    (y : (ZMod l)ˣ) : (#{b : (ZMod l)ˣ | b ^ 3 = y} : ℂ) = 1 + χ y + χ y ^ 2 := by
  classical
  -- a primitive cube root of unity in `F`
  have hcard : 3 ∣ Fintype.card (ZMod l)ˣ := by rw [ZMod.card_units]; exact h3
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card 3 hcard
  have hζ : IsPrimitiveRoot ((g : (ZMod l)ˣ) : ZMod l) 3 :=
    IsPrimitiveRoot.coe_units_iff.mpr (hg ▸ IsPrimitiveRoot.orderOf g)
  -- N y = 3 or 0 according as y is a cube
  have hN : ∀ y : (ZMod l)ˣ, #{b : (ZMod l)ˣ | b ^ 3 = y} =
      if ∃ b : (ZMod l)ˣ, b ^ 3 = y then 3 else 0 := by
    intro y
    have e1 : #{b : (ZMod l)ˣ | b ^ 3 = y} = #{a : ZMod l | a ^ 3 = (y : ZMod l)} := by
      refine Finset.card_nbij' (fun b => (b : ZMod l))
        (fun a => if h : a = 0 then 1 else Units.mk0 a h) ?_ ?_ ?_ ?_
      · intro b hb
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hb ⊢
        rw [← Units.val_pow_eq_pow_val, hb]
      · intro a ha
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
        have ha0 : a ≠ 0 := by
          intro h0; rw [h0, zero_pow (by norm_num)] at ha; exact y.ne_zero ha.symm
        rw [dif_neg ha0]
        ext; simp [ha]
      · intro b _; simp [b.ne_zero]
      · intro a ha
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha
        have ha0 : a ≠ 0 := by
          intro h0; rw [h0, zero_pow (by norm_num)] at ha; exact y.ne_zero ha.symm
        simp [ha0]
    have e2 : #{a : ZMod l | a ^ 3 = (y : ZMod l)} =
        Multiset.card (Polynomial.nthRoots 3 (y : ZMod l)) := by
      rw [← Multiset.toFinset_card_of_nodup (hζ.nthRoots_nodup y.ne_zero)]
      congr 1
      ext a
      simp [Polynomial.mem_nthRoots (by norm_num : 0 < 3)]
    rw [e1, e2, hζ.card_nthRoots]
    congr 1
    apply propext
    constructor
    · rintro ⟨a, ha⟩
      have ha0 : a ≠ 0 := by
        intro h0; rw [h0, zero_pow (by norm_num)] at ha; exact y.ne_zero ha.symm
      exact ⟨Units.mk0 a ha0, by ext; simp [ha]⟩
    · rintro ⟨b, hb⟩
      exact ⟨b, by rw [← Units.val_pow_eq_pow_val, hb]⟩
  -- S y = 3 or 0 according as χ y = 1
  have hS : ∀ y : (ZMod l)ˣ, (1 + χ y + χ y ^ 2 : ℂ) = ((if χ y = 1 then 3 else 0 : ℕ) : ℂ) := by
    intro y
    split_ifs with h
    · rw [h]; norm_num
    · have h3' := chi_cube χ hχ y
      have : (χ y - 1) * (1 + χ y + χ y ^ 2) = 0 := by linear_combination h3'
      rw [Nat.cast_zero]
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h)
  have hle : ∀ y ∈ (univ : Finset (ZMod l)ˣ), #{b : (ZMod l)ˣ | b ^ 3 = y} ≤
      (if χ y = 1 then 3 else 0) := by
    intro y _
    rw [hN y]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      obtain ⟨b, rfl⟩ := h1
      apply h2
      rw [Units.val_pow_eq_pow_val, map_pow, chi_cube χ hχ b]
    · exact Nat.zero_le _
    · exact le_rfl
  have hsumN : ∑ y : (ZMod l)ˣ, #{b : (ZMod l)ˣ | b ^ 3 = y} = Fintype.card (ZMod l)ˣ := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := fun b => b ^ 3)
      (fun _ _ => mem_univ _)]
  have hsumS : ∑ y : (ZMod l)ˣ, (if χ y = 1 then 3 else 0 : ℕ) = Fintype.card (ZMod l)ˣ := by
    apply Nat.cast_injective (R := ℂ)
    rw [Nat.cast_sum, Finset.sum_congr rfl (fun y _ => (hS y).symm)]
    simp only [Finset.sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
    have h1 : ∑ y : (ZMod l)ˣ, χ y = 0 := by
      have e := sum_units_chi χ (fun _ => (1 : ℂ))
      simp only [mul_one] at e
      rw [e]
      exact χ.sum_eq_zero_of_ne_one (chi_ne_one χ hχ)
    have h2 : ∑ y : (ZMod l)ˣ, χ y ^ 2 = 0 := by
      have e := sum_units_chi (χ ^ 2) (fun _ => (1 : ℂ))
      simp only [mul_one, MulChar.pow_apply' χ (by norm_num : (2 : ℕ) ≠ 0)] at e
      rw [e]
      have := (χ ^ 2).sum_eq_zero_of_ne_one (chi_sq_ne_one χ hχ)
      simpa only [MulChar.pow_apply' χ (by norm_num : (2 : ℕ) ≠ 0)] using this
    rw [h1, h2]
    ring
  have heq := (Finset.sum_eq_sum_iff_of_le hle).mp (hsumN.trans hsumS.symm) y (mem_univ _)
  rw [heq, hS y]

/-- The inner sum `Σ_{b unit} ψ(c b³) = −1 + χ(c)² g(χ) + χ(c) g(χ²)`. -/
lemma inner_cube_sum (h3 : 3 ∣ l - 1) (χ : MulChar (ZMod l) ℂ) (hχ : orderOf χ = 3)
    (ψ : AddChar (ZMod l) ℂ) (hψ : ψ.IsPrimitive) (c : (ZMod l)ˣ) :
    ∑ b : (ZMod l)ˣ, ψ (c * (b : ZMod l) ^ 3) =
      -1 + χ c ^ 2 * gaussSum χ ψ + χ c * gaussSum (χ ^ 2) ψ := by
  classical
  have hfib : ∑ b : (ZMod l)ˣ, ψ (c * (b : ZMod l) ^ 3) =
      ∑ y : (ZMod l)ˣ, (#{b : (ZMod l)ˣ | b ^ 3 = y} : ℂ) * ψ (c * y) := by
    rw [← Finset.sum_fiberwise univ (fun b : (ZMod l)ˣ => b ^ 3)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => ψ (c * y)) (fun b hb => by
      rw [← (mem_filter.mp hb).2, Units.val_pow_eq_pow_val]), sum_const, nsmul_eq_mul]
  rw [hfib]
  simp_rw [card_cube_roots h3 χ hχ, add_mul, Finset.sum_add_distrib, one_mul]
  rw [sum_units_psi ψ hψ c c.ne_zero]
  have hg1 : ∑ y : (ZMod l)ˣ, χ y * ψ (c * y) = χ c ^ 2 * gaussSum χ ψ := by
    rw [sum_units_chi χ (fun y => ψ ((c : ZMod l) * y))]
    have := gaussSum_mulShift_eq χ ψ c
    unfold gaussSum at this
    simp only [AddChar.mulShift_apply] at this
    rw [this, MulChar.inv_apply', ← Units.val_inv_eq_inv_val, chi_inv χ hχ c]
    unfold gaussSum
    rfl
  have hg2 : ∑ y : (ZMod l)ˣ, χ y ^ 2 * ψ (c * y) = χ c * gaussSum (χ ^ 2) ψ := by
    have hp : ∀ y : ZMod l, χ y ^ 2 = (χ ^ 2) y := fun y =>
      (MulChar.pow_apply' χ (by norm_num : (2 : ℕ) ≠ 0) y).symm
    simp_rw [hp]
    rw [sum_units_chi (χ ^ 2) (fun y => ψ ((c : ZMod l) * y))]
    have := gaussSum_mulShift_eq (χ ^ 2) ψ c
    unfold gaussSum at this
    simp only [AddChar.mulShift_apply] at this
    have hinv2 : (χ ^ 2)⁻¹ (c : ZMod l) = χ c := by
      rw [MulChar.inv_apply', ← Units.val_inv_eq_inv_val, ← hp, chi_inv χ hχ c]
      linear_combination (χ c) * chi_cube χ hχ c
    rw [this, hinv2]
    unfold gaussSum
    rfl
  rw [hg1, hg2]

/-- **Proposition 5, `ℓ ≡ 1 (mod 3)`**: the Gauss-sum formula for the twisted average. -/
theorem Bsum_gauss (h3 : 3 ∣ l - 1) (χ : MulChar (ZMod l) ℂ) (hχ : orderOf χ = 3)
    (ψ : AddChar (ZMod l) ℂ) (hψ : ψ.IsPrimitive) (u : (ZMod l)ˣ) :
    Bsum ψ 3 u = 1 + χ u * gaussSum χ ψ ^ 2 + χ u ^ 2 * gaussSum (χ ^ 2) ψ ^ 2 := by
  unfold Bsum kloost
  rw [Finset.sum_comm]
  simp_rw [AddChar.map_add_eq_mul, one_mul]
  have e : ∀ x : (ZMod l)ˣ, ∑ b : (ZMod l)ˣ,
      ψ ((u : ZMod l) ^ 2 * (b : ZMod l) ^ 3 * (x : ZMod l)) * ψ ((x⁻¹ : (ZMod l)ˣ) : ZMod l) =
      ψ ((x⁻¹ : (ZMod l)ˣ) : ZMod l) * (-1 + χ ((u ^ 2 * x : (ZMod l)ˣ) : ZMod l) ^ 2 *
        gaussSum χ ψ + χ ((u ^ 2 * x : (ZMod l)ˣ) : ZMod l) * gaussSum (χ ^ 2) ψ) := by
    intro x
    rw [← inner_cube_sum h3 χ hχ ψ hψ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_comm]
    congr 2
    push_cast
    ring
  simp_rw [e]
  have hc : ∀ x : (ZMod l)ˣ, χ ((u ^ 2 * x : (ZMod l)ˣ) : ZMod l) = χ u ^ 2 * χ x := by
    intro x; push_cast; rw [map_mul, map_pow]
  simp_rw [hc, mul_add, Finset.sum_add_distrib]
  have s0 : ∑ x : (ZMod l)ˣ, ψ ((x⁻¹ : (ZMod l)ˣ) : ZMod l) = -1 := by
    rw [Fintype.sum_equiv (Equiv.inv (ZMod l)ˣ) _ (fun x => ψ (1 * (x : ZMod l))) (fun x => by simp only [Equiv.inv_apply, one_mul])]
    exact sum_units_psi ψ hψ 1 one_ne_zero
  have s1 : ∑ x : (ZMod l)ˣ, ψ ((x⁻¹ : (ZMod l)ˣ) : ZMod l) * ((χ u ^ 2 * χ x) ^ 2 *
      gaussSum χ ψ) = χ u * gaussSum χ ψ ^ 2 := by
    have : ∀ x : (ZMod l)ˣ, ψ ((x⁻¹ : (ZMod l)ˣ) : ZMod l) * ((χ u ^ 2 * χ x) ^ 2 *
        gaussSum χ ψ) = (χ u * gaussSum χ ψ) *
          (χ ((x⁻¹ : (ZMod l)ˣ) : ZMod l) * ψ ((x⁻¹ : (ZMod l)ˣ) : ZMod l)) := by
      intro x
      rw [chi_inv χ hχ x]
      have hu := chi_cube χ hχ u
      have hx := chi_cube χ hχ x
      linear_combination (ψ ((x⁻¹ : (ZMod l)ˣ) : ZMod l) * gaussSum χ ψ * χ x ^ 2 * χ u) * hu
    simp_rw [this]
    rw [← Finset.mul_sum, Fintype.sum_equiv (Equiv.inv (ZMod l)ˣ)
      (fun x => χ ((x⁻¹ : (ZMod l)ˣ) : ZMod l) * ψ ((x⁻¹ : (ZMod l)ˣ) : ZMod l))
      (fun x => χ x * ψ x) (fun x => rfl), sum_units_chi χ (fun y => ψ y)]
    unfold gaussSum
    ring
  have s2 : ∑ x : (ZMod l)ˣ, ψ ((x⁻¹ : (ZMod l)ˣ) : ZMod l) * (χ u ^ 2 * χ x *
      gaussSum (χ ^ 2) ψ) = χ u ^ 2 * gaussSum (χ ^ 2) ψ ^ 2 := by
    have hp : ∀ y : ZMod l, χ y ^ 2 = (χ ^ 2) y := fun y =>
      (MulChar.pow_apply' χ (by norm_num : (2 : ℕ) ≠ 0) y).symm
    have : ∀ x : (ZMod l)ˣ, ψ ((x⁻¹ : (ZMod l)ˣ) : ZMod l) * (χ u ^ 2 * χ x *
        gaussSum (χ ^ 2) ψ) = (χ u ^ 2 * gaussSum (χ ^ 2) ψ) *
          ((χ ^ 2) ((x⁻¹ : (ZMod l)ˣ) : ZMod l) * ψ ((x⁻¹ : (ZMod l)ˣ) : ZMod l)) := by
      intro x
      rw [← hp, chi_inv χ hχ x]
      have hx := chi_cube χ hχ x
      linear_combination -(ψ ((x⁻¹ : (ZMod l)ˣ) : ZMod l) * gaussSum (χ ^ 2) ψ * χ u ^ 2 *
        χ x) * hx
    simp_rw [this]
    rw [← Finset.mul_sum, Fintype.sum_equiv (Equiv.inv (ZMod l)ˣ)
      (fun x => (χ ^ 2) ((x⁻¹ : (ZMod l)ˣ) : ZMod l) * ψ ((x⁻¹ : (ZMod l)ˣ) : ZMod l))
      (fun x => (χ ^ 2) x * ψ x) (fun x => rfl), sum_units_chi (χ ^ 2) (fun y => ψ y)]
    unfold gaussSum
    ring
  rw [s1, s2]
  simp only [mul_neg, mul_one, Finset.sum_neg_distrib, s0]
  ring

/-- **Proposition 5, `ℓ ≢ 1 (mod 3)`**: every unit is a cube and `B(ℓ; u) = 1/(ℓ − 1)`. -/
theorem Bsum_two_mod_three (h3 : ¬ 3 ∣ l - 1) (ψ : AddChar (ZMod l) ℂ) (hψ : ψ.IsPrimitive)
    (u : (ZMod l)ˣ) : Bsum ψ 3 u = 1 := by
  have hinj : Function.Injective (fun b : (ZMod l)ˣ => b ^ 3) := by
    intro a b hab
    simp only at hab
    have h1 : (a * b⁻¹) ^ 3 = 1 := by rw [mul_pow, hab, inv_pow, mul_inv_cancel]
    have hd1 : orderOf (a * b⁻¹) ∣ 3 := orderOf_dvd_of_pow_eq_one h1
    have hd2 : orderOf (a * b⁻¹) ∣ l - 1 := by
      rw [← ZMod.card_units]; exact orderOf_dvd_card
    have : orderOf (a * b⁻¹) = 1 := by
      rcases (Nat.dvd_prime Nat.prime_three).mp hd1 with h | h
      · exact h
      · exact absurd (h ▸ hd2) h3
    rw [orderOf_eq_one_iff, mul_inv_eq_one] at this
    exact this
  have hbij : Function.Bijective (fun b : (ZMod l)ˣ => b ^ 3) :=
    Finite.injective_iff_bijective.mp hinj
  have inner : ∀ c : (ZMod l)ˣ, ∑ b : (ZMod l)ˣ, ψ (c * (b : ZMod l) ^ 3) = -1 := by
    intro c
    rw [← sum_units_psi ψ hψ c c.ne_zero]
    exact Fintype.sum_bijective _ hbij _ _ (fun b => by rw [Units.val_pow_eq_pow_val])
  unfold Bsum kloost
  rw [Finset.sum_comm]
  simp_rw [AddChar.map_add_eq_mul, one_mul]
  have e : ∀ x : (ZMod l)ˣ, ∑ b : (ZMod l)ˣ,
      ψ ((u : ZMod l) ^ 2 * (b : ZMod l) ^ 3 * (x : ZMod l)) * ψ ((x⁻¹ : (ZMod l)ˣ) : ZMod l) =
      -ψ ((x⁻¹ : (ZMod l)ˣ) : ZMod l) := by
    intro x
    rw [← Finset.sum_mul, show (-ψ ((x⁻¹ : (ZMod l)ˣ) : ZMod l)) =
      (-1) * ψ ((x⁻¹ : (ZMod l)ˣ) : ZMod l) by ring, ← inner (u ^ 2 * x)]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    push_cast
    ring
  simp_rw [e]
  rw [Finset.sum_neg_distrib, Fintype.sum_equiv (Equiv.inv (ZMod l)ˣ) _ (fun x => ψ (1 * (x : ZMod l)))
    (fun x => by simp only [Equiv.inv_apply, one_mul]), sum_units_psi ψ hψ 1 one_ne_zero, neg_neg]

/-- **Proposition 5, non-constancy**: for `ℓ ≡ 1 (mod 3)`, `B(ℓ; ·)` is not constant. -/
theorem Bsum_not_const (h3 : 3 ∣ l - 1) (χ : MulChar (ZMod l) ℂ) (hχ : orderOf χ = 3)
    (ψ : AddChar (ZMod l) ℂ) (hψ : ψ.IsPrimitive) :
    ∃ u v : (ZMod l)ˣ, Bsum ψ 3 u ≠ Bsum ψ 3 v := by
  obtain ⟨v, hv⟩ := MulChar.ne_one_iff.mp (chi_ne_one χ hχ)
  by_contra hall
  push Not at hall
  set X := gaussSum χ ψ ^ 2
  set Y := gaussSum (χ ^ 2) ψ ^ 2
  set ω := χ v with hω
  have hω3 : ω ^ 3 = 1 := chi_cube χ hχ v
  have hω1 : ω ≠ 1 := by simpa using hv
  have hωq : ω ^ 2 + ω + 1 = 0 := by
    have : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hω1)
  have e1 := hall 1 v
  have e2 := hall 1 (v ^ 2)
  rw [Bsum_gauss h3 χ hχ ψ hψ, Bsum_gauss h3 χ hχ ψ hψ] at e1 e2
  simp only [Units.val_one, map_one, one_pow, one_mul, Units.val_pow_eq_pow_val, map_pow] at e1 e2
  rw [← hω] at e1 e2
  have hX : X * (1 - ω) ^ 3 = 0 := by
    linear_combination (1 - ω) * e1 - (1 - ω ^ 2) * e2 - (1 - ω ^ 2) * Y * ω * hω3 +
      X * (ω - 1) ^ 2 * hωq
  have hX0 : X = 0 := by
    rcases mul_eq_zero.mp hX with h | h
    · exact h
    · have h1 := (pow_eq_zero_iff (n := 3) (by norm_num)).mp h
      exact absurd (by linear_combination -h1) hω1
  have hg : gaussSum χ ψ ≠ 0 := by
    intro h
    have := gaussSum_mul_gaussSum_eq_card (chi_ne_one χ hχ) hψ
    rw [h, zero_mul] at this
    have hl : (Fintype.card (ZMod l) : ℂ) ≠ 0 := by
      rw [ZMod.card]; exact_mod_cast hl.out.ne_zero
    exact hl this.symm
  exact hg (pow_eq_zero_iff (by norm_num) |>.mp hX0)

end CubeMurmurations
