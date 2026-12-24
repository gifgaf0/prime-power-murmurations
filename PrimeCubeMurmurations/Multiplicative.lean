import PrimeCubeMurmurations.Local

/-!
# Twisted multiplicativity (Theorem C, second part)

For coprime `c₁, c₂` let `e : ZMod (c₁c₂) ≃+* ZMod c₁ × ZMod c₂` be the Chinese remainder
isomorphism, and for a character `ψ` of `ZMod (c₁c₂)` let `ψ₁ y = ψ(e⁻¹(y, 0))`,
`ψ₂ z = ψ(e⁻¹(0, z))`. Then

* `kloost_mul`: `S_ψ(m, n; c₁c₂) = S_{ψ₁}(m₁, n₁; c₁) S_{ψ₂}(m₂, n₂; c₂)`;
* `Bsum_mul`:   `φ(c₁c₂)B_ψ(c₁c₂; u) = φ(c₁)B_{ψ₁}(c₁; u₁) · φ(c₂)B_{ψ₂}(c₂; u₂)`;
* `Rsum_mul`:   `R_{c₁c₂}(t) = R_{c₁}(t₁) R_{c₂}(t₂)` for `R_c(t) = Σ_u φ(c)B(c;u) ψ(ut)`;
* `Bsum_mulShift`: `B_{ψ(a·)}(c; u) = B_ψ(c; au)` for a unit `a`.

For `ψ(x) = e(x/c₁c₂)` one has `ψ₁ = e(·/c₁)` shifted by `c̄₂` (since `e⁻¹(y, 0) = c₂ (y c̄₂)`),
so `Bsum_mul` and `Bsum_mulShift` together give the paper's form
`B(c₁c₂; u) = B(c₁; u c̄₂) B(c₂; u c̄₁)`.
-/

open Finset

namespace CubeMurmurations

variable {R : Type*} [CommRing R]

section CRT

variable {c₁ c₂ : ℕ} (h : Nat.Coprime c₁ c₂)

/-- The Chinese remainder isomorphism. -/
abbrev crt : ZMod (c₁ * c₂) ≃+* ZMod c₁ × ZMod c₂ := ZMod.chineseRemainder h

/-- The induced character on the first factor. -/
def ψ₁ (ψ : AddChar (ZMod (c₁ * c₂)) R) : AddChar (ZMod c₁) R :=
  ψ.compAddMonoidHom ((crt h).symm.toAddMonoidHom.comp (AddMonoidHom.inl _ _))

/-- The induced character on the second factor. -/
def ψ₂ (ψ : AddChar (ZMod (c₁ * c₂)) R) : AddChar (ZMod c₂) R :=
  ψ.compAddMonoidHom ((crt h).symm.toAddMonoidHom.comp (AddMonoidHom.inr _ _))

lemma ψ_split (ψ : AddChar (ZMod (c₁ * c₂)) R) (x : ZMod (c₁ * c₂)) :
    ψ x = ψ₁ h ψ (crt h x).1 * ψ₂ h ψ (crt h x).2 := by
  unfold ψ₁ ψ₂
  simp only [AddChar.compAddMonoidHom_apply, AddMonoidHom.coe_comp, Function.comp_apply,
    AddMonoidHom.inl_apply, AddMonoidHom.inr_apply]
  rw [← AddChar.map_add_eq_mul, ← map_add, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta]
  exact congrArg ψ ((crt h).symm_apply_apply x).symm

/-- Units of `ZMod (c₁c₂)` as pairs of units. -/
def unitsCRT : (ZMod (c₁ * c₂))ˣ ≃* (ZMod c₁)ˣ × (ZMod c₂)ˣ :=
  (Units.mapEquiv (crt h).toMulEquiv).trans MulEquiv.prodUnits

@[simp] lemma unitsCRT_fst (x : (ZMod (c₁ * c₂))ˣ) :
    ((unitsCRT h x).1 : ZMod c₁) = (crt h x).1 := rfl

@[simp] lemma unitsCRT_snd (x : (ZMod (c₁ * c₂))ˣ) :
    ((unitsCRT h x).2 : ZMod c₂) = (crt h x).2 := rfl

lemma crt_inv_fst (x : (ZMod (c₁ * c₂))ˣ) :
    (crt h ((x⁻¹ : (ZMod (c₁ * c₂))ˣ) : ZMod (c₁ * c₂))).1 =
      (((unitsCRT h x).1)⁻¹ : (ZMod c₁)ˣ) := by
  rw [← unitsCRT_fst, map_inv, Prod.fst_inv]

lemma crt_inv_snd (x : (ZMod (c₁ * c₂))ˣ) :
    (crt h ((x⁻¹ : (ZMod (c₁ * c₂))ˣ) : ZMod (c₁ * c₂))).2 =
      (((unitsCRT h x).2)⁻¹ : (ZMod c₂)ˣ) := by
  rw [← unitsCRT_snd, map_inv, Prod.snd_inv]

variable [NeZero c₁] [NeZero c₂]

/-- Sums over units of `ZMod (c₁c₂)` split as double sums. -/
lemma sum_units_crt {M : Type*} [AddCommMonoid M] (f : (ZMod c₁)ˣ × (ZMod c₂)ˣ → M) :
    ∑ x : (ZMod (c₁ * c₂))ˣ, f (unitsCRT h x) = ∑ p : (ZMod c₁)ˣ × (ZMod c₂)ˣ, f p :=
  Fintype.sum_equiv (unitsCRT h).toEquiv _ _ (fun _ => rfl)

/-- **Twisted multiplicativity of Kloosterman sums**, in the CRT form. -/
theorem kloost_mul (ψ : AddChar (ZMod (c₁ * c₂)) R) (m n : ZMod (c₁ * c₂)) :
    kloost ψ m n = kloost (ψ₁ h ψ) (crt h m).1 (crt h n).1 *
      kloost (ψ₂ h ψ) (crt h m).2 (crt h n).2 := by
  unfold kloost
  rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
  rw [← sum_units_crt h (fun p => ψ₁ h ψ ((crt h m).1 * p.1 + (crt h n).1 *
      ((p.1⁻¹ : (ZMod c₁)ˣ) : ZMod c₁)) * ψ₂ h ψ ((crt h m).2 * p.2 + (crt h n).2 *
      ((p.2⁻¹ : (ZMod c₂)ˣ) : ZMod c₂)))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ψ_split h ψ]
  simp only [map_add, map_mul, Prod.fst_add, Prod.snd_add, Prod.fst_mul, Prod.snd_mul,
    crt_inv_fst, crt_inv_snd, unitsCRT_fst, unitsCRT_snd]

/-- **Multiplicativity of the twisted averages.** -/
theorem Bsum_mul (ψ : AddChar (ZMod (c₁ * c₂)) R) (j : ℕ) (u : ZMod (c₁ * c₂)) :
    Bsum ψ j u = Bsum (ψ₁ h ψ) j (crt h u).1 * Bsum (ψ₂ h ψ) j (crt h u).2 := by
  unfold Bsum
  rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
  rw [← sum_units_crt h (fun p => kloost (ψ₁ h ψ) ((crt h u).1 ^ 2 * (p.1 : ZMod c₁) ^ j) 1 *
      kloost (ψ₂ h ψ) ((crt h u).2 ^ 2 * (p.2 : ZMod c₂) ^ j) 1)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [kloost_mul h]
  simp only [map_mul, map_pow, map_one, Prod.fst_mul, Prod.snd_mul, Prod.pow_fst,
    Prod.pow_snd, Prod.fst_one, Prod.snd_one, unitsCRT_fst, unitsCRT_snd]

/-- `R_c(t) = Σ_{u unit} φ(c) B(c; u) ψ(ut)`. -/
def Rsum {c : ℕ} [NeZero c] (ψ : AddChar (ZMod c) R) (j : ℕ) (t : ZMod c) : R :=
  ∑ u : (ZMod c)ˣ, Bsum ψ j u * ψ (u * t)

/-- **Multiplicativity of `R_c`** (hence of `W(c, t) = G̃(c) R_c(t)`). -/
theorem Rsum_mul (ψ : AddChar (ZMod (c₁ * c₂)) R) (j : ℕ) (t : ZMod (c₁ * c₂)) :
    Rsum ψ j t = Rsum (ψ₁ h ψ) j (crt h t).1 * Rsum (ψ₂ h ψ) j (crt h t).2 := by
  unfold Rsum
  rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
  rw [← sum_units_crt h (fun p => Bsum (ψ₁ h ψ) j (p.1 : ZMod c₁) * ψ₁ h ψ (p.1 * (crt h t).1) *
      (Bsum (ψ₂ h ψ) j (p.2 : ZMod c₂) * ψ₂ h ψ (p.2 * (crt h t).2)))]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Bsum_mul h, ψ_split h ψ]
  simp only [map_mul, Prod.fst_mul, Prod.snd_mul, unitsCRT_fst, unitsCRT_snd]
  ring

end CRT

/-- Rescaling the character: `B_{ψ(a·)}(c; u) = B_ψ(c; au)` for a unit `a`. -/
theorem Bsum_mulShift {c : ℕ} [NeZero c] (ψ : AddChar (ZMod c) R) (a : (ZMod c)ˣ) (j : ℕ) (u : ZMod c) :
    Bsum (ψ.mulShift a) j u = Bsum ψ j (a * u) := by
  unfold Bsum
  refine Finset.sum_congr rfl fun b _ => ?_
  have : kloost (ψ.mulShift a) (u ^ 2 * (b : ZMod c) ^ j) 1 =
      kloost ψ (a * (u ^ 2 * (b : ZMod c) ^ j)) a := by
    unfold kloost
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [AddChar.mulShift_apply]
    congr 1
    ring
  rw [this, kloost_swap, kloost_unit_left]
  congr 1
  ring

end CubeMurmurations
