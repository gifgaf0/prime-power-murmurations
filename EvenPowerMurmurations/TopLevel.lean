import EvenPowerMurmurations.ExactValues

/-!
# Odd top levels, first case: `B^{(j)}(ℓ²; ·) ≠ 0` whenever `ℓ ∣ j`

`ℓ` an odd prime, `ψ` a primitive additive character of `ZMod ℓ²`, `j = mℓ` (any `m`).

* `kloost_teich`: `S(u² c^ℓ, 1; ℓ²) = Σ_v [(c v²)^ℓ = 1] ψ(2u (v^ℓ)⁻¹)` for units `u, c` (the inner
  step of the archive's `Bsum_teich_aux`, for an arbitrary unit `c`).
* `Bsum_mul_l`: hence `Σ_b S(u² b^{mℓ}, 1; ℓ²) = Σ_b Σ_v [(b^m v²)^ℓ = 1] ψ(2u (v^ℓ)⁻¹)`.
* `sum_units_psi_l2`: `Σ_{u unit} ψ(a u) = 0` whenever `ℓ a ≠ 0` (average over `u ↦ u(1 + ℓy)`,
  as in `kloost_local`).
* `teich_sub_one`: for `w` in the Teichmüller group (`w^{ℓ−1} = 1`), `w ≠ 1 ⟹ ℓ·2(w − 1) ≠ 0`.
* `fourier_top`: `Σ_{u unit} Bsum(mℓ; u) ψ(−2u) = φ(ℓ²) · #{(b, v) : (b^m v²)^ℓ = 1, v^ℓ = 1}`.
  The pair `(1, 1)` is counted, so the right side is `≥ φ(ℓ²) > 0`.
* **`Bsum_top_l_ne_zero`**: `∃ u, B^{(mℓ)}(ℓ²; u) ≠ 0`.
* **`Bsum_l_sq_separate`**: if `ℓ ∤ j` and `ℓ ∣ j'`, then `B^{(j)}(ℓ²; ·) = 0 ≠ B^{(j')}(ℓ²; ·)`
  (with the archive's `Bsum_vanish_general`).

With `Bsum_vanish_general` (`B^{(j)}(ℓⁿ; ·) = 0` for `n ≥ v_ℓ(j) + 2`), this shows that for
`v_ℓ(j) = 1` the `ℓ`-part of the support of `ν_j` stops exactly at `ℓ²`. Higher valuations
(`n = v_ℓ(j) + 1 ≥ 3`) need the Kloosterman evaluation mod `ℓⁿ`, not in the archive.

The identity behind `fourier_top` was checked numerically for `ℓ = 3, 5, 7`, `m ∈ {1,2,3,4,6,10}`.

STATUS: compiled (Lean v4.36.0-rc1, Mathlib 64fa0ec); axioms `propext`, `Classical.choice`,
`Quot.sound`.
-/

open Finset CubeMurmurations OddMurmurations

namespace EvenMurmurations

set_option linter.unusedSectionVars false
set_option linter.deprecated false

section TopLevel

variable {l : ℕ} [hl : Fact l.Prime] [NeZero (l ^ 2)]

/-- `S(u² c^ℓ, 1; ℓ²)` on the localized locus, for any unit `c`. -/
lemma kloost_teich (ψ : AddChar (ZMod (l ^ 2)) ℂ) (hψ : ψ.IsPrimitive) (u c : (ZMod (l ^ 2))ˣ) :
    kloost ψ ((u : ZMod (l ^ 2)) ^ 2 * (c : ZMod (l ^ 2)) ^ l) 1 =
      ∑ v : (ZMod (l ^ 2))ˣ, if (c * v ^ 2) ^ l = 1 then
        ψ (2 * (u : ZMod (l ^ 2)) * (((v ^ l)⁻¹ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2))) else 0 := by
  rw [kloost_local ψ hψ]
  conv_lhs => rw [sum_mulLeft_reindex u⁻¹]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hc : (c * v ^ 2) ^ l = 1
  · simp only [if_pos hc]
    split_ifs with h1
    · rw [val_eq u c v hc]
    · exact absurd ((cond_iff u c v).mpr hc) h1
  · simp only [if_neg hc]
    split_ifs with h1
    · exact absurd ((cond_iff u c v).mp h1) hc
    · rfl

/-- `Σ_b S(u² b^{mℓ}, 1; ℓ²) = Σ_b Σ_v [(b^m v²)^ℓ = 1] ψ(2u (v^ℓ)⁻¹)`. -/
lemma Bsum_mul_l (ψ : AddChar (ZMod (l ^ 2)) ℂ) (hψ : ψ.IsPrimitive) (m : ℕ)
    (u : (ZMod (l ^ 2))ˣ) :
    Bsum ψ (m * l) (u : ZMod (l ^ 2)) =
      ∑ b : (ZMod (l ^ 2))ˣ, ∑ v : (ZMod (l ^ 2))ˣ, if (b ^ m * v ^ 2) ^ l = 1 then
        ψ (2 * (u : ZMod (l ^ 2)) * (((v ^ l)⁻¹ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2))) else 0 := by
  unfold Bsum
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← kloost_teich ψ hψ u (b ^ m), Units.val_pow_eq_pow_val, ← pow_mul]

/-- `Σ_{u unit} ψ(a u) = 0` whenever `ℓ a ≠ 0`. -/
lemma sum_units_psi_l2 (ψ : AddChar (ZMod (l ^ 2)) ℂ) (hψ : ψ.IsPrimitive) (a : ZMod (l ^ 2))
    (ha : (l : ZMod (l ^ 2)) * a ≠ 0) :
    ∑ u : (ZMod (l ^ 2))ˣ, ψ (a * (u : ZMod (l ^ 2))) = 0 := by
  set h : ZMod (l ^ 2) := (l : ZMod (l ^ 2)) with hh
  have hh2 : h * h = 0 := by rw [← pow_two]; exact l_sq_zero
  have hunit : ∀ y : ZMod (l ^ 2), IsUnit (1 + h * y) := by
    intro y
    refine IsUnit.of_mul_eq_one (1 - h * y) ?_
    linear_combination (-(y ^ 2)) * hh2
  have hshift : ∀ y : ZMod (l ^ 2), ∑ u : (ZMod (l ^ 2))ˣ, ψ (a * (u : ZMod (l ^ 2))) =
      ∑ u : (ZMod (l ^ 2))ˣ, ψ (a * (u : ZMod (l ^ 2))) * ψ (y * (h * (a * (u : ZMod (l ^ 2))))) := by
    intro y
    have e1 : ∑ u : (ZMod (l ^ 2))ˣ, ψ (a * (u : ZMod (l ^ 2))) =
        ∑ u : (ZMod (l ^ 2))ˣ, ψ (a * ((u * (hunit y).unit : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2))) :=
      (Fintype.sum_equiv (Equiv.mulRight (hunit y).unit) _ _ (fun u => rfl)).symm
    rw [e1]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← AddChar.map_add_eq_mul]
    congr 1
    rw [Units.val_mul, IsUnit.unit_spec]
    ring
  have hsum : (Fintype.card (ZMod (l ^ 2)) : ℂ) * ∑ u : (ZMod (l ^ 2))ˣ, ψ (a * (u : ZMod (l ^ 2))) =
      (Fintype.card (ZMod (l ^ 2)) : ℂ) * 0 := by
    rw [mul_zero, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
      Finset.sum_congr rfl (fun y _ => hshift y), Finset.sum_comm]
    refine Finset.sum_eq_zero fun u _ => ?_
    have hU := Units.mul_inv u
    have hnz : h * (a * (u : ZMod (l ^ 2))) ≠ 0 := by
      intro h0
      apply ha
      linear_combination ((u⁻¹ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2)) * h0 - (h * a) * hU
    rw [← Finset.mul_sum, AddChar.sum_mulShift _ hψ, if_neg hnz, Nat.cast_zero, mul_zero]
  have hc : (Fintype.card (ZMod (l ^ 2)) : ℂ) ≠ 0 := by
    rw [ZMod.card]; exact_mod_cast NeZero.ne (l ^ 2)
  exact mul_left_cancel₀ hc hsum

/-- A Teichmüller unit `w ≠ 1` satisfies `ℓ · 2(w − 1) ≠ 0`. -/
lemma teich_sub_one (hl2 : l ≠ 2) (w : (ZMod (l ^ 2))ˣ) (hw : w ^ (l - 1) = 1) (hne : w ≠ 1) :
    (l : ZMod (l ^ 2)) * (2 * ((w : ZMod (l ^ 2)) - 1)) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := two_mul_inv_l hl2
  have h1 : (l : ZMod (l ^ 2)) * ((w : ZMod (l ^ 2)) - 1) = 0 := by
    linear_combination k * h - ((l : ZMod (l ^ 2)) * ((w : ZMod (l ^ 2)) - 1)) * hk
  have h2 : (w : ZMod (l ^ 2)) ^ l = 1 := (l_mul_sub_one_iff _).mp h1
  apply hne
  ext
  rw [Units.val_one, ← h2, ← Units.val_pow_eq_pow_val, rl_eq w hw]

/-- **The `ψ(2u)`-coefficient of `Bsum(mℓ; ·)`**:
`Σ_u Bsum(mℓ; u) ψ(−2u) = Σ_b Σ_v [(b^m v²)^ℓ = 1 ∧ v^ℓ = 1] φ(ℓ²)`. -/
theorem fourier_top (hl2 : l ≠ 2) (ψ : AddChar (ZMod (l ^ 2)) ℂ) (hψ : ψ.IsPrimitive) (m : ℕ) :
    ∑ u : (ZMod (l ^ 2))ˣ, Bsum ψ (m * l) (u : ZMod (l ^ 2)) * ψ (-(2 * (u : ZMod (l ^ 2)))) =
      ∑ b : (ZMod (l ^ 2))ˣ, ∑ v : (ZMod (l ^ 2))ˣ,
        if (b ^ m * v ^ 2) ^ l = 1 ∧ v ^ l = 1 then (Fintype.card (ZMod (l ^ 2))ˣ : ℂ) else 0 := by
  simp_rw [Bsum_mul_l ψ hψ m, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hc : (b ^ m * v ^ 2) ^ l = 1
  · simp only [hc, true_and, ↓reduceIte]
    have e : ∀ u : (ZMod (l ^ 2))ˣ,
        ψ (2 * (u : ZMod (l ^ 2)) * (((v ^ l)⁻¹ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2))) *
          ψ (-(2 * (u : ZMod (l ^ 2)))) =
        ψ (2 * ((((v ^ l)⁻¹ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2)) - 1) * (u : ZMod (l ^ 2))) := by
      intro u
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp_rw [e]
    by_cases hv : v ^ l = 1
    · rw [if_pos hv]
      have hw1 : ((v ^ l)⁻¹ : (ZMod (l ^ 2))ˣ) = 1 := by rw [hv, inv_one]
      rw [hw1, Units.val_one, sub_self, mul_zero]
      simp only [zero_mul, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
    · rw [if_neg hv]
      apply sum_units_psi_l2 ψ hψ
      apply teich_sub_one hl2
      · rw [inv_pow, ← pow_mul, units_pow_totient, inv_one]
      · intro h
        exact hv (inv_eq_one.mp h)
  · simp only [hc, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]

/-- **Top-level non-vanishing at `ℓ²`**: for an odd prime `ℓ` and every `m`,
`B^{(mℓ)}(ℓ²; ·)` is not identically zero on the units. -/
theorem Bsum_top_l_ne_zero (hl2 : l ≠ 2) (ψ : AddChar (ZMod (l ^ 2)) ℂ) (hψ : ψ.IsPrimitive)
    (m : ℕ) : ∃ u : (ZMod (l ^ 2))ˣ, Bsum ψ (m * l) (u : ZMod (l ^ 2)) ≠ 0 := by
  by_contra hall
  push Not at hall
  have hS0 : ∑ u : (ZMod (l ^ 2))ˣ,
      Bsum ψ (m * l) (u : ZMod (l ^ 2)) * ψ (-(2 * (u : ZMod (l ^ 2)))) = 0 :=
    Finset.sum_eq_zero fun u _ => by rw [hall u, zero_mul]
  rw [fourier_top hl2 ψ hψ m] at hS0
  set N : ℕ := ∑ b : (ZMod (l ^ 2))ˣ, ∑ v : (ZMod (l ^ 2))ˣ,
    if (b ^ m * v ^ 2) ^ l = 1 ∧ v ^ l = 1 then Fintype.card (ZMod (l ^ 2))ˣ else 0 with hN
  have hcast : (∑ b : (ZMod (l ^ 2))ˣ, ∑ v : (ZMod (l ^ 2))ˣ,
      if (b ^ m * v ^ 2) ^ l = 1 ∧ v ^ l = 1 then (Fintype.card (ZMod (l ^ 2))ˣ : ℂ) else 0) =
      (N : ℂ) := by
    rw [hN]
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
  rw [hcast, Nat.cast_eq_zero] at hS0
  have hpos : 0 < Fintype.card (ZMod (l ^ 2))ˣ := Fintype.card_pos
  have h11 : ((1 : (ZMod (l ^ 2))ˣ) ^ m * 1 ^ 2) ^ l = 1 ∧ (1 : (ZMod (l ^ 2))ˣ) ^ l = 1 := by
    simp
  have hle1 : (if ((1 : (ZMod (l ^ 2))ˣ) ^ m * 1 ^ 2) ^ l = 1 ∧ (1 : (ZMod (l ^ 2))ˣ) ^ l = 1
      then Fintype.card (ZMod (l ^ 2))ˣ else 0) ≤
      ∑ v : (ZMod (l ^ 2))ˣ, if ((1 : (ZMod (l ^ 2))ˣ) ^ m * v ^ 2) ^ l = 1 ∧ v ^ l = 1
        then Fintype.card (ZMod (l ^ 2))ˣ else 0 :=
    Finset.single_le_sum
      (f := fun v : (ZMod (l ^ 2))ˣ => if ((1 : (ZMod (l ^ 2))ˣ) ^ m * v ^ 2) ^ l = 1 ∧ v ^ l = 1
        then Fintype.card (ZMod (l ^ 2))ˣ else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ 1)
  have hle2 : (∑ v : (ZMod (l ^ 2))ˣ, if ((1 : (ZMod (l ^ 2))ˣ) ^ m * v ^ 2) ^ l = 1 ∧ v ^ l = 1
        then Fintype.card (ZMod (l ^ 2))ˣ else 0) ≤ N :=
    Finset.single_le_sum
      (f := fun b : (ZMod (l ^ 2))ˣ => ∑ v : (ZMod (l ^ 2))ˣ,
        if (b ^ m * v ^ 2) ^ l = 1 ∧ v ^ l = 1 then Fintype.card (ZMod (l ^ 2))ˣ else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ 1)
  rw [if_pos h11] at hle1
  omega

/-- **Separation at `ℓ²`**: if `ℓ ∤ j` and `ℓ ∣ j'`, then `B^{(j)}(ℓ²; ·) ≠ B^{(j')}(ℓ²; ·)`
(the first vanishes by `Bsum_vanish_general`, the second does not). -/
theorem Bsum_l_sq_separate (hl2 : l ≠ 2) (ψ : AddChar (ZMod (l ^ 2)) ℂ) (hψ : ψ.IsPrimitive)
    {j j' : ℕ} (hj0 : 0 < j) (hj : ¬ l ∣ j) (hj' : l ∣ j') :
    ∃ u : (ZMod (l ^ 2))ˣ, Bsum ψ j (u : ZMod (l ^ 2)) ≠ Bsum ψ j' (u : ZMod (l ^ 2)) := by
  obtain ⟨m, rfl⟩ := hj'
  obtain ⟨u, hu⟩ := Bsum_top_l_ne_zero hl2 ψ hψ m
  refine ⟨u, ?_⟩
  rw [Bsum_vanish_general l j hj0 2 (by simp [padicValNat.eq_zero_of_not_dvd hj])
    (fun h => absurd h hl2) ψ hψ u, mul_comm l m]
  exact fun h => hu h.symm

end TopLevel

end EvenMurmurations
