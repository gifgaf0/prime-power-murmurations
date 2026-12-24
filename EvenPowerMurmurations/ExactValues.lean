import OddPowerMurmurations.GaussGeneral
import PrimeCubeMurmurations.Global

/-!
# Exact local values for even exponents: levels `4`, `16` and `ℓ²`

`Bsum ψ j u = Σ_{b unit} S(u² b^j, 1; c) = φ(c) B^{(j)}(c; u)` (the cubes definition). Throughout,
`ψ` is a primitive additive character and `ζ = ψ(1)` (so `ζ = e(1/c)` for the standard `ψ`).

## Level `4` (`φ(4) = 2`)
* `Bsum_four_even`: `j` even ⟹ `Bsum ψ j u = −4`, i.e. `B^{(j)}(4; u) = −2`, for every unit `u`.
* `Bsum_four_odd`: `j` odd ⟹ `Bsum ψ j u = 0`.

## Level `16` (`φ(16) = 8`)
* `Bsum_sixteen_sq_one`: `4 ∣ j`, `u² = 1` ⟹ `Bsum ψ j u = 32 (ζ² + ζ¹⁴)`.
* `Bsum_sixteen_sq_nine`: `4 ∣ j`, `u² = 9` ⟹ `Bsum ψ j u = −32 (ζ² + ζ¹⁴)`.
* `Bsum_sixteen_not_four_dvd`: `4 ∤ j` ⟹ `Bsum ψ j u = 0`.
* `units16_sq_one_iff`: `u² = 1 ↔ u ≡ ±1 (mod 8)`, i.e. `χ₈(u) = 1`; every unit has `u² ∈ {1, 9}`.
  For `ψ = e(·/16)`, `ζ² + ζ¹⁴ = 2 cos(π/4) = √2`, so `B^{(j)}(16; u) = 4√2 χ₈(u)` (`4 ∣ j`), `0` else.

The proofs reduce `b^j` to `b^{j mod 2}` (resp. `b^{j mod 4}`), rewrite both unit sums as sums over
`{(x, y) : xy = 1}` (`unitPairs`, `sum_units_pairs`), turn `ψ(k)` into `ζ^{k.val}`
(`sum_pairs_pow`), let the kernel compute the multiset of exponents (`decide +kernel`), and finish
with `ζ^{c/2} = −1` (`zeta_pow_half`).

## Level `ℓ²`, `j = 2ℓ` (`ℓ` odd prime)
* `sq_of_local`: if `ℓ(mx − x⁻¹) = 0` for a unit `x`, then `m` is a square in `ZMod ℓ²`
  (`m x² = 1 + e`, `e² = 0`, and `(1 + e/2)² = 1 + e`).
* `kloost_zero_of_not_sq`: `S(m, 1; ℓ²) = 0` for every non-square `m` (with `kloost_local`).
* `not_sq_mul`: `u² b^ℓ` is a non-square whenever the unit `b` is.
* `card_sq_eq_one`, `card_sq_fiber`: the squaring map on `(ZMod ℓ²)ˣ` is `2`-to-`1` onto the squares.
* **`Bsum_two_l`**: `Bsum ψ (2ℓ) u = 2 Bsum ψ ℓ u`, i.e. `B^{(2ℓ)}(ℓ²; u) = 2 B^{(ℓ)}(ℓ²; u)`.

STATUS: compiled (Lean v4.36.0-rc1, Mathlib 64fa0ec); axioms `propext`, `Classical.choice`,
`Quot.sound`. The fibre step of `Bsum_two_l` is inlined (the standalone `sum_sq_fiber_units` is kept).
-/

open Finset CubeMurmurations OddMurmurations

namespace EvenMurmurations

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! ## Sums over units as sums over pairs `xy = 1` -/

section Pairs

/-- The pairs `(x, y)` with `xy = 1` in `ZMod q`. -/
def unitPairs (q : ℕ) [NeZero q] : Finset (ZMod q × ZMod q) :=
  Finset.univ.filter (fun p => p.1 * p.2 = 1)

variable {q : ℕ} [NeZero q]

lemma sum_units_pairs {M : Type*} [AddCommMonoid M] (F : ZMod q → ZMod q → M) :
    ∑ x : (ZMod q)ˣ, F x ((x⁻¹ : (ZMod q)ˣ) : ZMod q) = ∑ p ∈ unitPairs q, F p.1 p.2 := by
  refine Finset.sum_nbij' (fun x => ((x : ZMod q), ((x⁻¹ : (ZMod q)ˣ) : ZMod q)))
    (fun p => if h : p.1 * p.2 = 1 then Units.mkOfMulEqOne p.1 p.2 h else 1) ?_ ?_ ?_ ?_ ?_
  · intro x _
    simp only [unitPairs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Units.mul_inv x
  · intro p _
    exact Finset.mem_univ _
  · intro x _
    dsimp only
    rw [dif_pos (Units.mul_inv x)]
    exact Units.ext rfl
  · intro p hp
    have h : p.1 * p.2 = 1 := by
      simp only [unitPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact hp
    rw [dif_pos h]
    rfl
  · intro x _
    rfl

/-- `Σ_{z ∈ s} ψ(f z) = Σ ζ^{(f z).val}`, written through the multiset of exponents. -/
lemma sum_pairs_pow {ι : Type*} (ψ : AddChar (ZMod q) ℂ) (s : Finset ι) (f : ι → ZMod q) :
    ∑ z ∈ s, ψ (f z) = ((s.val.map (fun z => (f z).val)).map (fun n => ψ 1 ^ n)).sum := by
  rw [Finset.sum_eq_multiset_sum, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun z _ => ?_
  simp only [Function.comp_apply]
  rw [← addChar_zmod_natCast' q ψ, ZMod.natCast_zmod_val]

/-- The multiset of exponents of `Σ_b S(m b^r, 1; q)`. -/
def expMs (q : ℕ) [NeZero q] (m : ZMod q) (r : ℕ) : Multiset ℕ :=
  (unitPairs q ×ˢ unitPairs q).val.map (fun z => (m * z.1.1 ^ r * z.2.1 + 1 * z.2.2).val)

lemma dsum_eq (ψ : AddChar (ZMod q) ℂ) (m : ZMod q) (r : ℕ) :
    ∑ b : (ZMod q)ˣ, kloost ψ (m * (b : ZMod q) ^ r) 1 =
      ((expMs q m r).map (fun n => ψ 1 ^ n)).sum := by
  calc ∑ b : (ZMod q)ˣ, kloost ψ (m * (b : ZMod q) ^ r) 1
      = ∑ b : (ZMod q)ˣ, ∑ p ∈ unitPairs q, ψ (m * (b : ZMod q) ^ r * p.1 + 1 * p.2) :=
        Finset.sum_congr rfl fun b _ =>
          sum_units_pairs (fun a d => ψ (m * (b : ZMod q) ^ r * a + 1 * d))
    _ = ∑ a ∈ unitPairs q, ∑ p ∈ unitPairs q, ψ (m * a.1 ^ r * p.1 + 1 * p.2) :=
        sum_units_pairs (fun a _ => ∑ p ∈ unitPairs q, ψ (m * a ^ r * p.1 + 1 * p.2))
    _ = ∑ z ∈ unitPairs q ×ˢ unitPairs q, ψ (m * z.1.1 ^ r * z.2.1 + 1 * z.2.2) :=
        (Finset.sum_product (s := unitPairs q) (t := unitPairs q)
          (f := fun z => ψ (m * z.1.1 ^ r * z.2.1 + 1 * z.2.2))).symm
    _ = ((expMs q m r).map (fun n => ψ 1 ^ n)).sum := by
        unfold expMs
        exact sum_pairs_pow ψ (unitPairs q ×ˢ unitPairs q)
          (fun z => m * z.1.1 ^ r * z.2.1 + 1 * z.2.2)

/-- `ζ^{c/2} = −1` for a primitive character of `ZMod c`. -/
lemma zeta_pow_half {c n : ℕ} [NeZero c] (ψ : AddChar (ZMod c) ℂ) (hψ : ψ.IsPrimitive)
    (hc : c = 2 * n) (hn : 0 < n) : ψ 1 ^ n = -1 := by
  have hζ := isPrimitiveRoot_of_isPrimitive' c ψ hψ
  have h1 : (ψ 1 ^ n) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm n 2, ← hc]
    exact hζ.pow_eq_one
  have hne : ψ 1 ^ n ≠ 1 := by
    intro h
    have hd := (hζ.pow_eq_one_iff_dvd n).mp h
    rw [hc] at hd
    have := Nat.le_of_dvd hn hd
    omega
  have h2 : (ψ 1 ^ n - 1) * (ψ 1 ^ n + 1) = 0 := by linear_combination h1
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd (sub_eq_zero.mp h) hne
  · linear_combination h

end Pairs

/-! ## Level `4` -/

section Four

lemma zmod4_sq : ∀ x y : ZMod 4, x * y = 1 → x ^ 2 = 1 := by decide +kernel

lemma units4_sq (b : (ZMod 4)ˣ) : (b : ZMod 4) ^ 2 = 1 := zmod4_sq _ _ (Units.mul_inv b)

lemma units4_pow_mod (b : (ZMod 4)ˣ) (j : ℕ) : (b : ZMod 4) ^ j = (b : ZMod 4) ^ (j % 2) := by
  conv_lhs => rw [← Nat.div_add_mod j 2]
  rw [pow_add, pow_mul, units4_sq b, one_pow, one_mul]

lemma Bsum_red4 (ψ : AddChar (ZMod 4) ℂ) (j : ℕ) (u : (ZMod 4)ˣ) :
    Bsum ψ j (u : ZMod 4) = ∑ b : (ZMod 4)ˣ, kloost ψ ((u : ZMod 4) ^ 2 * (b : ZMod 4) ^ (j % 2)) 1 := by
  unfold Bsum
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [units4_pow_mod b j]

lemma expMs4_0 : expMs 4 1 0 = Multiset.replicate 4 2 := by decide +kernel
lemma expMs4_1 : expMs 4 1 1 = Multiset.replicate 2 0 + Multiset.replicate 2 2 := by decide +kernel

/-- **`B^{(j)}(4; u) = −2` for even `j`** (`Bsum = φ(4) B = −4`). -/
theorem Bsum_four_even (ψ : AddChar (ZMod 4) ℂ) (hψ : ψ.IsPrimitive) {j : ℕ} (hj : Even j)
    (u : (ZMod 4)ˣ) : Bsum ψ j (u : ZMod 4) = -4 := by
  have h2 := zeta_pow_half (n := 2) ψ hψ rfl two_pos
  rw [Bsum_red4, units4_sq u, Nat.even_iff.mp hj, dsum_eq, expMs4_0]
  simp only [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_ofNat]
  linear_combination 4 * h2

/-- **`B^{(j)}(4; u) = 0` for odd `j`**. -/
theorem Bsum_four_odd (ψ : AddChar (ZMod 4) ℂ) (hψ : ψ.IsPrimitive) {j : ℕ} (hj : Odd j)
    (u : (ZMod 4)ˣ) : Bsum ψ j (u : ZMod 4) = 0 := by
  have h2 := zeta_pow_half (n := 2) ψ hψ rfl two_pos
  rw [Bsum_red4, units4_sq u, Nat.odd_iff.mp hj, dsum_eq, expMs4_1]
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
    nsmul_eq_mul, Nat.cast_ofNat, pow_zero]
  linear_combination 2 * h2

end Four

/-! ## Level `16` -/

section Sixteen

lemma zmod16_pow4 : ∀ x y : ZMod 16, x * y = 1 → x ^ 4 = 1 := by decide +kernel
lemma zmod16_sq : ∀ x y : ZMod 16, x * y = 1 → x ^ 2 = 1 ∨ x ^ 2 = 9 := by decide +kernel
lemma zmod16_sq_one_iff :
    ∀ x y : ZMod 16, x * y = 1 → (x ^ 2 = 1 ↔ x.val % 8 = 1 ∨ x.val % 8 = 7) := by decide +kernel

lemma units16_pow4 (b : (ZMod 16)ˣ) : (b : ZMod 16) ^ 4 = 1 := zmod16_pow4 _ _ (Units.mul_inv b)

lemma units16_sq (u : (ZMod 16)ˣ) : (u : ZMod 16) ^ 2 = 1 ∨ (u : ZMod 16) ^ 2 = 9 :=
  zmod16_sq _ _ (Units.mul_inv u)

/-- `u² = 1` in `ZMod 16` exactly when `u ≡ ±1 (mod 8)`, i.e. `χ₈(u) = 1`. -/
lemma units16_sq_one_iff (u : (ZMod 16)ˣ) :
    (u : ZMod 16) ^ 2 = 1 ↔ (u : ZMod 16).val % 8 = 1 ∨ (u : ZMod 16).val % 8 = 7 :=
  zmod16_sq_one_iff _ _ (Units.mul_inv u)

lemma units16_pow_mod (b : (ZMod 16)ˣ) (j : ℕ) : (b : ZMod 16) ^ j = (b : ZMod 16) ^ (j % 4) := by
  conv_lhs => rw [← Nat.div_add_mod j 4]
  rw [pow_add, pow_mul, units16_pow4 b, one_pow, one_mul]

lemma Bsum_red16 (ψ : AddChar (ZMod 16) ℂ) (j : ℕ) (u : (ZMod 16)ˣ) :
    Bsum ψ j (u : ZMod 16) =
      ∑ b : (ZMod 16)ˣ, kloost ψ ((u : ZMod 16) ^ 2 * (b : ZMod 16) ^ (j % 4)) 1 := by
  unfold Bsum
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [units16_pow_mod b j]

lemma expMs16_1_0 : expMs 16 1 0 = Multiset.replicate 32 2 + Multiset.replicate 32 14 := by
  decide +kernel
lemma expMs16_9_0 : expMs 16 9 0 = Multiset.replicate 32 6 + Multiset.replicate 32 10 := by
  decide +kernel
lemma expMs16_1_1 : expMs 16 1 1 = Multiset.replicate 8 0 + Multiset.replicate 8 2 +
    Multiset.replicate 8 4 + Multiset.replicate 8 6 + Multiset.replicate 8 8 +
    Multiset.replicate 8 10 + Multiset.replicate 8 12 + Multiset.replicate 8 14 := by decide +kernel
lemma expMs16_9_1 : expMs 16 9 1 = Multiset.replicate 8 0 + Multiset.replicate 8 2 +
    Multiset.replicate 8 4 + Multiset.replicate 8 6 + Multiset.replicate 8 8 +
    Multiset.replicate 8 10 + Multiset.replicate 8 12 + Multiset.replicate 8 14 := by decide +kernel
lemma expMs16_1_3 : expMs 16 1 3 = Multiset.replicate 8 0 + Multiset.replicate 8 2 +
    Multiset.replicate 8 4 + Multiset.replicate 8 6 + Multiset.replicate 8 8 +
    Multiset.replicate 8 10 + Multiset.replicate 8 12 + Multiset.replicate 8 14 := by decide +kernel
lemma expMs16_9_3 : expMs 16 9 3 = Multiset.replicate 8 0 + Multiset.replicate 8 2 +
    Multiset.replicate 8 4 + Multiset.replicate 8 6 + Multiset.replicate 8 8 +
    Multiset.replicate 8 10 + Multiset.replicate 8 12 + Multiset.replicate 8 14 := by decide +kernel
lemma expMs16_1_2 : expMs 16 1 2 = Multiset.replicate 16 2 + Multiset.replicate 16 6 +
    Multiset.replicate 16 10 + Multiset.replicate 16 14 := by decide +kernel
lemma expMs16_9_2 : expMs 16 9 2 = Multiset.replicate 16 2 + Multiset.replicate 16 6 +
    Multiset.replicate 16 10 + Multiset.replicate 16 14 := by decide +kernel

/-- **`4 ∣ j`, `χ₈(u) = 1`**: `Bsum ψ j u = 32 (ζ² + ζ¹⁴)`, i.e. `B^{(j)}(16; u) = 4√2`. -/
theorem Bsum_sixteen_sq_one (ψ : AddChar (ZMod 16) ℂ) {j : ℕ} (hj : 4 ∣ j) (u : (ZMod 16)ˣ)
    (hu : (u : ZMod 16) ^ 2 = 1) : Bsum ψ j (u : ZMod 16) = 32 * (ψ 1 ^ 2 + ψ 1 ^ 14) := by
  rw [Bsum_red16, hu, Nat.mod_eq_zero_of_dvd hj, dsum_eq, expMs16_1_0]
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
    nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- **`4 ∣ j`, `χ₈(u) = −1`**: `Bsum ψ j u = −32 (ζ² + ζ¹⁴)`, i.e. `B^{(j)}(16; u) = −4√2`. -/
theorem Bsum_sixteen_sq_nine (ψ : AddChar (ZMod 16) ℂ) (hψ : ψ.IsPrimitive) {j : ℕ} (hj : 4 ∣ j)
    (u : (ZMod 16)ˣ) (hu : (u : ZMod 16) ^ 2 = 9) :
    Bsum ψ j (u : ZMod 16) = -(32 * (ψ 1 ^ 2 + ψ 1 ^ 14)) := by
  have h8 := zeta_pow_half (n := 8) ψ hψ rfl (by norm_num)
  rw [Bsum_red16, hu, Nat.mod_eq_zero_of_dvd hj, dsum_eq, expMs16_9_0]
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
    nsmul_eq_mul, Nat.cast_ofNat]
  linear_combination (32 * (ψ 1 ^ 2 + ψ 1 ^ 6)) * h8

/-- **`4 ∤ j`**: `B^{(j)}(16; u) = 0` for every unit `u`. -/
theorem Bsum_sixteen_not_four_dvd (ψ : AddChar (ZMod 16) ℂ) (hψ : ψ.IsPrimitive) {j : ℕ}
    (hj : ¬ 4 ∣ j) (u : (ZMod 16)ˣ) : Bsum ψ j (u : ZMod 16) = 0 := by
  have h8 := zeta_pow_half (n := 8) ψ hψ rfl (by norm_num)
  have hr : j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
  rw [Bsum_red16]
  rcases units16_sq u with hu | hu <;> rw [hu] <;> rcases hr with hr | hr | hr <;>
    rw [hr, dsum_eq] <;>
    simp only [expMs16_1_1, expMs16_1_2, expMs16_1_3, expMs16_9_1, expMs16_9_2, expMs16_9_3,
      Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
      nsmul_eq_mul, Nat.cast_ofNat, pow_zero] <;>
    first
    | linear_combination (8 * (1 + ψ 1 ^ 2 + ψ 1 ^ 4 + ψ 1 ^ 6)) * h8
    | linear_combination (16 * (ψ 1 ^ 2 + ψ 1 ^ 6)) * h8

end Sixteen

/-! ## Level `ℓ²`: `B^{(2ℓ)} = 2 B^{(ℓ)}` -/

section LevelLSq

variable {l : ℕ} [hl : Fact l.Prime] [NeZero (l ^ 2)]

lemma two_mul_inv_l (hl2 : l ≠ 2) : ∃ k : ZMod (l ^ 2), 2 * k = 1 := by
  have hcop : Nat.Coprime 2 (l ^ 2) :=
    Nat.Coprime.pow_right 2 ((Nat.coprime_primes Nat.prime_two hl.out).mpr (Ne.symm hl2))
  refine ⟨((ZMod.unitOfCoprime 2 hcop)⁻¹ : (ZMod (l ^ 2))ˣ), ?_⟩
  have h := Units.mul_inv (ZMod.unitOfCoprime 2 hcop)
  rw [ZMod.coe_unitOfCoprime] at h
  exact_mod_cast h

/-- If `ℓ(mx − x⁻¹) = 0` for a unit `x`, then `m` is a square in `ZMod ℓ²`. -/
lemma sq_of_local (hl2 : l ≠ 2) (m : ZMod (l ^ 2)) (x : (ZMod (l ^ 2))ˣ)
    (h : (l : ZMod (l ^ 2)) * (m * (x : ZMod (l ^ 2)) - ((x⁻¹ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2))) = 0) :
    ∃ y : ZMod (l ^ 2), y ^ 2 = m := by
  obtain ⟨k, hk⟩ := two_mul_inv_l hl2
  have ha := sq_eq_zero_of_l_mul h
  have hx : (x : ZMod (l ^ 2)) * ((x⁻¹ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2)) = 1 := Units.mul_inv x
  set X : ZMod (l ^ 2) := (x : ZMod (l ^ 2))
  set Xi : ZMod (l ^ 2) := ((x⁻¹ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2))
  refine ⟨Xi * (1 + k * (X * (m * X - Xi))), ?_⟩
  linear_combination (Xi ^ 2 * (X * (m * X - Xi))) * hk + (k ^ 2 * Xi ^ 2 * X ^ 2) * ha +
    (m * (1 + X * Xi) - Xi ^ 2) * hx

/-- **`S(m, 1; ℓ²) = 0` for every non-square `m`.** -/
lemma kloost_zero_of_not_sq (hl2 : l ≠ 2) (ψ : AddChar (ZMod (l ^ 2)) ℂ) (hψ : ψ.IsPrimitive)
    (m : ZMod (l ^ 2)) (hm : ∀ y : ZMod (l ^ 2), y ^ 2 ≠ m) : kloost ψ m 1 = 0 := by
  rw [kloost_local ψ hψ m]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [if_neg]
  intro h
  obtain ⟨y, hy⟩ := sq_of_local hl2 m x h
  exact hm y hy

/-- If the unit `b` is not a square, neither is `u² b^ℓ` (`ℓ` odd, `u` a unit). -/
lemma not_sq_mul (hl2 : l ≠ 2) (u b : (ZMod (l ^ 2))ˣ) (hb : ∀ c : (ZMod (l ^ 2))ˣ, c ^ 2 ≠ b)
    (y : ZMod (l ^ 2)) : y ^ 2 ≠ (u : ZMod (l ^ 2)) ^ 2 * (b : ZMod (l ^ 2)) ^ l := by
  intro hy
  obtain ⟨n, hn⟩ : ∃ n, l = 2 * n + 1 := by
    rcases hl.out.eq_two_or_odd' with h | ⟨n, hn⟩
    · exact absurd h hl2
    · exact ⟨n, hn⟩
  have hw : (u : ZMod (l ^ 2)) ^ 2 * (b : ZMod (l ^ 2)) ^ l *
      (((u ^ 2 * b ^ l)⁻¹ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2)) = 1 := by
    have h := Units.mul_inv (u ^ 2 * b ^ l)
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at h
    exact h
  have hyU : IsUnit y := isUnit_iff_exists_inv.mpr
    ⟨y * (((u ^ 2 * b ^ l)⁻¹ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2)), by
      rw [← mul_assoc, ← sq, hy]
      exact hw⟩
  have hbl : (b : ZMod (l ^ 2)) ^ l = (b : ZMod (l ^ 2)) ^ (2 * n + 1) :=
    congrArg (fun e => (b : ZMod (l ^ 2)) ^ e) hn
  rw [hbl] at hy
  have hu' : (u : ZMod (l ^ 2)) * ((u⁻¹ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2)) = 1 := Units.mul_inv u
  have hb' : (b : ZMod (l ^ 2)) ^ n * (((b ^ n)⁻¹ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2)) = 1 := by
    rw [← Units.val_pow_eq_pow_val]
    exact Units.mul_inv (b ^ n)
  apply hb (hyU.unit * u⁻¹ * (b ^ n)⁻¹)
  ext
  simp only [Units.val_pow_eq_pow_val, Units.val_mul, IsUnit.unit_spec]
  linear_combination
    (((u⁻¹ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2)) ^ 2 *
      (((b ^ n)⁻¹ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2)) ^ 2) * hy +
    ((b : ZMod (l ^ 2)) *
      ((u : ZMod (l ^ 2)) * ((u⁻¹ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2)) *
        ((b : ZMod (l ^ 2)) ^ n * (((b ^ n)⁻¹ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2))) + 1) *
      ((b : ZMod (l ^ 2)) ^ n * (((b ^ n)⁻¹ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2)))) * hu' +
    ((b : ZMod (l ^ 2)) *
      ((u : ZMod (l ^ 2)) * ((u⁻¹ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2)) *
        ((b : ZMod (l ^ 2)) ^ n * (((b ^ n)⁻¹ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2))) + 1)) * hb'

/-- `#{z ∈ (ZMod ℓ²)ˣ : z² = 1} = 2` for an odd prime `ℓ`. -/
lemma card_sq_eq_one (hl2 : l ≠ 2) : #{z : (ZMod (l ^ 2))ˣ | z ^ 2 = 1} = 2 := by
  apply le_antisymm
  · have := ZMod.isCyclic_units_of_prime_pow l hl.out hl2 2
    exact IsCyclic.card_pow_eq_one_le two_pos
  · obtain ⟨k, hk⟩ := two_mul_inv_l hl2
    have hne : (1 : (ZMod (l ^ 2))ˣ) ≠ -1 := by
      intro h
      have h' := congrArg Units.val h
      rw [Units.val_one, Units.val_neg, Units.val_one] at h'
      have h20 : (2 : ZMod (l ^ 2)) = 0 := by linear_combination h'
      have h01 : ((1 : ℕ) : ZMod (l ^ 2)) = 0 := by
        rw [Nat.cast_one]
        linear_combination -hk + k * h20
      rw [ZMod.natCast_eq_zero_iff] at h01
      have := Nat.le_of_dvd one_pos h01
      have := hl.out.two_le
      nlinarith
    calc 2 = #({1, -1} : Finset (ZMod (l ^ 2))ˣ) := (Finset.card_pair hne).symm
      _ ≤ #{z : (ZMod (l ^ 2))ˣ | z ^ 2 = 1} := by
        apply Finset.card_le_card
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hz with rfl | rfl
        · exact one_pow 2
        · exact neg_one_sq

/-- The fibre of `b ↦ b²` over `c²` is a translate of `{z : z² = 1}`. -/
lemma card_sq_fiber (c : (ZMod (l ^ 2))ˣ) :
    #{b : (ZMod (l ^ 2))ˣ | b ^ 2 = c ^ 2} = #{z : (ZMod (l ^ 2))ˣ | z ^ 2 = 1} := by
  refine Finset.card_nbij' (fun b => b * c⁻¹) (fun z => z * c) ?_ ?_ ?_ ?_
  · intro b hb
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb ⊢
    rw [mul_pow, hb, inv_pow, mul_inv_cancel]
  · intro z hz
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hz ⊢
    rw [mul_pow, hz, one_mul]
  · intro b _
    exact inv_mul_cancel_right b c
  · intro z _
    exact mul_inv_cancel_right z c

/-- Sorting a sum over units by the value of `b²`. -/
lemma sum_sq_fiber_units {q : ℕ} [NeZero q] (G : (ZMod q)ˣ → ℂ) :
    ∑ b : (ZMod q)ˣ, G (b ^ 2) =
      ∑ s : (ZMod q)ˣ, (#{b : (ZMod q)ˣ | b ^ 2 = s} : ℂ) * G s := by
  rw [← Finset.sum_fiberwise univ (fun b : (ZMod q)ˣ => b ^ 2)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => G s) (fun b hb => by rw [(mem_filter.mp hb).2]),
    sum_const, nsmul_eq_mul]

/-- **`B^{(2ℓ)}(ℓ²; u) = 2 B^{(ℓ)}(ℓ²; u)`** for an odd prime `ℓ` and every unit `u`. -/
theorem Bsum_two_l (hl2 : l ≠ 2) (ψ : AddChar (ZMod (l ^ 2)) ℂ) (hψ : ψ.IsPrimitive)
    (u : (ZMod (l ^ 2))ˣ) :
    Bsum ψ (2 * l) (u : ZMod (l ^ 2)) = 2 * Bsum ψ l (u : ZMod (l ^ 2)) := by
  have key : ∀ s : (ZMod (l ^ 2))ˣ,
      (#{b : (ZMod (l ^ 2))ˣ | b ^ 2 = s} : ℂ) *
          kloost ψ ((u : ZMod (l ^ 2)) ^ 2 * (s : ZMod (l ^ 2)) ^ l) 1 =
        2 * kloost ψ ((u : ZMod (l ^ 2)) ^ 2 * (s : ZMod (l ^ 2)) ^ l) 1 := by
    intro s
    by_cases hs : ∃ c : (ZMod (l ^ 2))ˣ, c ^ 2 = s
    · obtain ⟨c, rfl⟩ := hs
      rw [card_sq_fiber c, card_sq_eq_one hl2]
      norm_num
    · have h0 : kloost ψ ((u : ZMod (l ^ 2)) ^ 2 * (s : ZMod (l ^ 2)) ^ l) 1 = 0 :=
        kloost_zero_of_not_sq hl2 ψ hψ _ (not_sq_mul hl2 u s (fun c hc => hs ⟨c, hc⟩))
      rw [h0, mul_zero, mul_zero]
  calc Bsum ψ (2 * l) (u : ZMod (l ^ 2))
      = ∑ b : (ZMod (l ^ 2))ˣ,
          kloost ψ ((u : ZMod (l ^ 2)) ^ 2 * ((b ^ 2 : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2)) ^ l) 1 := by
        unfold Bsum
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Units.val_pow_eq_pow_val, ← pow_mul]
    _ = ∑ s : (ZMod (l ^ 2))ˣ, (#{b : (ZMod (l ^ 2))ˣ | b ^ 2 = s} : ℂ) *
          kloost ψ ((u : ZMod (l ^ 2)) ^ 2 * (s : ZMod (l ^ 2)) ^ l) 1 := by
        rw [← Finset.sum_fiberwise univ (fun b : (ZMod (l ^ 2))ˣ => b ^ 2)]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_congr rfl
          (g := fun _ => kloost ψ ((u : ZMod (l ^ 2)) ^ 2 * (s : ZMod (l ^ 2)) ^ l) 1)
          (fun b hb => by rw [(mem_filter.mp hb).2]), sum_const, nsmul_eq_mul]
    _ = ∑ s : (ZMod (l ^ 2))ˣ, 2 * kloost ψ ((u : ZMod (l ^ 2)) ^ 2 * (s : ZMod (l ^ 2)) ^ l) 1 :=
        Finset.sum_congr rfl fun s _ => key s
    _ = 2 * Bsum ψ l (u : ZMod (l ^ 2)) := by
        unfold Bsum
        rw [Finset.mul_sum]

end LevelLSq

end EvenMurmurations
