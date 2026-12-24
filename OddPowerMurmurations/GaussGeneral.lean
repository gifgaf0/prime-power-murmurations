import PrimeCubeMurmurations.Gauss
import PrimeCubeMurmurations.LevelsGen

/-!
# Propositions 4 and 5 for every exponent `j`

Part of `murmurations_odd_powers`, the extension of `murmurations_cubes` to every odd exponent.
`Bsum ψ j u = Σ_{b unit} S(u² b^j, 1; q) = φ(q) B^{(j)}(q; u)` is the cubes definition, reused.

## Proposition 5 (prime level)

Let `ℓ` be any prime and `d = gcd(j, ℓ − 1)`.

* `Bsum_gauss_general`: if `χ` is a multiplicative character of order exactly `d`, then
  `Σ_{b unit} S(u²b^j, 1; ℓ) = 1 + Σ_{k=1}^{d−1} (χᵏ)⁻¹(u²) g(χᵏ)²`.
  The characters `χᵏ`, `1 ≤ k < d`, are exactly the nontrivial characters with `χ^d = 1`, and
  `(χᵏ)⁻¹(u²) = conj(χᵏ(u²))`, so this is
  `B^{(j)}(ℓ; u) = (1/(ℓ−1)) (1 + Σ_{χ^d = 1, χ ≠ 1} conj(χ(u²)) g(χ)²)`.
* `Bsum_coprime_general`: if `gcd(j, ℓ − 1) = 1` then `B^{(j)}(ℓ; u) = 1/(ℓ − 1)`.
* `Bsum_not_const_general`, `Bsum_not_const_odd`: if `d > 1` is odd (e.g. `j` odd), `B^{(j)}(ℓ; ·)`
  is not constant. Proof: since `d` is odd, `k = 1` is the only `k` in `[1, d)` with
  `(χ (χᵏ)⁻¹)² = 1`, so `Σ_u χ(u)² Bsum(u) = (ℓ − 1) g(χ)² ≠ 0`, while a constant is killed.

No hypothesis `ℓ ∤ 2j` is needed for these statements.

## Proposition 4 (level `ℓ²`, `j = ℓ`)

* `Bsum_teich`: for an odd prime `ℓ` and `H = {r ∈ (ZMod ℓ²)ˣ : r^{ℓ−1} = 1}` (`teichH`),
  `Σ_{b unit} S(u² b^ℓ, 1; ℓ²) = ℓ² Σ_{r ∈ H} ψ(2ur)`.
  Since `H = −H`, with `ψ = e(·/ℓ²)` this is
  `B^{(ℓ)}(ℓ²; u) = (ℓ/(ℓ−1)) Σ_{r ∈ H} cos(4π r u/ℓ²)`.

The proof: substituting `x ↦ x(1 + ℓy)` and averaging over `y` localizes each Kloosterman sum
to `ℓ(mx − x⁻¹) = 0` (`kloost_local`). On that locus, with `x = u⁻¹v`, the condition is
`(b v²)^ℓ = 1` and the phase is `2u (v^ℓ)⁻¹` (`cond_iff`, `val_eq`): for `k = v (v^ℓ)⁻¹`,
`k^ℓ = 1`, so `(k − 1)² = 0` in `ZMod ℓ²` and `k + k⁻¹ = 2`. Counting the `b`
(`#{b : b^ℓ = 1} = ℓ`, `card_pow_l_eq_one`) and the fibres of `v ↦ v^ℓ` over `H`
(`sum_pow_l`) gives the formula.

## `j = 5`

* `B5_coprime`, `B5_prime_one_mod_five`, `B5_not_const`: Proposition 5 at `j = 5`.
* `B5_twentyfive`: `Σ_b S(u²b⁵, 1; 25) = 25 (ψ(2u) + ψ(−2u) + ψ(14u) + ψ(−14u))`, i.e.
  `B^{(5)}(25; u) = (5/2)(cos(4πu/25) + cos(28πu/25)) = (5/2)(cos(4πu/25) + cos(22πu/25))`.
* `B5_125_eq_zero`: `B^{(5)}(125; ·) = 0` (from `Bsum_vanish_general`).
-/

open Finset CubeMurmurations

namespace OddMurmurations

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! ## Proposition 5: the Gauss-sum formula for every `j` -/

section GaussGeneral

variable {l : ℕ} [hl : Fact l.Prime]

lemma chi_pow_eq_one (χ : MulChar (ZMod l) ℂ) {d : ℕ} (hd0 : 0 < d) (hχ : orderOf χ = d)
    (y : (ZMod l)ˣ) : χ y ^ d = 1 := by
  have h := pow_orderOf_eq_one χ
  rw [hχ] at h
  have := congrArg (fun φ : MulChar (ZMod l) ℂ => φ y) h
  simp only [MulChar.pow_apply' χ hd0.ne', MulChar.one_apply_coe] at this
  exact this

lemma card_units_pow_eq_one_le {d : ℕ} (hd0 : 0 < d) :
    #{z : (ZMod l)ˣ | z ^ d = 1} ≤ d := by
  calc #{z : (ZMod l)ˣ | z ^ d = 1}
      ≤ (Polynomial.nthRoots d (1 : ZMod l)).toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun z => (z : ZMod l)) ?_ ?_
        · intro z hz
          simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hz ⊢
          rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hd0, ← Units.val_pow_eq_pow_val, hz,
            Units.val_one]
        · intro a _ b _ h
          exact Units.ext h
    _ ≤ Multiset.card (Polynomial.nthRoots d (1 : ZMod l)) := Multiset.toFinset_card_le _
    _ ≤ d := Polynomial.card_nthRoots d 1

/-- The number of `j`-th roots of a unit `y` is `Σ_{k<d} χ(y)ᵏ`, `d = gcd(j, ℓ − 1)`,
`χ` of order `d`. -/
lemma card_pow_roots (j d : ℕ) (hd : d = Nat.gcd j (l - 1)) (hd0 : 0 < d)
    (χ : MulChar (ZMod l) ℂ) (hχ : orderOf χ = d) (y : (ZMod l)ˣ) :
    (#{b : (ZMod l)ˣ | b ^ j = y} : ℂ) = ∑ k ∈ range d, χ y ^ k := by
  have hdj : d ∣ j := hd ▸ Nat.gcd_dvd_left j (l - 1)
  have hS : ∀ y : (ZMod l)ˣ,
      ∑ k ∈ range d, χ y ^ k = ((if χ y = 1 then d else 0 : ℕ) : ℂ) := by
    intro y
    split_ifs with h
    · simp [h]
    · have hg := geom_sum_mul (χ y) d
      rw [chi_pow_eq_one χ hd0 hχ y, sub_self] at hg
      rw [Nat.cast_zero]
      exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr h)
  have hle : ∀ y ∈ (univ : Finset (ZMod l)ˣ), #{b : (ZMod l)ˣ | b ^ j = y} ≤
      (if χ y = 1 then d else 0) := by
    intro y _
    by_cases hex : ∃ b0 : (ZMod l)ˣ, b0 ^ j = y
    · obtain ⟨b0, hb0⟩ := hex
      have hχy : χ y = 1 := by
        obtain ⟨e, he⟩ := hdj
        rw [← hb0, Units.val_pow_eq_pow_val, map_pow, he, pow_mul, chi_pow_eq_one χ hd0 hχ b0,
          one_pow]
      rw [if_pos hχy]
      calc #{b : (ZMod l)ˣ | b ^ j = y} ≤ #{z : (ZMod l)ˣ | z ^ d = 1} := by
            refine Finset.card_le_card_of_injOn (fun b => b * b0⁻¹) ?_ ?_
            · intro b hb
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb ⊢
              have hz : (b * b0⁻¹) ^ j = 1 := by
                rw [mul_pow, hb, inv_pow, hb0, mul_inv_cancel]
              have h1 : orderOf (b * b0⁻¹) ∣ j := orderOf_dvd_of_pow_eq_one hz
              have h2 : orderOf (b * b0⁻¹) ∣ l - 1 := by
                rw [← ZMod.card_units]; exact orderOf_dvd_card
              rw [← orderOf_dvd_iff_pow_eq_one, hd]
              exact Nat.dvd_gcd h1 h2
            · intro a _ b _ h
              exact mul_right_cancel h
        _ ≤ d := card_units_pow_eq_one_le hd0
    · push Not at hex
      have : #{b : (ZMod l)ˣ | b ^ j = y} = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro b _
        exact hex b
      rw [this]
      exact Nat.zero_le _
  have hsumN : ∑ y : (ZMod l)ˣ, #{b : (ZMod l)ˣ | b ^ j = y} = Fintype.card (ZMod l)ˣ := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := fun b => b ^ j)
      (fun _ _ => mem_univ _)]
  have hsumS : ∑ y : (ZMod l)ˣ, (if χ y = 1 then d else 0 : ℕ) = Fintype.card (ZMod l)ˣ := by
    apply Nat.cast_injective (R := ℂ)
    rw [Nat.cast_sum, Finset.sum_congr rfl (fun y _ => (hS y).symm), Finset.sum_comm,
      Finset.sum_eq_single_of_mem 0 (mem_range.mpr hd0)]
    · simp
    · intro k hk hk0
      have hkd : k < d := mem_range.mp hk
      have hne : χ ^ k ≠ 1 := pow_ne_one_of_lt_orderOf hk0 (hχ ▸ hkd)
      have e := sum_units_chi (χ ^ k) (fun _ => (1 : ℂ))
      simp only [mul_one, MulChar.pow_apply' χ hk0] at e
      rw [e]
      have := (χ ^ k).sum_eq_zero_of_ne_one hne
      simpa only [MulChar.pow_apply' χ hk0] using this
  have heq := (Finset.sum_eq_sum_iff_of_le hle).mp (hsumN.trans hsumS.symm) y (mem_univ _)
  rw [heq, hS y]

/-- `Σ_{b unit} ψ(c b^j) = −1 + Σ_{k=1}^{d−1} (χᵏ)⁻¹(c) g(χᵏ)`. -/
lemma inner_pow_sum (j d : ℕ) (hd : d = Nat.gcd j (l - 1)) (hd0 : 0 < d)
    (χ : MulChar (ZMod l) ℂ) (hχ : orderOf χ = d)
    (ψ : AddChar (ZMod l) ℂ) (hψ : ψ.IsPrimitive) (c : (ZMod l)ˣ) :
    ∑ b : (ZMod l)ˣ, ψ (c * (b : ZMod l) ^ j) =
      -1 + ∑ k ∈ Ico 1 d, (χ ^ k)⁻¹ (c : ZMod l) * gaussSum (χ ^ k) ψ := by
  have hfib : ∑ b : (ZMod l)ˣ, ψ (c * (b : ZMod l) ^ j) =
      ∑ y : (ZMod l)ˣ, (#{b : (ZMod l)ˣ | b ^ j = y} : ℂ) * ψ (c * y) := by
    rw [← Finset.sum_fiberwise univ (fun b : (ZMod l)ˣ => b ^ j)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => ψ (c * y)) (fun b hb => by
      rw [← (mem_filter.mp hb).2, Units.val_pow_eq_pow_val]), sum_const, nsmul_eq_mul]
  have hk : ∀ k ∈ Ico 1 d, ∑ y : (ZMod l)ˣ, χ y ^ k * ψ (c * y) =
      (χ ^ k)⁻¹ (c : ZMod l) * gaussSum (χ ^ k) ψ := by
    intro k hk
    have hk0 : k ≠ 0 := by have := (mem_Ico.mp hk).1; omega
    have hp : ∀ y : ZMod l, χ y ^ k = (χ ^ k) y := fun y => (MulChar.pow_apply' χ hk0 y).symm
    simp_rw [hp]
    rw [sum_units_chi (χ ^ k) (fun y => ψ ((c : ZMod l) * y))]
    have := gaussSum_mulShift_eq (χ ^ k) ψ c
    unfold gaussSum at this
    simp only [AddChar.mulShift_apply] at this
    rw [this]
    unfold gaussSum
    rfl
  rw [hfib]
  simp_rw [card_pow_roots j d hd hd0 χ hχ, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hd0]
  simp only [pow_zero, one_mul, zero_add]
  rw [sum_units_psi ψ hψ c c.ne_zero, Finset.sum_congr rfl hk]

lemma inv_apply_unit (φ : MulChar (ZMod l) ℂ) (x : (ZMod l)ˣ) :
    φ⁻¹ (x : ZMod l) = φ ((x⁻¹ : (ZMod l)ˣ) : ZMod l) := by
  rw [MulChar.inv_apply', Units.val_inv_eq_inv_val]

/-- **Proposition 5, every `j`**: with `d = gcd(j, ℓ − 1)` and `χ` of order `d`,
`Σ_{b unit} S(u² b^j, 1; ℓ) = 1 + Σ_{k=1}^{d−1} (χᵏ)⁻¹(u²) g(χᵏ)²`. -/
theorem Bsum_gauss_general (j d : ℕ) (hd : d = Nat.gcd j (l - 1)) (hd0 : 0 < d)
    (χ : MulChar (ZMod l) ℂ) (hχ : orderOf χ = d)
    (ψ : AddChar (ZMod l) ℂ) (hψ : ψ.IsPrimitive) (u : (ZMod l)ˣ) :
    Bsum ψ j u = 1 + ∑ k ∈ Ico 1 d, (χ ^ k)⁻¹ ((u : ZMod l) ^ 2) * gaussSum (χ ^ k) ψ ^ 2 := by
  unfold Bsum kloost
  rw [Finset.sum_comm]
  simp_rw [AddChar.map_add_eq_mul, one_mul]
  have e : ∀ x : (ZMod l)ˣ, ∑ b : (ZMod l)ˣ,
      ψ ((u : ZMod l) ^ 2 * (b : ZMod l) ^ j * (x : ZMod l)) * ψ ((x⁻¹ : (ZMod l)ˣ) : ZMod l) =
      ψ ((x⁻¹ : (ZMod l)ˣ) : ZMod l) * (-1 + ∑ k ∈ Ico 1 d,
        (χ ^ k)⁻¹ ((u ^ 2 * x : (ZMod l)ˣ) : ZMod l) * gaussSum (χ ^ k) ψ) := by
    intro x
    rw [← inner_pow_sum j d hd hd0 χ hχ ψ hψ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_comm]
    congr 2
    push_cast
    ring
  simp_rw [e]
  have hsplit : ∀ x : (ZMod l)ˣ, ψ ((x⁻¹ : (ZMod l)ˣ) : ZMod l) * (-1 + ∑ k ∈ Ico 1 d,
        (χ ^ k)⁻¹ ((u ^ 2 * x : (ZMod l)ˣ) : ZMod l) * gaussSum (χ ^ k) ψ) =
      -ψ ((x⁻¹ : (ZMod l)ˣ) : ZMod l) + ∑ k ∈ Ico 1 d,
        ((χ ^ k)⁻¹ ((u : ZMod l) ^ 2) * gaussSum (χ ^ k) ψ) *
          ((χ ^ k) ((x⁻¹ : (ZMod l)ˣ) : ZMod l) * ψ ((x⁻¹ : (ZMod l)ˣ) : ZMod l)) := by
    intro x
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : (χ ^ k)⁻¹ ((u ^ 2 * x : (ZMod l)ˣ) : ZMod l) =
          (χ ^ k)⁻¹ ((u : ZMod l) ^ 2) * (χ ^ k) ((x⁻¹ : (ZMod l)ˣ) : ZMod l) := by
        rw [Units.val_mul, map_mul, ← inv_apply_unit, Units.val_pow_eq_pow_val]
      rw [h1]
      ring
  have s0 : ∑ x : (ZMod l)ˣ, ψ ((x⁻¹ : (ZMod l)ˣ) : ZMod l) = -1 := by
    rw [Fintype.sum_equiv (Equiv.inv (ZMod l)ˣ) _ (fun x => ψ (1 * (x : ZMod l)))
      (fun x => by simp only [Equiv.inv_apply, one_mul])]
    exact sum_units_psi ψ hψ 1 one_ne_zero
  have sg : ∀ k ∈ Ico 1 d, ∑ x : (ZMod l)ˣ,
      (χ ^ k) ((x⁻¹ : (ZMod l)ˣ) : ZMod l) * ψ ((x⁻¹ : (ZMod l)ˣ) : ZMod l) =
      gaussSum (χ ^ k) ψ := by
    intro k _
    rw [Fintype.sum_equiv (Equiv.inv (ZMod l)ˣ)
      (fun x => (χ ^ k) ((x⁻¹ : (ZMod l)ˣ) : ZMod l) * ψ ((x⁻¹ : (ZMod l)ˣ) : ZMod l))
      (fun x => (χ ^ k) x * ψ x) (fun x => rfl), sum_units_chi (χ ^ k) (fun y => ψ y)]
    unfold gaussSum
    rfl
  have hk2 : ∀ k ∈ Ico 1 d, ∑ x : (ZMod l)ˣ,
      ((χ ^ k)⁻¹ ((u : ZMod l) ^ 2) * gaussSum (χ ^ k) ψ) *
        ((χ ^ k) ((x⁻¹ : (ZMod l)ˣ) : ZMod l) * ψ ((x⁻¹ : (ZMod l)ˣ) : ZMod l)) =
      (χ ^ k)⁻¹ ((u : ZMod l) ^ 2) * gaussSum (χ ^ k) ψ ^ 2 := by
    intro k hk
    rw [← Finset.mul_sum, sg k hk]
    ring
  rw [Finset.sum_congr rfl (fun x _ => hsplit x), Finset.sum_add_distrib, Finset.sum_neg_distrib,
    s0, Finset.sum_comm, Finset.sum_congr rfl hk2]
  ring

lemma gcd_pred_pos (j : ℕ) : 0 < Nat.gcd j (l - 1) :=
  Nat.gcd_pos_of_pos_right j (by have := hl.out.two_le; omega)

/-- A character of exact order `d`, for every `d ∣ ℓ − 1`. -/
lemma exists_chi_order {d : ℕ} (hd : d ∣ l - 1) (hd0 : 0 < d) :
    ∃ χ : MulChar (ZMod l) ℂ, orderOf χ = d :=
  MulChar.exists_mulChar_orderOf (ZMod l) (n := d) (by rw [ZMod.card]; exact hd)
    (Complex.isPrimitiveRoot_exp d hd0.ne')

/-- **Proposition 5, `gcd(j, ℓ − 1) = 1`**: `Σ_b S(u² b^j, 1; ℓ) = 1`, i.e. `B = 1/(ℓ − 1)`. -/
theorem Bsum_coprime_general (j : ℕ) (hj : Nat.Coprime j (l - 1))
    (ψ : AddChar (ZMod l) ℂ) (hψ : ψ.IsPrimitive) (u : (ZMod l)ˣ) : Bsum ψ j u = 1 := by
  have := Bsum_gauss_general j 1 (Nat.Coprime.gcd_eq_one hj).symm one_pos 1 orderOf_one ψ hψ u
  simpa using this

/-- For odd `d` and `1 ≤ k < d`, `(χ (χᵏ)⁻¹)² = 1` only at `k = 1`. -/
lemma phi_ne_one (χ : MulChar (ZMod l) ℂ) {d : ℕ} (hχ : orderOf χ = d) (hdodd : Odd d)
    (k : ℕ) (hk2 : 2 ≤ k) (hkd : k < d) : (χ * (χ ^ k)⁻¹) ^ 2 ≠ 1 := by
  intro h
  have hk : χ ^ (k - 1) * χ = χ ^ k := by
    rw [← pow_succ]; congr 1; omega
  have h2 : (χ ^ (k - 1)) ^ 2 = 1 := by
    have : (χ ^ (k - 1)) ^ 2 * (χ * (χ ^ k)⁻¹) ^ 2 = 1 := by
      rw [← mul_pow, ← mul_assoc, hk, mul_inv_cancel, one_pow]
    rwa [h, mul_one] at this
  rw [← pow_mul] at h2
  have hdv : d ∣ (k - 1) * 2 := hχ ▸ orderOf_dvd_of_pow_eq_one h2
  have hcop : Nat.Coprime d 2 := Nat.coprime_two_right.mpr hdodd
  have hdk : d ∣ k - 1 := hcop.dvd_of_dvd_mul_right hdv
  have := Nat.le_of_dvd (by omega) hdk
  omega

/-- **Proposition 5, non-constancy**: if `d = gcd(j, ℓ − 1) > 1` is odd and `χ` has order `d`,
`B^{(j)}(ℓ; ·)` is not constant. -/
theorem Bsum_not_const_general (j d : ℕ) (hd : d = Nat.gcd j (l - 1)) (hd1 : 1 < d)
    (hdodd : Odd d) (χ : MulChar (ZMod l) ℂ) (hχ : orderOf χ = d)
    (ψ : AddChar (ZMod l) ℂ) (hψ : ψ.IsPrimitive) :
    ∃ u v : (ZMod l)ˣ, Bsum ψ j u ≠ Bsum ψ j v := by
  by_contra hall
  push Not at hall
  have hd0 : 0 < d := by omega
  have hd3 : 3 ≤ d := by obtain ⟨m, rfl⟩ := hdodd; omega
  have hχ1 : χ ≠ 1 := by intro h; rw [h, orderOf_one] at hχ; omega
  have hχ2 : χ ^ 2 ≠ 1 := pow_ne_one_of_lt_orderOf (by norm_num) (by omega)
  have hsum0 : ∑ u : (ZMod l)ˣ, χ u ^ 2 = 0 := by
    have e := sum_units_chi (χ ^ 2) (fun _ => (1 : ℂ))
    simp only [mul_one, MulChar.pow_apply' χ (by norm_num : (2 : ℕ) ≠ 0)] at e
    rw [e]
    have := (χ ^ 2).sum_eq_zero_of_ne_one hχ2
    simpa only [MulChar.pow_apply' χ (by norm_num : (2 : ℕ) ≠ 0)] using this
  have hconst : ∀ u : (ZMod l)ˣ, χ u ^ 2 * Bsum ψ j u =
      χ u ^ 2 * Bsum ψ j ((1 : (ZMod l)ˣ) : ZMod l) := fun u => by rw [hall u 1]
  have lhs : ∑ u : (ZMod l)ˣ, χ u ^ 2 * Bsum ψ j u = 0 := by
    rw [Finset.sum_congr rfl (fun u _ => hconst u), ← Finset.sum_mul, hsum0, zero_mul]
  have key : ∀ k ∈ Ico 1 d, ∑ u : (ZMod l)ˣ,
      χ u ^ 2 * ((χ ^ k)⁻¹ ((u : ZMod l) ^ 2) * gaussSum (χ ^ k) ψ ^ 2) =
      if k = 1 then (Fintype.card (ZMod l)ˣ : ℂ) * gaussSum χ ψ ^ 2 else 0 := by
    intro k hk
    have hk1 : 1 ≤ k := (mem_Ico.mp hk).1
    have hkd : k < d := (mem_Ico.mp hk).2
    have hrw : ∀ u : (ZMod l)ˣ,
        χ u ^ 2 * ((χ ^ k)⁻¹ ((u : ZMod l) ^ 2) * gaussSum (χ ^ k) ψ ^ 2) =
        gaussSum (χ ^ k) ψ ^ 2 * ((χ * (χ ^ k)⁻¹) ^ 2) u := by
      intro u
      rw [MulChar.pow_apply' _ (by norm_num : (2 : ℕ) ≠ 0), MulChar.mul_apply, map_pow]
      ring
    rw [Finset.sum_congr rfl (fun u _ => hrw u), ← Finset.mul_sum]
    split_ifs with h1
    · subst h1
      rw [pow_one, mul_inv_cancel, one_pow]
      simp only [MulChar.one_apply_coe, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      ring
    · have hne := phi_ne_one χ hχ hdodd k (by omega) hkd
      have e := sum_units_chi ((χ * (χ ^ k)⁻¹) ^ 2) (fun _ => (1 : ℂ))
      simp only [mul_one] at e
      rw [e, MulChar.sum_eq_zero_of_ne_one hne, mul_zero]
  have rhs : ∑ u : (ZMod l)ˣ, χ u ^ 2 * Bsum ψ j u =
      (Fintype.card (ZMod l)ˣ : ℂ) * gaussSum χ ψ ^ 2 := by
    simp_rw [Bsum_gauss_general j d hd hd0 χ hχ ψ hψ, mul_add, mul_one, Finset.sum_add_distrib,
      hsum0, zero_add, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl key, Finset.sum_ite_eq' (Ico 1 d) 1,
      if_pos (mem_Ico.mpr ⟨le_rfl, by omega⟩)]
  have hg : gaussSum χ ψ ≠ 0 := by
    intro h
    have := gaussSum_mul_gaussSum_eq_card hχ1 hψ
    rw [h, zero_mul] at this
    have hl' : (Fintype.card (ZMod l) : ℂ) ≠ 0 := by
      rw [ZMod.card]; exact_mod_cast hl.out.ne_zero
    exact hl' this.symm
  have hcard : (Fintype.card (ZMod l)ˣ : ℂ) ≠ 0 := by
    rw [ZMod.card_units]
    exact Nat.cast_ne_zero.mpr (by have := hl.out.two_le; omega)
  have h0 : (Fintype.card (ZMod l)ˣ : ℂ) * gaussSum χ ψ ^ 2 = 0 := rhs.symm.trans lhs
  rcases mul_eq_zero.mp h0 with h | h
  · exact hcard h
  · exact hg (pow_eq_zero_iff (by norm_num) |>.mp h)

/-- **Proposition 5, non-constancy for odd `j`**: if `j` is odd and `gcd(j, ℓ − 1) > 1`, then
`B^{(j)}(ℓ; ·)` is not constant (no character hypothesis). -/
theorem Bsum_not_const_odd (j : ℕ) (hj : Odd j) (hd1 : 1 < Nat.gcd j (l - 1))
    (ψ : AddChar (ZMod l) ℂ) (hψ : ψ.IsPrimitive) :
    ∃ u v : (ZMod l)ˣ, Bsum ψ j u ≠ Bsum ψ j v := by
  obtain ⟨χ, hχ⟩ := exists_chi_order (l := l) (Nat.gcd_dvd_right j (l - 1)) (gcd_pred_pos j)
  exact Bsum_not_const_general j _ rfl hd1 (hj.of_dvd_nat (Nat.gcd_dvd_left j (l - 1))) χ hχ ψ hψ

end GaussGeneral

/-! ## Proposition 4: the level `ℓ²` for `j = ℓ` -/

section Teichmuller

variable {l : ℕ} [hl : Fact l.Prime] [NeZero (l ^ 2)]

lemma l_sq_zero : (l : ZMod (l ^ 2)) ^ 2 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

lemma l_mul_eq_zero_iff (a : ZMod (l ^ 2)) :
    (l : ZMod (l ^ 2)) * a = 0 ↔ (ZMod.castHom (dvd_pow_self l two_ne_zero) (ZMod l)) a = 0 := by
  rw [← ZMod.natCast_zmod_val a, map_natCast, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff,
    ZMod.natCast_eq_zero_iff]
  constructor
  · intro h
    exact (Nat.mul_dvd_mul_iff_left hl.out.pos).mp (by rw [← pow_two]; exact h)
  · intro h
    have := Nat.mul_dvd_mul_left l h
    rwa [← pow_two] at this

lemma sq_eq_zero_of_l_mul {a : ZMod (l ^ 2)} (h : (l : ZMod (l ^ 2)) * a = 0) : a ^ 2 = 0 := by
  rw [← ZMod.natCast_zmod_val a, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h
  have h' : l * l ∣ l * a.val := by rw [← pow_two]; exact h
  obtain ⟨c, hc⟩ := (Nat.mul_dvd_mul_iff_left hl.out.pos).mp h'
  rw [← ZMod.natCast_zmod_val a, hc, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff, mul_pow]
  exact Dvd.intro _ rfl

/-- Fermat modulo `ℓ`, written in `ZMod ℓ²`: `ℓ (z^ℓ − z) = 0`. -/
lemma l_mul_pow_sub (z : ZMod (l ^ 2)) : (l : ZMod (l ^ 2)) * (z ^ l - z) = 0 := by
  rw [l_mul_eq_zero_iff, map_sub, map_pow, ZMod.pow_card, sub_self]

lemma one_add_pow_of_sq_eq_zero {R : Type*} [CommRing R] {a : R} (ha : a ^ 2 = 0) (n : ℕ) :
    (1 + a) ^ n = 1 + n * a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    push_cast
    linear_combination (n : R) * ha

/-- `ℓ (c − 1) = 0 ↔ c^ℓ = 1` in `ZMod ℓ²`. -/
lemma l_mul_sub_one_iff (c : ZMod (l ^ 2)) : (l : ZMod (l ^ 2)) * (c - 1) = 0 ↔ c ^ l = 1 := by
  constructor
  · intro h
    have := one_add_pow_of_sq_eq_zero (sq_eq_zero_of_l_mul h) l
    rw [show (1 : ZMod (l ^ 2)) + (c - 1) = c by ring] at this
    rw [this, h, add_zero]
  · intro h
    have := l_mul_pow_sub c
    rw [h] at this
    linear_combination -this

lemma units_pow_totient (v : (ZMod (l ^ 2))ˣ) : v ^ (l * (l - 1)) = 1 := by
  have h : v ^ Nat.totient (l ^ 2) = 1 := ZMod.pow_totient v
  rw [Nat.totient_prime_pow hl.out (by norm_num)] at h
  simpa using h

lemma units_pow_l_mul_l (v : (ZMod (l ^ 2))ˣ) : v ^ (l * l) = v ^ l := by
  have e : l * l = l + l * (l - 1) := by
    rw [Nat.mul_sub_one, Nat.add_sub_of_le (Nat.le_mul_self l)]
  rw [e, pow_add, units_pow_totient, mul_one]

/-- Localization of a Kloosterman sum modulo `ℓ²`: averaging `x ↦ x(1 + ℓy)` over `y` keeps only
the `x` with `ℓ(mx − x⁻¹) = 0`. -/
lemma kloost_local (ψ : AddChar (ZMod (l ^ 2)) ℂ) (hψ : ψ.IsPrimitive) (m : ZMod (l ^ 2)) :
    kloost ψ m 1 = ∑ x : (ZMod (l ^ 2))ˣ,
      if (l : ZMod (l ^ 2)) * (m * (x : ZMod (l ^ 2)) - ((x⁻¹ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2))) = 0 then
        ψ (m * (x : ZMod (l ^ 2)) + ((x⁻¹ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2))) else 0 := by
  set h : ZMod (l ^ 2) := (l : ZMod (l ^ 2)) with hh
  have hh2 : h * h = 0 := by rw [← pow_two]; exact l_sq_zero
  have hunit : ∀ y : ZMod (l ^ 2), IsUnit (1 + h * y) := by
    intro y
    refine IsUnit.of_mul_eq_one (1 - h * y) ?_
    linear_combination (-(y ^ 2)) * hh2
  have hshift : ∀ y : ZMod (l ^ 2), kloost ψ m 1 = ∑ x : (ZMod (l ^ 2))ˣ,
      ψ (m * (x : ZMod (l ^ 2)) + ((x⁻¹ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2))) *
        ψ (y * (h * (m * (x : ZMod (l ^ 2)) - ((x⁻¹ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2))))) := by
    intro y
    have hinv : (((hunit y).unit⁻¹ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2)) = 1 - h * y := by
      apply Units.inv_eq_of_mul_eq_one_right
      rw [IsUnit.unit_spec]
      linear_combination (-(y ^ 2)) * hh2
    have e1 : kloost ψ m 1 = ∑ x : (ZMod (l ^ 2))ˣ,
        ψ (m * (((x * (hunit y).unit : (ZMod (l ^ 2))ˣ)) : ZMod (l ^ 2)) +
          1 * ((((x * (hunit y).unit)⁻¹ : (ZMod (l ^ 2))ˣ)) : ZMod (l ^ 2))) :=
      (Fintype.sum_equiv (Equiv.mulRight (hunit y).unit) _ _ (fun x => rfl)).symm
    rw [e1]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← AddChar.map_add_eq_mul]
    congr 1
    rw [mul_inv_rev, Units.val_mul, Units.val_mul, hinv, IsUnit.unit_spec]
    ring
  have hsum : (Fintype.card (ZMod (l ^ 2)) : ℂ) * kloost ψ m 1 =
      (Fintype.card (ZMod (l ^ 2)) : ℂ) * ∑ x : (ZMod (l ^ 2))ˣ,
        (if h * (m * (x : ZMod (l ^ 2)) - ((x⁻¹ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2))) = 0 then
          ψ (m * (x : ZMod (l ^ 2)) + ((x⁻¹ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2))) else 0) := by
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
      Finset.sum_congr rfl (fun y _ => hshift y), Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum, AddChar.sum_mulShift _ hψ]
    split_ifs <;> simp [Finset.card_univ, mul_comm]
  have hc : (Fintype.card (ZMod (l ^ 2)) : ℂ) ≠ 0 := by
    rw [ZMod.card]; exact_mod_cast NeZero.ne (l ^ 2)
  exact mul_left_cancel₀ hc hsum

lemma pow_aux (b w : (ZMod (l ^ 2))ˣ) : (b ^ l * w) ^ l = (b * w) ^ l := by
  rw [mul_pow, mul_pow, ← pow_mul, units_pow_l_mul_l]

/-- The localization condition, after `x = u⁻¹v`, is `(b v²)^ℓ = 1`. -/
lemma cond_iff (u b v : (ZMod (l ^ 2))ˣ) :
    (l : ZMod (l ^ 2)) * ((u : ZMod (l ^ 2)) ^ 2 * (b : ZMod (l ^ 2)) ^ l *
        ((u⁻¹ * v : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2)) -
        (((u⁻¹ * v)⁻¹ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2))) = 0 ↔ (b * v ^ 2) ^ l = 1 := by
  have hU := Units.mul_inv u
  have hV := Units.mul_inv v
  have e : (l : ZMod (l ^ 2)) * ((u : ZMod (l ^ 2)) ^ 2 * (b : ZMod (l ^ 2)) ^ l *
        ((u⁻¹ * v : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2)) -
        (((u⁻¹ * v)⁻¹ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2))) =
      ((u * v⁻¹ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2)) *
        ((l : ZMod (l ^ 2)) * (((b ^ l * v ^ 2 : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2)) - 1)) := by
    simp only [mul_inv_rev, inv_inv, Units.val_mul, Units.val_pow_eq_pow_val]
    linear_combination ((l : ZMod (l ^ 2)) * (u : ZMod (l ^ 2)) * (b : ZMod (l ^ 2)) ^ l *
      (v : ZMod (l ^ 2))) * hU -
      ((l : ZMod (l ^ 2)) * (u : ZMod (l ^ 2)) * (b : ZMod (l ^ 2)) ^ l *
      (v : ZMod (l ^ 2))) * hV
  rw [e, Units.mul_right_eq_zero, l_mul_sub_one_iff, ← Units.val_pow_eq_pow_val, Units.val_eq_one,
    pow_aux]

/-- On the localized locus the phase is `2u (v^ℓ)⁻¹`. -/
lemma val_eq (u b v : (ZMod (l ^ 2))ˣ) (h : (b * v ^ 2) ^ l = 1) :
    (u : ZMod (l ^ 2)) ^ 2 * (b : ZMod (l ^ 2)) ^ l * ((u⁻¹ * v : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2)) +
      (((u⁻¹ * v)⁻¹ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2)) =
    2 * (u : ZMod (l ^ 2)) * (((v ^ l)⁻¹ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2)) := by
  set w : (ZMod (l ^ 2))ˣ := (v ^ l)⁻¹ with hw
  -- `b^ℓ = w²`
  have hbl : b ^ l = w ^ 2 := by
    have h1 : b ^ l * (v ^ l) ^ 2 = 1 := by
      rw [← h, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 l]
    rw [eq_inv_of_mul_eq_one_left h1, hw, inv_pow]
  -- `k = v w` has `k^ℓ = 1`, hence `(k − 1)² = 0`
  have hkl : (v * w) ^ l = 1 := by
    rw [mul_pow, hw, inv_pow, ← pow_mul, units_pow_l_mul_l, mul_inv_cancel]
  have hK : ((v : ZMod (l ^ 2)) * (w : ZMod (l ^ 2)) - 1) ^ 2 = 0 := by
    apply sq_eq_zero_of_l_mul
    rw [l_mul_sub_one_iff, ← Units.val_mul, ← Units.val_pow_eq_pow_val, hkl, Units.val_one]
  have hB : (b : ZMod (l ^ 2)) ^ l = (w : ZMod (l ^ 2)) ^ 2 := by
    rw [← Units.val_pow_eq_pow_val, hbl, Units.val_pow_eq_pow_val]
  have hU := Units.mul_inv u
  have hV := Units.mul_inv v
  simp only [mul_inv_rev, inv_inv, Units.val_mul]
  linear_combination ((u : ZMod (l ^ 2)) ^ 2 * ((u⁻¹ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2)) *
      (v : ZMod (l ^ 2))) * hB +
    ((u : ZMod (l ^ 2)) * (w : ZMod (l ^ 2)) ^ 2 * (v : ZMod (l ^ 2))) * hU +
    ((u : ZMod (l ^ 2)) * ((v⁻¹ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2))) * hK -
    ((u : ZMod (l ^ 2)) * (w : ZMod (l ^ 2)) ^ 2 * (v : ZMod (l ^ 2)) -
      2 * (u : ZMod (l ^ 2)) * (w : ZMod (l ^ 2))) * hV

/-- Reindexing a sum over units by `x = a v`. Stated with `f (a * v)` on the right, so that the
substitution is made uniformly, decidability instances included. -/
lemma sum_mulLeft_reindex {M : Type*} [AddCommMonoid M] (a : (ZMod (l ^ 2))ˣ)
    (f : (ZMod (l ^ 2))ˣ → M) : ∑ x, f x = ∑ v, f (a * v) :=
  (Fintype.sum_equiv (Equiv.mulLeft a) (fun v => f (a * v)) f (fun _ => rfl)).symm

/-- `Σ_b S(u² b^ℓ, 1; ℓ²) = #{b : b^ℓ = 1} · Σ_v ψ(2u (v^ℓ)⁻¹)`. -/
theorem Bsum_teich_aux (ψ : AddChar (ZMod (l ^ 2)) ℂ) (hψ : ψ.IsPrimitive) (u : (ZMod (l ^ 2))ˣ) :
    Bsum ψ l u = (#{b : (ZMod (l ^ 2))ˣ | b ^ l = 1} : ℂ) *
      ∑ v : (ZMod (l ^ 2))ˣ, ψ (2 * (u : ZMod (l ^ 2)) * (((v ^ l)⁻¹ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2))) := by
  unfold Bsum
  simp_rw [kloost_local ψ hψ]
  have hre : ∀ b : (ZMod (l ^ 2))ˣ, (∑ x : (ZMod (l ^ 2))ˣ,
      if (l : ZMod (l ^ 2)) * ((u : ZMod (l ^ 2)) ^ 2 * (b : ZMod (l ^ 2)) ^ l * (x : ZMod (l ^ 2)) -
          ((x⁻¹ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2))) = 0 then
        ψ ((u : ZMod (l ^ 2)) ^ 2 * (b : ZMod (l ^ 2)) ^ l * (x : ZMod (l ^ 2)) +
          ((x⁻¹ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2))) else 0) =
      ∑ v : (ZMod (l ^ 2))ˣ, if (b * v ^ 2) ^ l = 1 then
        ψ (2 * (u : ZMod (l ^ 2)) * (((v ^ l)⁻¹ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2))) else 0 := by
    intro b
    conv_lhs => rw [sum_mulLeft_reindex u⁻¹]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hc : (b * v ^ 2) ^ l = 1
    · simp only [if_pos hc]
      split_ifs with h1
      · rw [val_eq u b v hc]
      · exact absurd ((cond_iff u b v).mpr hc) h1
    · simp only [if_neg hc]
      split_ifs with h1
      · exact absurd ((cond_iff u b v).mp h1) hc
      · rfl
  rw [Finset.sum_congr rfl (fun b _ => hre b), Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  congr 1
  norm_cast
  refine Finset.card_nbij' (fun b => b * v ^ 2) (fun b => b * (v ^ 2)⁻¹) ?_ ?_ ?_ ?_
  · intro b hb
    simpa using hb
  · intro b hb
    simpa using hb
  · intro b _
    simp
  · intro b _
    simp

lemma sq_l_mul_cast (w : ℕ) : ((l * w : ℕ) : ZMod (l ^ 2)) ^ 2 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, mul_pow]
  exact Dvd.intro _ rfl

/-- `#{b ∈ (ZMod ℓ²)ˣ : b^ℓ = 1} = ℓ` for an odd prime `ℓ`. -/
lemma card_pow_l_eq_one (hl2 : l ≠ 2) : #{b : (ZMod (l ^ 2))ˣ | b ^ l = 1} = l := by
  apply le_antisymm
  · have := ZMod.isCyclic_units_of_prime_pow l hl.out hl2 2
    exact IsCyclic.card_pow_eq_one_le hl.out.pos
  · have hu : ∀ w : ℕ, IsUnit (1 + ((l * w : ℕ) : ZMod (l ^ 2))) := by
      intro w
      refine IsUnit.of_mul_eq_one (1 - ((l * w : ℕ) : ZMod (l ^ 2))) ?_
      linear_combination -(sq_l_mul_cast (l := l) w)
    calc l = #(range l) := (card_range l).symm
      _ ≤ #{b : (ZMod (l ^ 2))ˣ | b ^ l = 1} := by
        refine Finset.card_le_card_of_injOn (fun w => (hu w).unit) ?_ ?_
        · intro w _
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
          ext
          rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one,
            one_add_pow_of_sq_eq_zero (sq_l_mul_cast w) l, ← Nat.cast_mul,
            (ZMod.natCast_eq_zero_iff (l * (l * w)) (l ^ 2)).mpr ⟨w, by ring⟩, add_zero]
        · intro a ha b hb hab
          have ha' : a < l := by simpa using ha
          have hb' : b < l := by simpa using hb
          have h1 := congrArg Units.val hab
          simp only [IsUnit.unit_spec, add_right_inj] at h1
          rw [ZMod.natCast_eq_natCast_iff',
            Nat.mod_eq_of_lt (show l * a < l ^ 2 by nlinarith [hl.out.pos]),
            Nat.mod_eq_of_lt (show l * b < l ^ 2 by nlinarith [hl.out.pos])] at h1
          exact Nat.eq_of_mul_eq_mul_left hl.out.pos h1

/-- The Teichmüller subgroup `H = {r : r^{ℓ−1} = 1}` of `(ZMod ℓ²)ˣ`. -/
def teichH (l : ℕ) [NeZero (l ^ 2)] : Finset (ZMod (l ^ 2))ˣ := {r | r ^ (l - 1) = 1}

lemma rl_eq (r : (ZMod (l ^ 2))ˣ) (hr : r ^ (l - 1) = 1) : r ^ l = r := by
  have := hl.out.one_lt
  calc r ^ l = r ^ ((l - 1) + 1) := by congr 1; omega
    _ = r := by rw [pow_succ r (l - 1), hr, one_mul]

/-- `v ↦ v^ℓ` maps onto `H` with fibres of size `#{b : b^ℓ = 1}`. -/
lemma sum_pow_l {M : Type*} [AddCommMonoid M] (F : (ZMod (l ^ 2))ˣ → M) :
    ∑ v : (ZMod (l ^ 2))ˣ, F (v ^ l) =
      #{b : (ZMod (l ^ 2))ˣ | b ^ l = 1} • ∑ r ∈ teichH l, F r := by
  have hmaps : ∀ v ∈ (univ : Finset (ZMod (l ^ 2))ˣ), v ^ l ∈ teichH l := by
    intro v _
    simp only [teichH, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← pow_mul, units_pow_totient]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr1 : r ^ (l - 1) = 1 := by simpa [teichH] using hr
  rw [Finset.sum_congr rfl (g := fun _ => F r) (fun v hv => by rw [(Finset.mem_filter.mp hv).2]),
    Finset.sum_const]
  congr 1
  refine Finset.card_nbij' (fun v => v * r⁻¹) (fun b => b * r) ?_ ?_ ?_ ?_
  · intro v hv
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
    rw [mul_pow, hv, inv_pow, rl_eq r hr1, mul_inv_cancel]
  · intro b hb
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb ⊢
    rw [mul_pow, hb, one_mul, rl_eq r hr1]
  · intro v _
    simp
  · intro b _
    simp

/-- **Proposition 4 for `j = ℓ` an odd prime**: `Σ_b S(u² b^ℓ, 1; ℓ²) = ℓ² Σ_{r ∈ H} ψ(2ur)`,
i.e. `B^{(ℓ)}(ℓ²; u) = (ℓ/(ℓ−1)) Σ_{r ∈ H} cos(4π r u/ℓ²)` for `ψ = e(·/ℓ²)`. -/
theorem Bsum_teich (hl2 : l ≠ 2) (ψ : AddChar (ZMod (l ^ 2)) ℂ) (hψ : ψ.IsPrimitive)
    (u : (ZMod (l ^ 2))ˣ) :
    Bsum ψ l u = (l : ℂ) ^ 2 * ∑ r ∈ teichH l, ψ (2 * (u : ZMod (l ^ 2)) * (r : ZMod (l ^ 2))) := by
  rw [Bsum_teich_aux ψ hψ u]
  have hinv : ∑ v : (ZMod (l ^ 2))ˣ, ψ (2 * (u : ZMod (l ^ 2)) * (((v ^ l)⁻¹ : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2))) =
      ∑ v : (ZMod (l ^ 2))ˣ, ψ (2 * (u : ZMod (l ^ 2)) * ((v ^ l : (ZMod (l ^ 2))ˣ) : ZMod (l ^ 2))) :=
    Fintype.sum_equiv (Equiv.inv _) _ _ (fun v => by simp [inv_pow])
  rw [hinv, sum_pow_l (fun r : (ZMod (l ^ 2))ˣ => ψ (2 * (u : ZMod (l ^ 2)) * (r : ZMod (l ^ 2)))),
    card_pow_l_eq_one hl2, nsmul_eq_mul]
  ring

lemma isUnit_of_pow_pred {x : ZMod (l ^ 2)} (hx : x ^ (l - 1) = 1) : IsUnit x := by
  have hl2 := hl.out.two_le
  refine IsUnit.of_mul_eq_one (x ^ (l - 2)) ?_
  rw [← pow_succ', show l - 2 + 1 = l - 1 by omega, hx]

/-- `H`, read in `ZMod ℓ²`: the sum over `teichH` is the sum over `{x : x^{ℓ−1} = 1}`. -/
lemma sum_teichH_eq (f : ZMod (l ^ 2) → ℂ) :
    ∑ r ∈ teichH l, f (r : ZMod (l ^ 2)) =
      ∑ x ∈ (univ.filter fun x : ZMod (l ^ 2) => x ^ (l - 1) = 1), f x := by
  have hl1 : l - 1 ≠ 0 := by have := hl.out.two_le; omega
  refine Finset.sum_nbij' (fun r => (r : ZMod (l ^ 2)))
    (fun x => if h : IsUnit x then h.unit else 1) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    simp only [teichH, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    rw [← Units.val_pow_eq_pow_val, hr, Units.val_one]
  · intro x hx
    simp only [teichH, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [dif_pos (isUnit_of_pow_pred hx)]
    ext
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, hx, Units.val_one]
  · intro r _
    simp only [dif_pos r.isUnit]
    ext
    simp
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [dif_pos (isUnit_of_pow_pred hx), IsUnit.unit_spec]
  · intro r _
    rfl

end Teichmuller

/-! ## The case `j = 5` -/

section Five

instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by decide⟩

variable {l : ℕ} [hl : Fact l.Prime]

/-- `B^{(5)}(ℓ; u) = 1/(ℓ − 1)` for `ℓ ≢ 1 (mod 5)`. -/
theorem B5_coprime (h5 : ¬ 5 ∣ l - 1) (ψ : AddChar (ZMod l) ℂ) (hψ : ψ.IsPrimitive)
    (u : (ZMod l)ˣ) : Bsum ψ 5 u = 1 :=
  Bsum_coprime_general 5 ((Nat.Prime.coprime_iff_not_dvd fact_prime_five.out).mpr h5) ψ hψ u

/-- `B5_prime_one_mod_five`: for `ℓ ≡ 1 (mod 5)` and `χ` of order `5`,
`φ(ℓ) B^{(5)}(ℓ; u) = 1 + Σ_{k=1}^{4} (χᵏ)⁻¹(u²) g(χᵏ)²`. -/
theorem B5_prime_one_mod_five (h5 : 5 ∣ l - 1) (χ : MulChar (ZMod l) ℂ) (hχ : orderOf χ = 5)
    (ψ : AddChar (ZMod l) ℂ) (hψ : ψ.IsPrimitive) (u : (ZMod l)ˣ) :
    Bsum ψ 5 u = 1 + ∑ k ∈ Ico 1 5, (χ ^ k)⁻¹ ((u : ZMod l) ^ 2) * gaussSum (χ ^ k) ψ ^ 2 :=
  Bsum_gauss_general 5 5 (Nat.gcd_eq_left h5).symm (by norm_num) χ hχ ψ hψ u

/-- For `ℓ ≡ 1 (mod 5)`, `B^{(5)}(ℓ; ·)` is not constant. -/
theorem B5_not_const (h5 : 5 ∣ l - 1) (ψ : AddChar (ZMod l) ℂ) (hψ : ψ.IsPrimitive) :
    ∃ u v : (ZMod l)ˣ, Bsum ψ 5 u ≠ Bsum ψ 5 v :=
  Bsum_not_const_odd 5 (by decide) (by rw [Nat.gcd_eq_left h5]; norm_num) ψ hψ

/-- **`B5_twentyfive`**: `Σ_b S(u² b⁵, 1; 25) = 25 (ψ(2u) + ψ(−2u) + ψ(14u) + ψ(−14u))`.
With `ψ = e(·/25)`: `B^{(5)}(25; u) = (5/2)(cos(4πu/25) + cos(22πu/25))`. -/
theorem B5_twentyfive (ψ : AddChar (ZMod (5 ^ 2)) ℂ) (hψ : ψ.IsPrimitive)
    (u : (ZMod (5 ^ 2))ˣ) :
    Bsum ψ 5 u = 25 * (ψ (2 * (u : ZMod (5 ^ 2))) + ψ (-(2 * (u : ZMod (5 ^ 2)))) + ψ (14 * (u : ZMod (5 ^ 2))) +
      ψ (-(14 * (u : ZMod (5 ^ 2))))) := by
  rw [Bsum_teich (by norm_num) ψ hψ u, sum_teichH_eq (l := 5) (fun x => ψ (2 * (u : ZMod (5 ^ 2)) * x))]
  have hH : (univ.filter fun x : ZMod (5 ^ 2) => x ^ (5 - 1) = 1) = {1, 7, 18, 24} := by decide
  rw [hH, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have h18 : 2 * (u : ZMod (5 ^ 2)) * 18 = -(14 * (u : ZMod (5 ^ 2))) := by
    have : (36 : ZMod (5 ^ 2)) = -14 := by decide
    linear_combination (u : ZMod (5 ^ 2)) * this
  have h24 : 2 * (u : ZMod (5 ^ 2)) * 24 = -(2 * (u : ZMod (5 ^ 2))) := by
    have : (48 : ZMod (5 ^ 2)) = -2 := by decide
    linear_combination (u : ZMod (5 ^ 2)) * this
  have h7 : 2 * (u : ZMod (5 ^ 2)) * 7 = 14 * (u : ZMod (5 ^ 2)) := by ring
  have h1 : 2 * (u : ZMod (5 ^ 2)) * 1 = 2 * (u : ZMod (5 ^ 2)) := by ring
  rw [h18, h24, h7, h1]
  push_cast
  ring

/-- **`B5_125_eq_zero`**: `B^{(5)}(125; ·) = 0`. -/
theorem B5_125_eq_zero (ψ : AddChar (ZMod (5 ^ 3)) ℂ) (hψ : ψ.IsPrimitive)
    (u : (ZMod (5 ^ 3))ˣ) : Bsum ψ 5 u = 0 :=
  Bsum_vanish_general 5 5 (by norm_num) 3 (by rw [padicValNat_self]) (by norm_num) ψ hψ u

end Five

end OddMurmurations
