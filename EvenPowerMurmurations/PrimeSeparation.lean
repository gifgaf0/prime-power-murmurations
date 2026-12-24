import OddPowerMurmurations.GaussGeneral
import EvenPowerMurmurations.CyclotomicParity
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.PrimesCongruentOne

/-!
# Prime-level separation of `ν_j` and `ν_{j'}` when `v₂(j) < v₂(j') ≥ 2`

Let `ℓ` be a prime with `2^b ∣ ℓ − 1`, `b ≥ 2`, let `χ` be a character mod `ℓ` of exact order `2^b`
and `ε = χ^{2^{b−1}}` (the quadratic character). Write `Bsum(j; u) = Σ_{b unit} S(u² b^j, 1; ℓ)`.

* `inner_chiSq_Bsum` (any `χ`, any `ε` of order `2`, any `j ≠ 0`, any additive character `ψ`):
  `Σ_u χ(u)² Bsum(j; u) = (ℓ − 1) ([χ^j = 1] g(χ)² + [(χε)^j = 1] g(χε)²)`.
  Proof: `#{u : u² = z} = 1 + ε(z)` (`card_pow_roots`), so the `u`-sum becomes a `z`-sum against
  `χ + χε`; then `Σ_z φ(z) S(zw, 1) = φ⁻¹(w) g(φ)²` (`sum_chi_kloost`) and the `b`-sum is
  `(ℓ − 1)[φ^j = 1]` (`sum_inv_pow`). No cyclicity of the character group is needed.
* `low_val_ne_one`, `high_val_eq_one`: if `2^b ∤ j` both indicators vanish; if `2^b ∣ j'` both are `1`.
* `gauss_sq_pair`: `g(χ)² + g(χε)² = g(χ²) (J(χ,χ) + J(χε,χε))` (Mathlib's Gauss–Jacobi relation).
* `jacobi_pair`: `J(χ,χ) + J(χε,χε) = 2 Σ_{x ∈ T} χ(x(1 − x))`,
  `T = {x : x(1 − x) ≠ 0, ε(x(1 − x)) = 1}` (`Tset`).
* `Tset_card_odd`: `#T` is odd: `x ↦ 1 − x` is an involution of `T` whose only fixed point is `1/2`.
* `S_ne_zero`: the `T`-sum is a sum of `#T` (odd) `2^b`-th roots of unity, hence `≠ 0`
  (`sum_pow_ne_zero_of_odd_card`, step 1).
* **`Bsum_separate`**: `B^{(j)}(ℓ; ·) ≠ B^{(j')}(ℓ; ·)` on the units mod `ℓ`.
* `exists_prime_Bsum_separate`: such a prime exists (`Nat.exists_prime_gt_modEq_one`).
* `Bsum_separate_same_odd`: the case `j = 2^a m`, `j' = 2^b m`, `m` odd, `a < b`, `b ≥ 2`.

STATUS: compiled (Lean v4.36.0-rc1, Mathlib 64fa0ec); axioms `propext`, `Classical.choice`, `Quot.sound`. Formerly flagged names: `jacobiSum_mul_nontrivial`
(Gauss–Jacobi relation, used in `gauss_sq_pair`), the unfolding of `jacobiSum` in `jacobi_pair`,
`Finset.sum_involution` (argument order) in `Tset_card_odd`,
`Nat.even_pow`, `Nat.exists_prime_gt_modEq_one`, `Nat.dvd_of_mul_dvd_mul_left`.
-/

open Finset CubeMurmurations OddMurmurations

namespace EvenMurmurations

set_option linter.unusedSectionVars false
set_option linter.deprecated false

section Separation

variable {l : ℕ} [hl : Fact l.Prime]

/-! ## The `χ²`-coefficient of `Bsum(j; ·)` -/

/-- `Σ_{z unit} φ(z) S(z w, 1; ℓ) = φ⁻¹(w) g(φ)²` for every character `φ` and unit `w`. -/
lemma sum_chi_kloost (φ : MulChar (ZMod l) ℂ) (ψ : AddChar (ZMod l) ℂ) (w : (ZMod l)ˣ) :
    ∑ z : (ZMod l)ˣ, φ z * kloost ψ ((z : ZMod l) * w) 1 =
      φ⁻¹ (w : ZMod l) * gaussSum φ ψ ^ 2 := by
  calc ∑ z : (ZMod l)ˣ, φ z * kloost ψ ((z : ZMod l) * w) 1
      = ∑ x : (ZMod l)ˣ, ψ ((x⁻¹ : (ZMod l)ˣ) : ZMod l) *
          ∑ z : (ZMod l)ˣ, φ z * ψ (((w * x : (ZMod l)ˣ) : ZMod l) * z) := by
        unfold kloost
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
        rw [AddChar.map_add_eq_mul, one_mul, Units.val_mul,
          show (z : ZMod l) * w * x = (w : ZMod l) * x * z by ring]
        ring
    _ = ∑ x : (ZMod l)ˣ, ψ ((x⁻¹ : (ZMod l)ˣ) : ZMod l) *
          (φ⁻¹ ((w * x : (ZMod l)ˣ) : ZMod l) * gaussSum φ ψ) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 1
        rw [sum_units_chi φ (fun y => ψ (((w * x : (ZMod l)ˣ) : ZMod l) * y))]
        have := gaussSum_mulShift_eq φ ψ (w * x)
        unfold gaussSum at this
        simp only [AddChar.mulShift_apply] at this
        rw [this]
        unfold gaussSum
        rfl
    _ = φ⁻¹ (w : ZMod l) * gaussSum φ ψ * ∑ x : (ZMod l)ˣ,
          φ ((x⁻¹ : (ZMod l)ˣ) : ZMod l) * ψ ((x⁻¹ : (ZMod l)ˣ) : ZMod l) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Units.val_mul, map_mul, inv_apply_unit φ x]
        ring
    _ = φ⁻¹ (w : ZMod l) * gaussSum φ ψ ^ 2 := by
        rw [Fintype.sum_equiv (Equiv.inv (ZMod l)ˣ)
          (fun x => φ ((x⁻¹ : (ZMod l)ˣ) : ZMod l) * ψ ((x⁻¹ : (ZMod l)ˣ) : ZMod l))
          (fun x => φ x * ψ x) (fun x => rfl), sum_units_chi φ (fun y => ψ y)]
        unfold gaussSum
        ring

/-- Sorting a sum over `u` by the value of `u²`. -/
lemma sum_sq_fiber (G : (ZMod l)ˣ → ℂ) :
    ∑ u : (ZMod l)ˣ, G (u ^ 2) =
      ∑ y : (ZMod l)ˣ, (#{b : (ZMod l)ˣ | b ^ 2 = y} : ℂ) * G y := by
  rw [← Finset.sum_fiberwise univ (fun b : (ZMod l)ˣ => b ^ 2)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => G y) (fun b hb => by rw [(mem_filter.mp hb).2]),
    sum_const, nsmul_eq_mul]

open Classical in
/-- `Σ_{b unit} φ⁻¹(b^j) = (ℓ − 1) [φ^j = 1]`. -/
lemma sum_inv_pow (φ : MulChar (ZMod l) ℂ) {j : ℕ} (hj : j ≠ 0) :
    ∑ b : (ZMod l)ˣ, φ⁻¹ ((b : ZMod l) ^ j) =
      if φ ^ j = 1 then (Fintype.card (ZMod l)ˣ : ℂ) else 0 := by
  have hp : ∀ b : (ZMod l)ˣ, φ⁻¹ ((b : ZMod l) ^ j) = (φ⁻¹ ^ j) (b : ZMod l) := by
    intro b
    rw [map_pow, MulChar.pow_apply' _ hj]
  simp_rw [hp]
  split_ifs with h
  · have h1 : φ⁻¹ ^ j = 1 := by rw [inv_pow, h, inv_one]
    rw [h1]
    simp
  · have hne : φ⁻¹ ^ j ≠ 1 := by
      intro h1
      apply h
      rw [inv_pow] at h1
      exact inv_eq_one.mp h1
    have e := sum_units_chi (φ⁻¹ ^ j) (fun _ => (1 : ℂ))
    simp only [mul_one] at e
    rw [e]
    exact MulChar.sum_eq_zero_of_ne_one hne

open Classical in
/-- **The `χ²`-coefficient of `Bsum(j; ·)`**: for any characters `χ`, `ε` with `ε` of order `2`,
`Σ_u χ(u)² Bsum(j; u) = (ℓ − 1) ([χ^j = 1] g(χ)² + [(χε)^j = 1] g(χε)²)`. -/
theorem inner_chiSq_Bsum (χ ε : MulChar (ZMod l) ℂ) (hε : orderOf ε = 2) (h2 : 2 ∣ l - 1)
    (ψ : AddChar (ZMod l) ℂ) {j : ℕ} (hj : j ≠ 0) :
    ∑ u : (ZMod l)ˣ, χ u ^ 2 * Bsum ψ j u =
      (Fintype.card (ZMod l)ˣ : ℂ) *
        ((if χ ^ j = 1 then gaussSum χ ψ ^ 2 else 0) +
          (if (χ * ε) ^ j = 1 then gaussSum (χ * ε) ψ ^ 2 else 0)) := by
  have hd : 2 = Nat.gcd 2 (l - 1) := (Nat.gcd_eq_left h2).symm
  have hroots : ∀ y : (ZMod l)ˣ, (#{b : (ZMod l)ˣ | b ^ 2 = y} : ℂ) = 1 + ε y := by
    intro y
    rw [card_pow_roots 2 2 hd two_pos ε hε y, Finset.sum_range_succ, Finset.sum_range_one,
      pow_zero, pow_one]
  have step2 : ∀ b : (ZMod l)ˣ,
      ∑ u : (ZMod l)ˣ, χ u ^ 2 * kloost ψ ((u : ZMod l) ^ 2 * (b : ZMod l) ^ j) 1 =
        ∑ y : (ZMod l)ˣ, (χ y + (χ * ε) y) * kloost ψ ((y : ZMod l) * (b : ZMod l) ^ j) 1 := by
    intro b
    have e := sum_sq_fiber
      (fun y : (ZMod l)ˣ => χ y * kloost ψ ((y : ZMod l) * (b : ZMod l) ^ j) 1)
    simp only [Units.val_pow_eq_pow_val, map_pow] at e
    rw [e]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hroots y, MulChar.mul_apply]
    ring
  have step3 : ∀ b : (ZMod l)ˣ,
      ∑ y : (ZMod l)ˣ, (χ y + (χ * ε) y) * kloost ψ ((y : ZMod l) * (b : ZMod l) ^ j) 1 =
        χ⁻¹ ((b : ZMod l) ^ j) * gaussSum χ ψ ^ 2 +
          (χ * ε)⁻¹ ((b : ZMod l) ^ j) * gaussSum (χ * ε) ψ ^ 2 := by
    intro b
    have h1 := sum_chi_kloost χ ψ (b ^ j)
    have h2 := sum_chi_kloost (χ * ε) ψ (b ^ j)
    simp only [Units.val_pow_eq_pow_val] at h1 h2
    rw [← h1, ← h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  unfold Bsum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun b _ => step2 b),
    Finset.sum_congr rfl (fun b _ => step3 b), Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, sum_inv_pow χ hj, sum_inv_pow (χ * ε) hj]
  split_ifs <;> ring

/-! ## The indicators for `χ` of order `2^{c+1}` and `ε = χ^{2^c}` -/

/-- `ε = χ^{2^c}` has order `2`. -/
lemma eps_order (χ : MulChar (ZMod l) ℂ) {c : ℕ} (hχ : orderOf χ = 2 ^ (c + 1)) :
    orderOf (χ ^ 2 ^ c) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpos : 0 < 2 ^ c := by positivity
  apply orderOf_eq_prime
  · rw [← pow_mul, ← pow_succ, ← hχ, pow_orderOf_eq_one]
  · exact pow_ne_one_of_lt_orderOf (by positivity) (by rw [hχ, pow_succ]; omega)

/-- If `2^{c+1} ∤ j` (`c ≥ 1`), then `χ^j ≠ 1` and `(χε)^j ≠ 1`. -/
lemma low_val_ne_one (χ : MulChar (ZMod l) ℂ) {c : ℕ} (hc : 1 ≤ c)
    (hχ : orderOf χ = 2 ^ (c + 1)) {j : ℕ} (hj : ¬ 2 ^ (c + 1) ∣ j) :
    χ ^ j ≠ 1 ∧ (χ * χ ^ 2 ^ c) ^ j ≠ 1 := by
  constructor
  · intro h
    have h' := orderOf_dvd_of_pow_eq_one h
    rw [hχ] at h'
    exact hj h'
  · intro h
    have hodd : Odd (2 ^ c + 1) := Even.add_one (Nat.even_pow.mpr ⟨even_two, by omega⟩)
    have hcop : Nat.Coprime (2 ^ (c + 1)) (2 ^ c + 1) :=
      Nat.Coprime.pow_left _ (Nat.coprime_two_right.mpr hodd).symm
    have h' : χ ^ (j * (2 ^ c + 1)) = 1 := by
      rw [mul_comm, pow_mul, pow_succ', h]
    have h'' := orderOf_dvd_of_pow_eq_one h'
    rw [hχ] at h''
    exact hj (hcop.dvd_of_dvd_mul_right h'')

/-- If `2^{c+1} ∣ j`, then `χ^j = 1` and `(χε)^j = 1`. -/
lemma high_val_eq_one (χ : MulChar (ZMod l) ℂ) {c : ℕ} (hχ : orderOf χ = 2 ^ (c + 1))
    {j : ℕ} (hj : 2 ^ (c + 1) ∣ j) : χ ^ j = 1 ∧ (χ * χ ^ 2 ^ c) ^ j = 1 := by
  have h1 : χ ^ j = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, hχ]
    exact hj
  refine ⟨h1, ?_⟩
  rw [mul_pow, h1, one_mul, ← pow_mul, mul_comm, pow_mul, h1, one_pow]

/-! ## `g(χ)² + g(χε)² = 2 g(χ²) S` -/

/-- `g(χ)² + g(χε)² = g(χ²) (J(χ,χ) + J(χε,χε))` when `ε² = 1` and `χ² ≠ 1`. -/
lemma gauss_sq_pair (χ ε : MulChar (ZMod l) ℂ) (hε : ε * ε = 1) (hχ2 : χ * χ ≠ 1)
    (ψ : AddChar (ZMod l) ℂ) :
    gaussSum χ ψ ^ 2 + gaussSum (χ * ε) ψ ^ 2 =
      gaussSum (χ * χ) ψ * (jacobiSum χ χ + jacobiSum (χ * ε) (χ * ε)) := by
  have hsq : (χ * ε) * (χ * ε) = χ * χ := by
    rw [mul_mul_mul_comm, hε, mul_one]
  have hχε2 : (χ * ε) * (χ * ε) ≠ 1 := by rw [hsq]; exact hχ2
  rw [sq, sq, ← jacobiSum_mul_nontrivial hχ2 ψ, ← jacobiSum_mul_nontrivial hχε2 ψ, hsq]
  ring

open Classical in
/-- `T = {x : x(1 − x) ≠ 0, ε(x(1 − x)) = 1}`. -/
noncomputable def Tset (ε : MulChar (ZMod l) ℂ) : Finset (ZMod l) :=
  {x : ZMod l | x * (1 - x) ≠ 0 ∧ ε (x * (1 - x)) = 1}

/-- `J(χ,χ) + J(χε,χε) = 2 Σ_{x ∈ T} χ(x(1 − x))`. -/
lemma jacobi_pair (χ ε : MulChar (ZMod l) ℂ) (hε : orderOf ε = 2) :
    jacobiSum χ χ + jacobiSum (χ * ε) (χ * ε) = 2 * ∑ x ∈ Tset ε, χ (x * (1 - x)) := by
  unfold jacobiSum Tset
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [MulChar.mul_apply]
  have hv : χ x * χ (1 - x) = χ (x * (1 - x)) := (map_mul χ x (1 - x)).symm
  have hv' : ε x * ε (1 - x) = ε (x * (1 - x)) := (map_mul ε x (1 - x)).symm
  rw [show χ x * ε x * (χ (1 - x) * ε (1 - x)) = (χ x * χ (1 - x)) * (ε x * ε (1 - x)) by ring,
    hv, hv']
  split_ifs with h
  · rw [h.2]
    ring
  · by_cases h0 : x * (1 - x) = 0
    · rw [h0, MulChar.map_zero]
      ring
    · have hu : ε (x * (1 - x)) ^ 2 = 1 := by
        have := chi_pow_eq_one ε two_pos hε (Units.mk0 _ h0)
        rwa [Units.val_mk0] at this
      have hu' : ε (x * (1 - x)) * ε (x * (1 - x)) = 1 := by rw [← sq]; exact hu
      have h1 : ε (x * (1 - x)) ≠ 1 := fun h1 => h ⟨h0, h1⟩
      rcases mul_self_eq_one_iff.mp hu' with h2 | h2
      · exact absurd h2 h1
      · rw [h2]
        ring

/-- **`#T` is odd**: `x ↦ 1 − x` maps `T` to itself, and its only fixed point is `1/2 ∈ T`. -/
lemma Tset_card_odd (ε : MulChar (ZMod l) ℂ) (hε : orderOf ε = 2) (hl2 : l ≠ 2) :
    Odd (Tset ε).card := by
  have h2 : (2 : ZMod l) ≠ 0 := by
    intro h
    have h' : ((2 : ℤ) : ZMod l) = 0 := by exact_mod_cast h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
    have h'' : l ∣ 2 := by exact_mod_cast h'
    have hle := Nat.le_of_dvd two_pos h''
    have := hl.out.two_le
    omega
  obtain ⟨h, hh2⟩ : ∃ h : ZMod l, 2 * h = 1 := ⟨2⁻¹, mul_inv_cancel₀ h2⟩
  have hh0 : h ≠ 0 := by
    rintro rfl
    simp at hh2
  have h1h : 1 - h = h := by linear_combination -hh2
  have hmem : h ∈ Tset ε := by
    unfold Tset
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [h1h]
      exact mul_ne_zero hh0 hh0
    · rw [h1h, map_mul, ← sq]
      have := chi_pow_eq_one ε two_pos hε (Units.mk0 h hh0)
      rwa [Units.val_mk0] at this
  have hsymm : ∀ x ∈ Tset ε, 1 - x ∈ Tset ε := by
    intro x hx
    unfold Tset at hx ⊢
    rw [Finset.mem_filter] at hx ⊢
    rw [show (1 - x) * (1 - (1 - x)) = x * (1 - x) by ring]
    exact ⟨Finset.mem_univ _, hx.2⟩
  have hfix : ∀ x : ZMod l, 1 - x = x → x = h := by
    intro x hx
    linear_combination (-h) * hx - x * hh2
  have heven : (((Tset ε).erase h).card : ZMod 2) = 0 := by
    have hs := Finset.sum_involution (s := (Tset ε).erase h) (f := fun _ => (1 : ZMod 2))
      (fun x _ => 1 - x)
      (fun x _ => by show (1 : ZMod 2) + 1 = 0; decide)
      (fun x hx _ hx' => (Finset.mem_erase.mp hx).1 (hfix x hx'))
      (fun x hx => Finset.mem_erase.mpr
        ⟨fun h1 => (Finset.mem_erase.mp hx).1 (by linear_combination -h1 - hh2),
          hsymm x (Finset.mem_erase.mp hx).2⟩)
      (fun x _ => sub_sub_cancel 1 x)
    simpa using hs
  have hcard := Finset.card_erase_add_one hmem
  rw [← hcard]
  have hz : ((((Tset ε).erase h).card : ℤ) : ZMod 2) = 0 := by exact_mod_cast heven
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  have h2dvd : 2 ∣ ((Tset ε).erase h).card := by exact_mod_cast hz
  exact (even_iff_two_dvd.mpr h2dvd).add_one

/-- `#T` odd and every `χ(x(1 − x))`, `x ∈ T`, a `2^{c+1}`-th root of unity: the sum is not `0`. -/
lemma S_ne_zero (χ ε : MulChar (ZMod l) ℂ) {c : ℕ} (hχ : orderOf χ = 2 ^ (c + 1))
    (hε : orderOf ε = 2) (hl2 : l ≠ 2) : ∑ x ∈ Tset ε, χ (x * (1 - x)) ≠ 0 := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ (2 ^ (c + 1)) :=
    ⟨_, Complex.isPrimitiveRoot_exp (2 ^ (c + 1)) (pow_ne_zero _ two_ne_zero)⟩
  have hk : ∀ x : ZMod l, ∃ k : ℕ, x * (1 - x) ≠ 0 → ζ ^ k = χ (x * (1 - x)) := by
    intro x
    by_cases h0 : x * (1 - x) = 0
    · exact ⟨0, fun h => absurd h0 h⟩
    · have hpow : χ (x * (1 - x)) ^ 2 ^ (c + 1) = 1 := by
        have := chi_pow_eq_one χ (by positivity) hχ (Units.mk0 _ h0)
        rwa [Units.val_mk0] at this
      obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hpow
      exact ⟨i, fun _ => hi⟩
  choose k hk using hk
  have hS : ∑ x ∈ Tset ε, χ (x * (1 - x)) = ∑ x ∈ Tset ε, ζ ^ k x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    unfold Tset at hx
    exact (hk x (Finset.mem_filter.mp hx).2.1).symm
  rw [hS]
  exact sum_pow_ne_zero_of_odd_card hζ (Tset ε) k (Tset_card_odd ε hε hl2)

/-- `g(φ) ≠ 0` for a nontrivial `φ` and a primitive `ψ`. -/
lemma gaussSum_ne_zero' (φ : MulChar (ZMod l) ℂ) (hφ : φ ≠ 1) (ψ : AddChar (ZMod l) ℂ)
    (hψ : ψ.IsPrimitive) : gaussSum φ ψ ≠ 0 := by
  intro h
  have := gaussSum_mul_gaussSum_eq_card hφ hψ
  rw [h, zero_mul] at this
  have hl' : (Fintype.card (ZMod l) : ℂ) ≠ 0 := by
    rw [ZMod.card]; exact_mod_cast hl.out.ne_zero
  exact hl' this.symm

/-! ## The separation theorem -/

/-- **Prime-level separation**: if `b ≥ 2`, `2^b ∣ ℓ − 1`, `2^b ∤ j` and `2^b ∣ j'`, then
`B^{(j)}(ℓ; ·) ≠ B^{(j')}(ℓ; ·)` on the units mod `ℓ`. The `χ²`-coefficient of `Bsum(j; ·)` is `0`,
that of `Bsum(j'; ·)` is `(ℓ − 1) · 2 g(χ²) S ≠ 0`. -/
theorem Bsum_separate {b : ℕ} (hb : 2 ≤ b) (hdvd : 2 ^ b ∣ l - 1)
    (ψ : AddChar (ZMod l) ℂ) (hψ : ψ.IsPrimitive) {j j' : ℕ} (hj0 : j ≠ 0) (hj'0 : j' ≠ 0)
    (hj : ¬ 2 ^ b ∣ j) (hj' : 2 ^ b ∣ j') :
    ∃ u : (ZMod l)ˣ, Bsum ψ j u ≠ Bsum ψ j' u := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  have hc : 1 ≤ c := by omega
  have h4 : 4 ≤ 2 ^ (c + 1) := by
    calc (4 : ℕ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (c + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨χ, hχ⟩ := exists_chi_order (l := l) hdvd (by positivity)
  have hε : orderOf (χ ^ 2 ^ c) = 2 := eps_order χ hχ
  have h2 : 2 ∣ l - 1 := (dvd_pow_self 2 (by omega : c + 1 ≠ 0)).trans hdvd
  have hl2 : l ≠ 2 := by
    rintro rfl
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hlow := inner_chiSq_Bsum χ (χ ^ 2 ^ c) hε h2 ψ hj0
  have hhigh := inner_chiSq_Bsum χ (χ ^ 2 ^ c) hε h2 ψ hj'0
  obtain ⟨hA, hB⟩ := low_val_ne_one χ hc hχ hj
  obtain ⟨hA', hB'⟩ := high_val_eq_one χ hχ hj'
  rw [if_neg hA, if_neg hB, add_zero, mul_zero] at hlow
  rw [if_pos hA', if_pos hB'] at hhigh
  have hχ2 : χ * χ ≠ 1 := by
    rw [← sq]
    exact pow_ne_one_of_lt_orderOf two_ne_zero (by rw [hχ]; omega)
  have hεε : χ ^ 2 ^ c * χ ^ 2 ^ c = 1 := by
    rw [← sq, ← pow_mul, ← pow_succ, ← hχ, pow_orderOf_eq_one]
  have hpair := gauss_sq_pair χ (χ ^ 2 ^ c) hεε hχ2 ψ
  have hjac := jacobi_pair χ (χ ^ 2 ^ c) hε
  have hS := S_ne_zero χ (χ ^ 2 ^ c) hχ hε hl2
  have hg := gaussSum_ne_zero' (χ * χ) hχ2 ψ hψ
  have hcard : (Fintype.card (ZMod l)ˣ : ℂ) ≠ 0 := by
    rw [ZMod.card_units]
    exact Nat.cast_ne_zero.mpr (by have := hl.out.two_le; omega)
  have hne : ∑ u : (ZMod l)ˣ, χ u ^ 2 * Bsum ψ j' u ≠ 0 := by
    rw [hhigh, hpair, hjac]
    exact mul_ne_zero hcard (mul_ne_zero hg (mul_ne_zero two_ne_zero hS))
  by_contra hall
  push Not at hall
  have hsum : ∑ u : (ZMod l)ˣ, χ u ^ 2 * Bsum ψ j' u = ∑ u : (ZMod l)ˣ, χ u ^ 2 * Bsum ψ j u :=
    Finset.sum_congr rfl fun u _ => by rw [hall u]
  exact hne (hsum.trans hlow)

end Separation

/-- A prime `ℓ ≡ 1 (mod 2^b)` exists (Mathlib's cyclotomic Dirichlet special case). -/
lemma exists_prime_two_pow_dvd (b : ℕ) : ∃ l : ℕ, l.Prime ∧ 2 ^ b ∣ l - 1 := by
  obtain ⟨l, hlp, -, hmod⟩ := Nat.exists_prime_gt_modEq_one 0 (pow_ne_zero b two_ne_zero)
  exact ⟨l, hlp, (Nat.modEq_iff_dvd' hlp.one_le).mp hmod.symm⟩

/-- **Separation at some prime level**: for `b ≥ 2`, `2^b ∤ j`, `2^b ∣ j'`, there is a prime `ℓ`
at which `B^{(j)}(ℓ; ·) ≠ B^{(j')}(ℓ; ·)` for every primitive additive character. -/
theorem exists_prime_Bsum_separate {b : ℕ} (hb : 2 ≤ b) {j j' : ℕ} (hj0 : j ≠ 0)
    (hj'0 : j' ≠ 0) (hj : ¬ 2 ^ b ∣ j) (hj' : 2 ^ b ∣ j') :
    ∃ l : ℕ, ∃ _ : Fact l.Prime, ∀ ψ : AddChar (ZMod l) ℂ, ψ.IsPrimitive →
      ∃ u : (ZMod l)ˣ, Bsum ψ j u ≠ Bsum ψ j' u := by
  obtain ⟨l, hlp, hdvd⟩ := exists_prime_two_pow_dvd b
  have : Fact l.Prime := ⟨hlp⟩
  exact ⟨l, this, fun ψ hψ => Bsum_separate hb hdvd ψ hψ hj0 hj'0 hj hj'⟩

/-- **The equal-odd-part case** `j = 2^a m`, `j' = 2^b m` (`m` odd, `a < b`, `b ≥ 2`): this is the only
case where supports do not already separate `ν_j` and `ν_{j'}` (e.g. `4` vs `8`, `12` vs `24`). -/
theorem Bsum_separate_same_odd {a b m : ℕ} (hm : Odd m) (hab : a < b) (hb : 2 ≤ b) :
    ∃ l : ℕ, ∃ _ : Fact l.Prime, ∀ ψ : AddChar (ZMod l) ℂ, ψ.IsPrimitive →
      ∃ u : (ZMod l)ˣ, Bsum ψ (2 ^ a * m) u ≠ Bsum ψ (2 ^ b * m) u := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hm
    omega
  refine exists_prime_Bsum_separate hb (mul_ne_zero (by positivity) hm0)
    (mul_ne_zero (by positivity) hm0) ?_ (dvd_mul_right _ _)
  intro h
  have h1 : 2 ^ a * 2 ∣ 2 ^ a * m := by
    rw [← pow_succ]
    exact (pow_dvd_pow 2 (Nat.succ_le_of_lt hab)).trans h
  have h2 : 2 ∣ m := Nat.dvd_of_mul_dvd_mul_left (by positivity) h1
  exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr h2)

end EvenMurmurations
