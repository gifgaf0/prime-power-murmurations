import EvenPowerMurmurations.CurveFour
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Int.GCD

/-!
# The gcd collapse of the curves `Y² = t² − 4X^j`

Part of `EvenPowerMurmurations` for the merged paper's section "Structure of the Euler factors".

* `card_pow_eq_gcd`: in any finite commutative group `G`, for every `c`,
  `#{x : x^j = c} = #{x : x^d = c}` with `d = gcd(j, |G|)`. The kernels coincide
  (`pow_eq_one_iff_gcd`), the images coincide (Bezout, `exists_pow_eq_of_gcd`), and every nonempty
  fibre is a translate of the kernel (`card_fibre_eq_card_ker`). No cyclicity is needed.
* `card_pow_eq_gcd_zmod`: the same in `ZMod ℓ` (zero included), with `d = gcd(j, ℓ − 1)`.
* **`card_curve_gcd`**: `#{(X, Y) : Y² = t² − 4X^j} = #{(X, Y) : Y² = t² − 4X^d}` in `ZMod ℓ`,
  for every `t` and every `j ≥ 1`.
* `even_gcd_iff`: for odd `ℓ`, `d` is even exactly when `j` is, so the two smooth models also have
  the same number of points at infinity (`1` or `1 + χ₋₄(ℓ)`), and `a_ℓ(C_j, t) = a_ℓ(C_d, t)`.

-/

open Finset

namespace EvenMurmurations

set_option linter.unusedSectionVars false

section Group

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

/-- `x^j = 1 ↔ x^{gcd(j, |G|)} = 1`. -/
lemma pow_eq_one_iff_gcd (j : ℕ) (x : G) :
    x ^ j = 1 ↔ x ^ Nat.gcd j (Fintype.card G) = 1 := by
  constructor
  · intro h
    exact pow_gcd_eq_one.mpr ⟨h, pow_card_eq_one⟩
  · intro h
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_left j (Fintype.card G)
    calc x ^ j = (x ^ Nat.gcd j (Fintype.card G)) ^ k := by rw [← pow_mul, ← hk]
      _ = 1 := by rw [h, one_pow]

/-- Every `gcd(j, |G|)`-th power is a `j`-th power (Bezout). -/
lemma exists_pow_eq_of_gcd (j : ℕ) (x : G) :
    ∃ y : G, y ^ j = x ^ Nat.gcd j (Fintype.card G) := by
  have hn : x ^ Fintype.card G = 1 := pow_card_eq_one
  have key : x ^ ((Nat.gcd j (Fintype.card G) : ℕ) : ℤ) =
      (x ^ Nat.gcdA j (Fintype.card G)) ^ (j : ℤ) := by
    rw [Nat.gcd_eq_gcd_ab j (Fintype.card G), zpow_add, mul_comm (j : ℤ), zpow_mul,
      zpow_mul x ((Fintype.card G : ℕ) : ℤ), zpow_natCast x (Fintype.card G), hn, one_zpow, mul_one]
  refine ⟨x ^ Nat.gcdA j (Fintype.card G), ?_⟩
  simp only [zpow_natCast] at key
  exact key.symm

/-- A nonempty fibre of `x ↦ x^m` is a translate of its kernel. -/
lemma card_fibre_eq_card_ker (m : ℕ) {c x0 : G} (h : x0 ^ m = c) :
    #{x : G | x ^ m = c} = #{x : G | x ^ m = 1} := by
  refine Finset.card_nbij' (fun x => x * x0⁻¹) (fun z => z * x0) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    rw [mul_pow, hx, inv_pow, ← h, mul_inv_cancel]
  · intro z hz
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hz ⊢
    rw [mul_pow, hz, one_mul, h]
  · intro x _
    exact inv_mul_cancel_right x x0
  · intro z _
    exact mul_inv_cancel_right z x0

/-- **gcd collapse in a finite commutative group**: `#{x : x^j = c} = #{x : x^d = c}`,
`d = gcd(j, |G|)`. -/
theorem card_pow_eq_gcd (j : ℕ) (c : G) :
    #{x : G | x ^ j = c} = #{x : G | x ^ Nat.gcd j (Fintype.card G) = c} := by
  have hdj : Nat.gcd j (Fintype.card G) ∣ j := Nat.gcd_dvd_left _ _
  have hker : #{x : G | x ^ j = 1} = #{x : G | x ^ Nat.gcd j (Fintype.card G) = 1} := by
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact pow_eq_one_iff_gcd j x
  by_cases hc : ∃ x0 : G, x0 ^ Nat.gcd j (Fintype.card G) = c
  · obtain ⟨x0, hx0⟩ := hc
    obtain ⟨y0, hy0⟩ := exists_pow_eq_of_gcd j x0
    rw [card_fibre_eq_card_ker j (hy0.trans hx0), card_fibre_eq_card_ker _ hx0, hker]
  · push Not at hc
    have h1 : ∀ x : G, x ^ j ≠ c := by
      intro x hx
      apply hc (x ^ (j / Nat.gcd j (Fintype.card G)))
      rw [← pow_mul, Nat.div_mul_cancel hdj]
      exact hx
    rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x _ => h1 x),
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x _ => hc x)]

end Group

section ZModL

variable {l : ℕ} [hl : Fact l.Prime]

/-- For `c ≠ 0`, the solutions of `x^m = c` in `ZMod ℓ` are the unit solutions. -/
lemma card_pow_units (m : ℕ) (hm : 0 < m) {c : ZMod l} (hc : c ≠ 0) :
    #{x : ZMod l | x ^ m = c} = #{u : (ZMod l)ˣ | u ^ m = Units.mk0 c hc} := by
  symm
  refine Finset.card_nbij' (fun u => (u : ZMod l))
    (fun x => if h : x = 0 then 1 else Units.mk0 x h) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu ⊢
    have := congrArg Units.val hu
    simpa using this
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [zero_pow hm.ne'] at hx
      exact hc hx.symm
    rw [dite_eq_right hx0]
    ext
    simpa using hx
  · intro u _
    simp only [dite_eq_right u.ne_zero, Units.mk0_val]
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [zero_pow hm.ne'] at hx
      exact hc hx.symm
    simp only [dite_eq_right hx0, Units.val_mk0]

/-- **gcd collapse in `ZMod ℓ`**: `#{x : x^j = c} = #{x : x^d = c}`, `d = gcd(j, ℓ − 1)`. -/
theorem card_pow_eq_gcd_zmod {j : ℕ} (hj : 0 < j) (c : ZMod l) :
    #{x : ZMod l | x ^ j = c} = #{x : ZMod l | x ^ Nat.gcd j (l - 1) = c} := by
  have hd : 0 < Nat.gcd j (l - 1) := Nat.gcd_pos_of_pos_left _ hj
  by_cases hc : c = 0
  · subst hc
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pow_eq_zero_iff hj.ne',
      pow_eq_zero_iff hd.ne']
  · rw [card_pow_units j hj hc, card_pow_units _ hd hc]
    have h := card_pow_eq_gcd j (Units.mk0 c hc)
    rw [ZMod.card_units] at h
    exact h

/-- **The curves `Y² = t² − 4X^j` and `Y² = t² − 4X^{gcd(j, ℓ−1)}` have the same number of affine
points over `𝔽_ℓ`**, for every `t` and every `j ≥ 1`. -/
theorem card_curve_gcd {j : ℕ} (hj : 0 < j) (t : ZMod l) :
    #{p : ZMod l × ZMod l | p.2 ^ 2 = t ^ 2 - 4 * p.1 ^ j} =
      #{p : ZMod l × ZMod l | p.2 ^ 2 = t ^ 2 - 4 * p.1 ^ Nat.gcd j (l - 1)} := by
  have key : ∀ e : ℕ, #{p : ZMod l × ZMod l | p.2 ^ 2 = t ^ 2 - 4 * p.1 ^ e} =
      ∑ v : ZMod l, #{x : ZMod l | x ^ e = v} * #{y : ZMod l | y ^ 2 = t ^ 2 - 4 * v} := by
    intro e
    have h : #{p : ZMod l × ZMod l | p.2 ^ 2 = t ^ 2 - 4 * p.1 ^ e} =
        ∑ x : ZMod l, #{y : ZMod l | y ^ 2 = t ^ 2 - 4 * x ^ e} := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      simp_rw [Finset.card_filter]
    rw [h, ← Finset.sum_fiberwise univ (fun x : ZMod l => x ^ e)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => #{y : ZMod l | y ^ 2 = t ^ 2 - 4 * v})
      (fun x hx => by rw [(Finset.mem_filter.mp hx).2]), Finset.sum_const, smul_eq_mul]
  rw [key j, key (Nat.gcd j (l - 1))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [card_pow_eq_gcd_zmod hj v]

/-- For odd `ℓ`, `gcd(j, ℓ − 1)` is even exactly when `j` is. -/
lemma even_gcd_iff (hl2 : l ≠ 2) {j : ℕ} : Even (Nat.gcd j (l - 1)) ↔ Even j := by
  have h2 : 2 ∣ l - 1 := by
    rcases hl.out.eq_two_or_odd' with h | ⟨k, hk⟩
    · exact absurd h hl2
    · exact ⟨k, by omega⟩
  constructor
  · intro h
    exact even_iff_two_dvd.mpr ((even_iff_two_dvd.mp h).trans (Nat.gcd_dvd_left _ _))
  · intro h
    exact even_iff_two_dvd.mpr (Nat.dvd_gcd (even_iff_two_dvd.mp h) h2)

end ZModL

end EvenMurmurations
