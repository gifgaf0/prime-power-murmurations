import PrimeCubeMurmurations.Global

/-!
# Theorem D: the local factors at `ℓ ≥ 5`

* `Eloc_of_dvd`: for a prime `ℓ ≠ 3` dividing `t`, `E_ℓ(t) = (1 − ℓ⁻²)⁻¹`.
* `cnt_add_two`: for a prime `ℓ ≥ 5` not dividing `t`, the local count is
  `(ℓ − 1) ν_t(ℓ) = #{(X, Y) ∈ F_ℓ² : Y² = X³ + 16t²} − 2`, via `X = −4b`, `Y = 4(2α − t)`.
* `Eloc_curve`: with `a_ℓ(t) = ℓ − #{(X, Y) : Y² = X³ + 16t²}` (the trace of Frobenius of
  `E_t : Y² = X³ + 16t²`), `E_ℓ(t) = 1 − (a_ℓ(t) ℓ + 1)/((ℓ² − 1)(ℓ − 1))`.
-/

open Finset

namespace CubeMurmurations

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable (p : ℕ) [hp : Fact p.Prime]

lemma Rn_one_of_dvd (t : ℤ) (ht : (p : ℤ) ∣ t) : Rn p 3 1 t = 1 := by
  have : Fact (p ^ 1).Prime := ⟨by rw [pow_one]; exact hp.out⟩
  have h0 : (t : ZMod (p ^ 1)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [pow_one]; exact ht
  unfold Rn Rsum
  rw [h0]
  simp only [mul_zero, AddChar.map_zero_eq_one, mul_one]
  rw [sum_Bsum_prime (l := p ^ 1) _ (ZMod.isPrimitive_stdAddChar _), pow_one,
    Nat.totient_prime hp.out, Nat.cast_sub hp.out.one_lt.le, Nat.cast_one]
  have : (p : ℂ) - 1 ≠ 0 := by
    have := hp.out.one_lt
    intro h; have h' : (p : ℂ) = 1 := by linear_combination h
    norm_cast at h'; omega
  exact div_self this

lemma Eloc_eq_of_ne_three (t : ℤ) (h3 : p ≠ 3) : Eloc p t = 1 + Gt p 1 * Rn p 3 1 t := by
  have hC := (theoremC_cubes p t).tsum_eq
  unfold Eloc
  rw [hC]
  simp only [h3, if_false]
  rw [show Icc 1 1 = {1} by decide, Finset.sum_singleton]

/-- `E_ℓ(t) = (1 − ℓ⁻²)⁻¹` for a prime `ℓ ≠ 3` with `ℓ | t`. -/
theorem Eloc_of_dvd (t : ℤ) (h3 : p ≠ 3) (ht : (p : ℤ) ∣ t) :
    Eloc p t = (1 - ((p : ℂ)⁻¹) ^ 2)⁻¹ := by
  rw [Eloc_eq_of_ne_three p t h3, Rn_one_of_dvd p t ht, mul_one]
  have hp1 : 1 - ((p : ℂ)⁻¹) ^ 2 ≠ 0 := by
    have : ((p : ℂ)⁻¹) ^ 2 ≠ 1 := by
      intro h
      have h2 : ‖((p : ℂ)⁻¹) ^ 2‖ = 1 := by rw [h, norm_one]
      rw [norm_pow, norm_inv, Complex.norm_natCast] at h2
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
      have : ((p : ℝ)⁻¹) ^ 2 ≤ (1 / 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith) 2
      linarith
    exact sub_ne_zero.mpr (Ne.symm this)
  unfold Gt
  rw [show 2 * 1 = 2 by norm_num]
  generalize ((p : ℂ)⁻¹) ^ 2 = y at hp1 ⊢
  field_simp
  ring

/-- The number of affine points of `Y² = X³ + 16t²` over `F_ℓ`. -/
noncomputable def curvePoints (t : ℤ) : ℕ :=
  #{q : ZMod (p ^ 1) × ZMod (p ^ 1) | q.2 ^ 2 = q.1 ^ 3 + 16 * (t : ZMod (p ^ 1)) ^ 2}

/-- `a_ℓ(t) = ℓ − #E_t(F_ℓ)_aff`, the trace of Frobenius of `E_t : Y² = X³ + 16t²`. -/
noncomputable def aCurve (t : ℤ) : ℤ := (p : ℤ) - curvePoints p t

lemma natCast_ne_zero_of_lt (h5 : 5 ≤ p) (n : ℕ) (hn0 : 0 < n) (hn : n < 5) :
    ((n : ℕ) : ZMod (p ^ 1)) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff, pow_one]
  intro h
  have := Nat.le_of_dvd hn0 h
  omega

/-- `(ℓ − 1) ν_t(ℓ) + 2` is the number of affine points of `E_t` over `F_ℓ`, for `ℓ ≥ 5`, `ℓ ∤ t`. -/
theorem cnt_add_two (h5 : 5 ≤ p) (t : ℤ) (ht : ¬ (p : ℤ) ∣ t) :
    cnt (q := p ^ 1) 3 (t : ZMod (p ^ 1)) + 2 = curvePoints p t := by
  have : Fact (p ^ 1).Prime := ⟨by rw [pow_one]; exact hp.out⟩
  set T : ZMod (p ^ 1) := (t : ZMod (p ^ 1)) with hTdef
  have hT : T ≠ 0 := by
    intro h
    apply ht
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd t (p ^ 1)).mp h
    push_cast at this; rwa [pow_one] at this
  have h2 : (2 : ZMod (p ^ 1)) ≠ 0 := by
    have := natCast_ne_zero_of_lt p h5 2 (by norm_num) (by norm_num); simpa using this
  have h4 : (4 : ZMod (p ^ 1)) ≠ 0 := by
    have := natCast_ne_zero_of_lt p h5 4 (by norm_num) (by norm_num); simpa using this
  have h8 : (8 : ZMod (p ^ 1)) ≠ 0 := by
    rw [show (8 : ZMod (p ^ 1)) = 2 * 4 by norm_num]; exact mul_ne_zero h2 h4
  -- the count as pairs
  have hcnt : cnt (q := p ^ 1) 3 T =
      #{q : ZMod (p ^ 1) × (ZMod (p ^ 1))ˣ | q.1 * (T - q.1) = (q.2 : ZMod (p ^ 1)) ^ 3} := by
    unfold cnt
    symm
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  -- split the points by `X = 0`
  unfold curvePoints
  rw [← hTdef, ← Finset.card_filter_add_card_filter_not
    (s := univ.filter (fun q : ZMod (p ^ 1) × ZMod (p ^ 1) => q.2 ^ 2 = q.1 ^ 3 + 16 * T ^ 2))
    (fun q => q.1 ≠ 0), Finset.filter_filter, Finset.filter_filter]
  congr 1
  · rw [hcnt]
    refine Finset.card_nbij' (fun q => (-4 * (q.2 : ZMod (p ^ 1)), 4 * (2 * q.1 - T)))
      (fun q => ((q.2 / 4 + T) / 2, if h : q.1 = 0 then 1 else Units.mk0 (-q.1 / 4) (by
        intro h0; apply h; field_simp at h0; linear_combination -h0))) ?_ ?_ ?_ ?_
    · intro q hq
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq ⊢
      refine ⟨by linear_combination (-64) * hq, ?_⟩
      exact mul_ne_zero (neg_ne_zero.mpr h4) q.2.ne_zero
    · intro q hq
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq ⊢
      obtain ⟨hq1, hq2⟩ := hq
      rw [dif_neg hq2, Units.val_mk0]
      field_simp
      linear_combination (-4) * hq1
    · intro q _
      simp only
      have hne : -4 * (q.2 : ZMod (p ^ 1)) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr h4) q.2.ne_zero
      rw [dif_neg hne]
      ext
      · simp only; field_simp; ring
      · simp only [Units.val_mk0]; field_simp
    · intro q hq
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq
      obtain ⟨-, hq2⟩ := hq
      simp only [dif_neg hq2, Units.val_mk0]
      ext
      · simp only; field_simp
      · simp only; field_simp; ring
  · have hset : univ.filter (fun q : ZMod (p ^ 1) × ZMod (p ^ 1) =>
        q.2 ^ 2 = q.1 ^ 3 + 16 * T ^ 2 ∧ ¬ q.1 ≠ 0) = {(0, 4 * T), (0, -(4 * T))} := by
      ext q
      simp only [mem_filter, mem_univ, true_and, not_not, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hq, hq0⟩
        rw [hq0] at hq
        have : (q.2 - 4 * T) * (q.2 + 4 * T) = 0 := by linear_combination hq
        rcases mul_eq_zero.mp this with h | h
        · left; ext; exact hq0; linear_combination h
        · right; ext; exact hq0; linear_combination h
      · rintro (rfl | rfl)
        · exact ⟨by ring, rfl⟩
        · exact ⟨by ring, rfl⟩
    rw [hset, Finset.card_pair]
    intro h
    have := congrArg Prod.snd h
    simp only at this
    have h8T : 8 * T = 0 := by linear_combination this
    exact mul_ne_zero h8 hT h8T

/-- **The local factor at `ℓ ∤ 6t`** via the CM curve `E_t : Y² = X³ + 16t²`:
`E_ℓ(t) = 1 − (a_ℓ(t) ℓ + 1)/((ℓ² − 1)(ℓ − 1))`. -/
theorem Eloc_curve (h5 : 5 ≤ p) (t : ℤ) (ht : ¬ (p : ℤ) ∣ t) :
    Eloc p t = 1 - ((aCurve p t : ℂ) * p + 1) / (((p : ℂ) ^ 2 - 1) * ((p : ℂ) - 1)) := by
  have h3 : p ≠ 3 := by omega
  rw [Eloc_eq_of_ne_three p t h3]
  -- `R_1 = p ν_1 − (p − 1)` from the recursion
  have hrec := ν_succ p 3 0 t
  rw [if_pos rfl, ν_zero, mul_one, zero_add, pow_one] at hrec
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hp1 : (p : ℂ) - 1 ≠ 0 := by
    intro h; have h' : (p : ℂ) = 1 := by linear_combination h
    norm_cast at h'; have := hp.out.one_lt; omega
  have hpp : (p : ℂ) ^ 2 - 1 ≠ 0 := by
    have : (p : ℂ) ^ 2 - 1 = ((p : ℂ) - 1) * ((p : ℂ) + 1) := by ring
    rw [this]
    refine mul_ne_zero hp1 ?_
    intro h; have h' : (p : ℂ) = -1 := by linear_combination h
    have := congrArg Complex.re h'; simp at this; linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  have hR : Rn p 3 1 t = (p : ℂ) * ν p 3 1 t - ((p : ℂ) - 1) := by
    rw [hrec]; field_simp; ring
  have hν : ν p 3 1 t = ((curvePoints p t : ℂ) - 2) / ((p : ℂ) - 1) := by
    unfold ν
    have hc := cnt_add_two p h5 t ht
    have hc' : (cnt (q := p ^ 1) 3 (t : ZMod (p ^ 1)) : ℂ) = (curvePoints p t : ℂ) - 2 := by
      rw [← hc]; push_cast; ring
    rw [hc', pow_one, Nat.totient_prime hp.out, Nat.cast_sub hp.out.one_lt.le, Nat.cast_one]
  rw [hR, hν]
  have hq : 1 - ((p : ℂ)⁻¹) ^ 2 ≠ 0 := by
    have e : 1 - ((p : ℂ)⁻¹) ^ 2 = ((p : ℂ) ^ 2 - 1) / (p : ℂ) ^ 2 := by field_simp
    rw [e]; exact div_ne_zero hpp (pow_ne_zero _ hp0)
  unfold Gt aCurve
  push_cast
  field_simp
  ring

end CubeMurmurations
