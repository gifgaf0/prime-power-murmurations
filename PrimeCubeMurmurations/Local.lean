import PrimeCubeMurmurations.Imports

/-!
# Prime-cube murmurations: the local layer

Formal versions of the finite-algebra statements of
M. Gifford, *Murmurations of Hecke eigenvalues at prime cubes in the weight aspect* (2026).

Additive characters are arbitrary `ψ : AddChar (ZMod q) R` with values in a commutative ring;
the paper's statements are the case `R = ℂ`, `ψ x = e(x/q)`.

* `Nq`, `hyperbola`: Lemma 1 (`N_q(t² − 4B) = #{α mod q : α(t − α) = B}`), for every `q ≥ 1`.
* `kloost`, `kloost_unit_left`: `S(m, n; q)` and `S(u, n; q) = S(un, 1; q)` for a unit `u`.
* `fourier_count`: the computation behind Lemma 2: the `u`-th Fourier coefficient of
  `t ↦ Σ_{b unit} #{α : α(t − α) = b^j}` is `Σ_b S(u, u b^j; q)`, for every `q` and every `u`;
  at a unit `u` it is `Σ_b S(u² b^j, 1; q) = φ(q) B(q; u)` (`fourier_count_unit`).
-/

open Finset

namespace CubeMurmurations

/-! ## Lemma 1: the hyperbola count -/

/-- `Nq q D = #{x mod 2q : x² ≡ D (mod 4q)}` (Zagier's `N_q(Δ)`; the same definition as in the
prime-squares formalization). -/
def Nq (q : ℕ) (D : ℤ) : ℕ :=
  ((Finset.range (2 * q)).filter (fun x : ℕ => ((x : ℤ) ^ 2 - D) % (4 * (q : ℤ)) = 0)).card


/-- If `4 ∣ x² − t²` then `x ≡ t (mod 2)`. -/
lemma two_dvd_sub_of_four_dvd {x t : ℤ} (h : (4 : ℤ) ∣ x ^ 2 - t ^ 2) : (2 : ℤ) ∣ t - x := by
  rcases Int.even_or_odd (t - x) with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨k, by omega⟩
  · exfalso
    obtain ⟨m, hm⟩ := h
    obtain ⟨X, hX⟩ : ∃ X : ℤ, 2 * X = 1 :=
      ⟨2 * m - 2 * k ^ 2 - 2 * k + 2 * t * k + t,
        by linear_combination (-1 : ℤ) * hm - (x + t - 2 * k - 1) * hk⟩
    omega

/-- From `4q ∣ x² − (t² − 4B)`: `t − x = 2a` with `a(t − a) ≡ B (mod q)`. -/
lemma half_of_mem {q : ℕ} {t B x : ℤ} (h : (4 * (q : ℤ)) ∣ x ^ 2 - (t ^ 2 - 4 * B)) :
    ∃ a : ℤ, t - x = 2 * a ∧ (a : ZMod q) * ((t : ZMod q) - a) = (B : ZMod q) := by
  have h4 : (4 : ℤ) ∣ x ^ 2 - t ^ 2 := by
    have h1 := dvd_trans (dvd_mul_right 4 (q : ℤ)) h
    have h2 : x ^ 2 - t ^ 2 = (x ^ 2 - (t ^ 2 - 4 * B)) - 4 * B := by ring
    rw [h2]; exact dvd_sub h1 (dvd_mul_right 4 B)
  obtain ⟨a, ha⟩ := two_dvd_sub_of_four_dvd h4
  refine ⟨a, ha, ?_⟩
  obtain ⟨m, hm⟩ := h
  have hx : x = t - 2 * a := by linear_combination -ha
  have key : 4 * (a * (t - a) - B) = 4 * ((q : ℤ) * (-m)) := by
    rw [hx] at hm; linear_combination (-1 : ℤ) * hm
  have key' := mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) key
  have hz : (((a * (t - a) - B : ℤ)) : ZMod q) = 0 := by
    rw [key']; push_cast; simp
  push_cast at hz
  exact sub_eq_zero.mp hz

/-- **Lemma 1** (hyperbola count). For every `q ≥ 1` and all integers `t, B`,
`N_q(t² − 4B) = #{α mod q : α(t − α) ≡ B}`. In the paper `B = b^j` with `b` a unit. -/
theorem hyperbola (q : ℕ) [NeZero q] (t B : ℤ) :
    Nq q (t ^ 2 - 4 * B) = #{α : ZMod q | α * ((t : ZMod q) - α) = (B : ZMod q)} := by
  have hq : (0 : ℤ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h2q : (0 : ℤ) < 2 * q := by linarith
  unfold Nq
  refine Finset.card_nbij' (fun x : ℕ => ((((t - x) / 2 : ℤ)) : ZMod q))
    (fun α => ((t - 2 * (α.val : ℤ)) % (2 * q)).toNat) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hx
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    obtain ⟨a, ha, hα⟩ := half_of_mem (Int.dvd_of_emod_eq_zero hx.2)
    rw [ha, Int.mul_ediv_cancel_left _ two_ne_zero]
    exact hα
  · intro α hα
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hα
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
    have hy0 : 0 ≤ (t - 2 * (α.val : ℤ)) % (2 * q) := Int.emod_nonneg _ h2q.ne'
    have hy1 : (t - 2 * (α.val : ℤ)) % (2 * q) < 2 * q := Int.emod_lt_of_pos _ h2q
    rw [Int.toNat_of_nonneg hy0]
    refine ⟨by omega, ?_⟩
    have hv : (((α.val : ℤ)) : ZMod q) = α := by simp
    have hdvd : (q : ℤ) ∣ (α.val : ℤ) * (t - α.val) - B := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      rw [ZMod.natCast_zmod_val, hα, sub_self]
    obtain ⟨m, hm⟩ := hdvd
    have hy := Int.emod_def (t - 2 * (α.val : ℤ)) (2 * q)
    apply Int.emod_eq_zero_of_dvd
    refine ⟨-m - ((t - 2 * (α.val : ℤ)) / (2 * q)) * (t - 2 * (α.val : ℤ)) +
      q * ((t - 2 * (α.val : ℤ)) / (2 * q)) ^ 2, ?_⟩
    rw [hy]
    linear_combination (-4 : ℤ) * hm
  · intro x hx
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hx
    obtain ⟨a, ha, -⟩ := half_of_mem (Int.dvd_of_emod_eq_zero hx.2)
    simp only
    rw [ha, Int.mul_ediv_cancel_left _ two_ne_zero, ZMod.val_intCast]
    have e : t - 2 * (a % q) = (x : ℤ) + 2 * q * (a / q) := by
      have := Int.emod_def a q
      linear_combination ha - 2 * this
    rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) (by omega)]
    simp
  · intro α _
    simp only
    have hy0 : 0 ≤ (t - 2 * (α.val : ℤ)) % (2 * q) := Int.emod_nonneg _ h2q.ne'
    rw [Int.toNat_of_nonneg hy0]
    have hy := Int.emod_def (t - 2 * (α.val : ℤ)) (2 * q)
    have e : t - (t - 2 * (α.val : ℤ)) % (2 * q) =
        2 * ((α.val : ℤ) + q * ((t - 2 * (α.val : ℤ)) / (2 * q))) := by
      linear_combination -hy
    rw [e, Int.mul_ediv_cancel_left _ two_ne_zero]
    push_cast
    simp

/-! ## Kloosterman sums and the Fourier coefficients of the local count (Lemma 2) -/

section Kloosterman

variable {R : Type*} [CommRing R] {q : ℕ} [NeZero q]

/-- The Kloosterman sum `S_ψ(m, n; q) = Σ_{x unit} ψ(m x + n x⁻¹)`. -/
def kloost (ψ : AddChar (ZMod q) R) (m n : ZMod q) : R :=
  ∑ x : (ZMod q)ˣ, ψ (m * x + n * ((x⁻¹ : (ZMod q)ˣ) : ZMod q))

lemma kloost_swap (ψ : AddChar (ZMod q) R) (m n : ZMod q) : kloost ψ m n = kloost ψ n m := by
  unfold kloost
  exact Fintype.sum_equiv (Equiv.inv _) _ _ (fun x => by simp only [Equiv.inv_apply, inv_inv]; rw [add_comm])

/-- `S(u, n; q) = S(un, 1; q)` for a unit `u`. -/
lemma kloost_unit_left (ψ : AddChar (ZMod q) R) (u : (ZMod q)ˣ) (n : ZMod q) :
    kloost ψ u n = kloost ψ ((u : ZMod q) * n) 1 := by
  rw [kloost_swap ψ _ 1]
  unfold kloost
  refine Fintype.sum_equiv (Equiv.mulLeft u) _ _ (fun x => ?_)
  simp only [Equiv.coe_mulLeft, mul_inv_rev, Units.val_mul]
  congr 1
  linear_combination (-(n * ((x⁻¹ : (ZMod q)ˣ) : ZMod q))) * Units.mul_inv u

/-- The local count `Σ_{b unit} #{α mod q : α(t − α) = b^j}`; by Lemma 1 this is
`Σ_b N_q(t² − 4b^j) = φ(q) ν_t(q)`. -/
def cnt (j : ℕ) (t : ZMod q) : ℕ :=
  ∑ b : (ZMod q)ˣ, #{α : ZMod q | α * (t - α) = (b : ZMod q) ^ j}

/-- The local count in terms of `N_q`, for an integer `t` and units `b` lifted to integers. -/
lemma cnt_eq_Nq (j : ℕ) (t : ℤ) :
    cnt j (t : ZMod q) = ∑ b : (ZMod q)ˣ, Nq q (t ^ 2 - 4 * (((b : ZMod q).val : ℤ)) ^ j) := by
  unfold cnt
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hyperbola]
  push_cast
  simp

/-- The un-normalized twisted Kloosterman average `Σ_{b unit} S(u² b^j, 1; q) = φ(q) B(q; u)`. -/
def Bsum (ψ : AddChar (ZMod q) R) (j : ℕ) (u : ZMod q) : R :=
  ∑ b : (ZMod q)ˣ, kloost ψ (u ^ 2 * (b : ZMod q) ^ j) 1

open Classical in
/-- A sum over `M` of a function supported on units is a sum over `Mˣ`. -/
lemma sum_dite_isUnit {M N : Type*} [CommMonoid M] [Fintype M] [Fintype Mˣ] [AddCommMonoid N]
    (f : Mˣ → N) :
    ∑ α : M, (if h : IsUnit α then f h.unit else 0) = ∑ x : Mˣ, f x := by
  symm
  refine Finset.sum_bij_ne_zero (fun x _ _ => (x : M)) (fun _ _ _ => mem_univ _)
    (fun x _ _ y _ _ h => Units.ext h) ?_ ?_
  · intro α _ hα
    by_cases h : IsUnit α
    · exact ⟨h.unit, mem_univ _, by simpa [h] using hα, h.unit_spec⟩
    · simp [h] at hα
  · intro x _ _
    simp [x.isUnit]

/-- One fibre of the Fourier computation: for a unit `c`,
`Σ_t #{α : α(t − α) = c} ψ(−ut) = S(u, uc; q)`. -/
lemma fourier_fiber (ψ : AddChar (ZMod q) R) (u : ZMod q) (c : (ZMod q)ˣ) :
    ∑ t : ZMod q, (#{α : ZMod q | α * (t - α) = c} : R) * ψ (-(u * t)) =
      kloost ψ u (u * c) := by
  have step1 : ∀ t : ZMod q, (#{α : ZMod q | α * (t - α) = c} : R) * ψ (-(u * t)) =
      ∑ α : ZMod q, if α * (t - α) = c then ψ (-(u * t)) else 0 := by
    intro t
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    split_ifs <;> simp
  simp_rw [step1]
  rw [Finset.sum_comm]
  have step2 : ∀ α : ZMod q, (∑ t : ZMod q, if α * (t - α) = c then ψ (-(u * t)) else 0) =
      if h : IsUnit α then
        ψ (-(u * ((h.unit : ZMod q) + ((h.unit⁻¹ : (ZMod q)ˣ) : ZMod q) * c))) else 0 := by
    intro α
    split_ifs with h
    · have hiff : ∀ t, α * (t - α) = c ↔ t = (h.unit : ZMod q) +
          ((h.unit⁻¹ : (ZMod q)ˣ) : ZMod q) * c := by
        intro t
        rw [h.unit_spec]
        constructor
        · intro ht
          have e : ((h.unit⁻¹ : (ZMod q)ˣ) : ZMod q) * (α * (t - α)) =
              ((h.unit⁻¹ : (ZMod q)ˣ) : ZMod q) * c := by rw [ht]
          rw [← mul_assoc, h.val_inv_mul, one_mul] at e
          linear_combination e
        · intro ht
          rw [ht, add_sub_cancel_left, ← mul_assoc, h.mul_val_inv, one_mul]
      simp_rw [hiff]
      rw [Finset.sum_ite_eq']
      simp only [mem_univ, ite_true, h.unit_spec]
    · refine Finset.sum_eq_zero fun t _ => ?_
      rw [ite_eq_right_iff.mpr]
      intro ht
      exfalso
      exact h (isUnit_of_mul_isUnit_left (ht ▸ c.isUnit))
  simp_rw [step2]
  calc _ = ∑ y : (ZMod q)ˣ, ψ (-(u * ((y : ZMod q) + ((y⁻¹ : (ZMod q)ˣ) : ZMod q) * c))) := by
        convert sum_dite_isUnit (fun y : (ZMod q)ˣ =>
          ψ (-(u * ((y : ZMod q) + ((y⁻¹ : (ZMod q)ˣ) : ZMod q) * c))))
    _ = _ := ?_
  unfold kloost
  refine Fintype.sum_equiv (Equiv.neg _) _ _ (fun y => ?_)
  simp only [Equiv.neg_apply, Units.val_neg, inv_neg]
  congr 1
  ring

/-- **The computation behind Lemma 2.** For every `q ≥ 1`, every `j` and every `u mod q`
(not only units), the `u`-th Fourier coefficient of the local count is
`Σ_t cnt(t) ψ(−ut) = Σ_{b unit} S(u, u b^j; q)`. -/
theorem fourier_count (ψ : AddChar (ZMod q) R) (j : ℕ) (u : ZMod q) :
    ∑ t : ZMod q, (cnt j t : R) * ψ (-(u * t)) =
      ∑ b : (ZMod q)ˣ, kloost ψ u (u * (b : ZMod q) ^ j) := by
  unfold cnt
  simp_rw [Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h := fourier_fiber ψ u (b ^ j)
  simp only [Units.val_pow_eq_pow_val] at h
  exact h

/-- At a unit frequency the coefficient is the twisted average:
`Σ_t cnt(t) ψ(−ut) = Σ_b S(u² b^j, 1; q) = φ(q) B(q; u)`. The twist `u²` comes from the
frequency entering both arguments of the Kloosterman sum. -/
theorem fourier_count_unit (ψ : AddChar (ZMod q) R) (j : ℕ) (u : (ZMod q)ˣ) :
    ∑ t : ZMod q, (cnt j t : R) * ψ (-((u : ZMod q) * t)) = Bsum ψ j u := by
  rw [fourier_count]
  unfold Bsum
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [kloost_unit_left]
  congr 1
  ring

/-- **Fourier inversion** (Lemma 2 at full level `q`): for a primitive `ψ`,
`q · cnt(t) = Σ_u ψ(ut) Σ_b S(u, u b^j; q)`. -/
theorem count_inversion [IsDomain R] (ψ : AddChar (ZMod q) R) (hψ : ψ.IsPrimitive)
    (j : ℕ) (t : ZMod q) :
    (q : R) * cnt j t =
      ∑ u : ZMod q, ψ (u * t) * ∑ b : (ZMod q)ˣ, kloost ψ u (u * (b : ZMod q) ^ j) := by
  simp_rw [← fourier_count, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ s : ZMod q, ∑ u : ZMod q, ψ (u * t) * ((cnt j s : R) * ψ (-(u * s))) =
      (cnt j s : R) * ∑ u : ZMod q, ψ (u * (t - s)) := by
    intro s
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_left_comm, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp_rw [h]
  have hsum : ∀ s : ZMod q, ∑ u : ZMod q, ψ (u * (t - s)) = if s = t then (q : R) else 0 := by
    intro s
    rw [AddChar.sum_mulShift (t - s) hψ, ZMod.card]
    by_cases hst : s = t
    · simp [hst]
    · simp [hst, sub_eq_zero, Ne.symm hst]
  simp_rw [hsum, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  simp [mul_comm]

end Kloosterman

end CubeMurmurations
