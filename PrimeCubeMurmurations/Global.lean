import PrimeCubeMurmurations.TheoremC
import PrimeCubeMurmurations.Gauss
import PrimeCubeMurmurations.ImportsD

/-!
# Theorem D: the global identity for `j = 3`

With `W(c, t) = G̃(c) R_c(t)`, `G̃(c) = c⁻² Π_{ℓ | c} (1 − ℓ⁻²)⁻¹` and
`R_c(t) = Σ_{u unit} B(c; u) e(ut/c)` (standard characters):

* `W_mul`: `W` is multiplicative in `c` (Theorem C's multiplicativity, with standard characters);
* `W_prime_pow_vanish`: `W(ℓᵏ, t) = 0` for `k ≥ 2` (`ℓ ≠ 3`) and `k ≥ 3` (`ℓ = 3`);
* `norm_W_prime_le`: `|W(ℓ, t)| ≤ 4 / ((ℓ − 1)√(ℓ − 1))` for `ℓ ≥ 5`, from the Gauss-sum formula
  (this replaces Hasse's bound);
* `sum_norm_W_le`: `Σ_{c ∈ u} |W(c, t)| ≤ C₀` for every finite set `u` and every `t`, with `C₀`
  independent of `t`;
* `theoremD`: `Σ_c W(c, t)` converges absolutely, with `Σ_c |W(c,t)| ≤ C₀`, and equals the Euler
  product `Π_ℓ E_ℓ(t)` of the local factors `E_ℓ(t) = Σ_n δ_t(ℓⁿ) ℓ⁻ⁿ`;
* `f3_zero`: `f₃(0) = Σ_c W(c, 0) = ζ(2) = π²/6`.
-/

open Finset

namespace CubeMurmurations

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! ## Independence of the primitive character -/

section Indep

variable {R : Type*} [CommRing R] [IsDomain R]

lemma Rsum_mulShift {c : ℕ} [NeZero c] (ψ : AddChar (ZMod c) R) (a : (ZMod c)ˣ) (j : ℕ)
    (t : ZMod c) : Rsum (ψ.mulShift a) j t = Rsum ψ j t := by
  unfold Rsum
  refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ (fun u => ?_)
  rw [Bsum_mulShift, AddChar.mulShift_apply]
  simp only [Equiv.coe_mulLeft, Units.val_mul, mul_assoc]

lemma addChar_zmod_natCast' (c : ℕ) (ψ : AddChar (ZMod c) R) (n : ℕ) :
    ψ (n : ZMod c) = ψ 1 ^ n := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]

lemma isPrimitiveRoot_of_isPrimitive' (c : ℕ) [NeZero c] (ψ : AddChar (ZMod c) R)
    (hψ : ψ.IsPrimitive) : IsPrimitiveRoot (ψ 1) c := by
  refine ⟨?_, fun l hl => ?_⟩
  · rw [← addChar_zmod_natCast' c ψ c, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [← addChar_zmod_natCast' c ψ l] at hl
    by_contra hne
    apply hψ (a := (l : ZMod c)) (fun h => hne ((ZMod.natCast_eq_zero_iff _ _).mp h))
    ext x
    rw [AddChar.mulShift_apply, AddChar.one_apply, ← ZMod.natCast_zmod_val x, ← Nat.cast_mul,
      addChar_zmod_natCast' c ψ, pow_mul, ← addChar_zmod_natCast' c ψ l, hl, one_pow]

/-- Every primitive character of `ℤ/c` is `ψ(u ·)` for a fixed primitive `ψ` and a unit `u`. -/
lemma eq_mulShift_unit' (c : ℕ) [NeZero c] {ψ φ : AddChar (ZMod c) R}
    (hψ : ψ.IsPrimitive) (hφ : φ.IsPrimitive) : ∃ u : (ZMod c)ˣ, φ = ψ.mulShift u := by
  have hζ := isPrimitiveRoot_of_isPrimitive' c ψ hψ
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one (ξ := φ 1)
    (by rw [← addChar_zmod_natCast' c φ c, ZMod.natCast_self, AddChar.map_zero_eq_one])
  have hφi : φ = ψ.mulShift (i : ZMod c) := by
    ext x
    rw [AddChar.mulShift_apply, ← ZMod.natCast_zmod_val x, ← Nat.cast_mul,
      addChar_zmod_natCast' c φ, addChar_zmod_natCast' c ψ, ← hi, pow_mul]
  have hu : IsUnit (i : ZMod c) := by
    by_contra h
    apply AddChar.not_isPrimitive_mulShift ψ h
    rw [← hφi]; exact hφ
  exact ⟨hu.unit, by rw [hφi, IsUnit.unit_spec]⟩

/-- `R_c` does not depend on the primitive character. -/
lemma Rsum_indep (c : ℕ) [NeZero c] {ψ φ : AddChar (ZMod c) R}
    (hψ : ψ.IsPrimitive) (hφ : φ.IsPrimitive) (j : ℕ) (t : ZMod c) : Rsum φ j t = Rsum ψ j t := by
  obtain ⟨u, rfl⟩ := eq_mulShift_unit' c hψ hφ
  exact Rsum_mulShift ψ u j t

variable {c₁ c₂ : ℕ} (h : Nat.Coprime c₁ c₂) [NeZero c₁] [NeZero c₂]

lemma ψ₁_isPrimitive (ψ : AddChar (ZMod (c₁ * c₂)) R) (hψ : ψ.IsPrimitive) :
    (ψ₁ h ψ).IsPrimitive := by
  intro a ha hsh
  apply hψ (a := (crt h).symm (a, 0))
  · intro h0
    apply ha
    have := congrArg (crt h) h0
    rw [RingEquiv.apply_symm_apply, map_zero] at this
    exact congrArg Prod.fst this
  · ext x
    have := congrArg (fun χ : AddChar (ZMod c₁) R => χ (crt h x).1) hsh
    simp only [AddChar.mulShift_apply, AddChar.one_apply] at this ⊢
    rw [← this]
    unfold ψ₁
    simp only [AddChar.compAddMonoidHom_apply, AddMonoidHom.coe_comp, Function.comp_apply,
      AddMonoidHom.inl_apply]
    congr 1
    apply (crt h).injective
    rw [map_mul, RingEquiv.apply_symm_apply]
    change ((a, 0) : ZMod c₁ × ZMod c₂) * crt h x = crt h ((crt h).symm (a * (crt h x).1, 0))
    rw [RingEquiv.apply_symm_apply]
    ext <;> simp

lemma ψ₂_isPrimitive (ψ : AddChar (ZMod (c₁ * c₂)) R) (hψ : ψ.IsPrimitive) :
    (ψ₂ h ψ).IsPrimitive := by
  intro a ha hsh
  apply hψ (a := (crt h).symm (0, a))
  · intro h0
    apply ha
    have := congrArg (crt h) h0
    rw [RingEquiv.apply_symm_apply, map_zero] at this
    exact congrArg Prod.snd this
  · ext x
    have := congrArg (fun χ : AddChar (ZMod c₂) R => χ (crt h x).2) hsh
    simp only [AddChar.mulShift_apply, AddChar.one_apply] at this ⊢
    rw [← this]
    unfold ψ₂
    simp only [AddChar.compAddMonoidHom_apply, AddMonoidHom.coe_comp, Function.comp_apply,
      AddMonoidHom.inr_apply]
    congr 1
    apply (crt h).injective
    rw [map_mul, RingEquiv.apply_symm_apply]
    change ((0, a) : ZMod c₁ × ZMod c₂) * crt h x = crt h ((crt h).symm (0, a * (crt h x).2))
    rw [RingEquiv.apply_symm_apply]
    ext <;> simp

end Indep

/-! ## The global objects -/

/-- `R_c(t) = Σ_{u unit} B(c; u) e(ut/c)` (and `0` for `c = 0`). -/
noncomputable def Rc (t : ℤ) (c : ℕ) : ℂ :=
  if h : c = 0 then 0 else
    haveI : NeZero c := ⟨h⟩
    Rsum (ZMod.stdAddChar (N := c)) 3 (t : ZMod c) / (Nat.totient c : ℂ)

lemma Rc_eq (t : ℤ) (c : ℕ) [NeZero c] :
    Rc t c = Rsum (ZMod.stdAddChar (N := c)) 3 (t : ZMod c) / (Nat.totient c : ℂ) := by
  unfold Rc
  rw [dif_neg (NeZero.ne c)]

lemma Rc_one (t : ℤ) : Rc t 1 = 1 := by
  rw [Rc_eq]
  unfold Rsum Bsum kloost
  have hu : (univ : Finset (ZMod 1)ˣ) = {1} := by decide
  simp only [hu, Finset.sum_singleton, Nat.totient_one, Nat.cast_one, div_one]
  simp only [Subsingleton.elim (_ : ZMod 1) 0, AddChar.map_zero_eq_one, mul_one]

lemma Rc_mul (t : ℤ) {m n : ℕ} (h : m.Coprime n) : Rc t (m * n) = Rc t m * Rc t n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.coprime_zero_left] at h; subst h; simp [Rc]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.coprime_zero_right] at h; subst h; simp [Rc]
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  rw [Rc_eq, Rc_eq, Rc_eq, Rsum_mul h (ZMod.stdAddChar (N := m * n)) 3 (t : ZMod (m * n)),
    map_intCast,
    Rsum_indep m (ZMod.isPrimitive_stdAddChar m)
      (ψ₁_isPrimitive h _ (ZMod.isPrimitive_stdAddChar _)),
    Rsum_indep n (ZMod.isPrimitive_stdAddChar n)
      (ψ₂_isPrimitive h _ (ZMod.isPrimitive_stdAddChar _)),
    Nat.totient_mul h]
  have e1 : ((t : ZMod m × ZMod n)).1 = (t : ZMod m) := by simp
  have e2 : ((t : ZMod m × ZMod n)).2 = (t : ZMod n) := by simp
  rw [e1, e2]
  push_cast
  ring

/-- The local factor of `G̃` at `pᵏ`. -/
noncomputable def Gloc (p k : ℕ) : ℂ := if k = 0 then 1 else Gt p k

/-- `G̃(c) = c⁻² Π_{ℓ | c}(1 − ℓ⁻²)⁻¹`, as a product of local factors. -/
noncomputable def Gtc (c : ℕ) : ℂ := c.factorization.prod Gloc

lemma Gtc_one : Gtc 1 = 1 := by simp [Gtc]

lemma Gtc_mul {m n : ℕ} (h : m.Coprime n) : Gtc (m * n) = Gtc m * Gtc n := by
  unfold Gtc
  rw [Nat.factorization_mul_of_coprime h,
    Finsupp.prod_add_index_of_disjoint h.disjoint_primeFactors]

lemma Gtc_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : Gtc (p ^ k) = Gloc p k := by
  unfold Gtc
  rw [hp.factorization_pow, Finsupp.prod_single_index (by simp [Gloc])]

/-- The summand `W(c, t) = G̃(c) R_c(t)`. -/
noncomputable def W (t : ℤ) (c : ℕ) : ℂ := Gtc c * Rc t c

lemma W_zero (t : ℤ) : W t 0 = 0 := by simp [W, Rc]

lemma W_one (t : ℤ) : W t 1 = 1 := by simp [W, Gtc_one, Rc_one]

lemma W_mul (t : ℤ) {m n : ℕ} (h : m.Coprime n) : W t (m * n) = W t m * W t n := by
  unfold W
  rw [Gtc_mul h, Rc_mul t h]
  ring

/-- At prime powers, `W(pᵏ, t) = G̃(pᵏ) R_k(t)` with the objects of Theorem C. -/
lemma W_prime_pow (t : ℤ) (p : ℕ) [hp : Fact p.Prime] (k : ℕ) (hk : 1 ≤ k) :
    W t (p ^ k) = Gt p k * Rn p 3 k t := by
  unfold W
  rw [Gtc_prime_pow hp.out, Gloc, if_neg (by omega), Rc_eq]
  rfl

/-- The levels stop: `W(pᵏ, t) = 0` for `k > s_p`. -/
lemma W_prime_pow_vanish (t : ℤ) (p : ℕ) [hp : Fact p.Prime] (k : ℕ)
    (hk : (if p = 3 then 2 else 1) < k) : W t (p ^ k) = 0 := by
  rw [W_prime_pow t p k (by split_ifs at hk <;> omega), Rn_vanish_cubes p t k hk, mul_zero]

/-- The Euler factor `E_p(t) = Σ_n δ_t(pⁿ) p⁻ⁿ`. -/
noncomputable def Eloc (p : ℕ) [Fact p.Prime] (t : ℤ) : ℂ := ∑' n, δ p 3 n t * (p : ℂ)⁻¹ ^ n

lemma tsum_W_prime_pow (t : ℤ) (p : ℕ) [hp : Fact p.Prime] :
    ∑' e, W t (p ^ e) = Eloc p t := by
  have hC := (theoremC_cubes p t).tsum_eq
  unfold Eloc
  rw [hC]
  rw [tsum_eq_sum (s := Finset.range ((if p = 3 then 2 else 1) + 1))
    (fun e he => W_prime_pow_vanish t p e (by simp at he; omega))]
  by_cases h3 : p = 3
  · simp only [h3, if_true]
    rw [show Icc 1 2 = {1, 2} by decide, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, Finset.sum_pair (by norm_num), pow_zero, W_one,
      W_prime_pow t 3 1 le_rfl, W_prime_pow t 3 2 (by norm_num)]
    ring
  · simp only [h3, if_false]
    rw [show Icc 1 1 = {1} by decide, Finset.sum_range_succ, Finset.sum_range_one,
      Finset.sum_singleton, pow_zero, W_one, W_prime_pow t p 1 le_rfl]

/-- `W(c, t) = 0` unless `c = 3ᵏ c₀` with `k ≤ 2` and `c₀` squarefree and prime to `3`. -/
lemma W_eq_zero_of (t : ℤ) {c p : ℕ} (hc : c ≠ 0) (hp : p.Prime)
    (hdiv : p ^ ((if p = 3 then 2 else 1) + 1) ∣ c) : W t c = 0 := by
  obtain ⟨v, m, hpm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hc p hp.one_lt.ne'
  have : Fact p.Prime := ⟨hp⟩
  have hv : (if p = 3 then 2 else 1) < v := by
    by_contra hle
    push Not at hle
    have h1 : p ^ ((if p = 3 then 2 else 1) + 1) ∣ p ^ v * m := hdiv
    have hcop : Nat.Coprime (p ^ ((if p = 3 then 2 else 1) + 1)) m :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm)
    have h2 := hcop.dvd_of_dvd_mul_right h1
    have := Nat.le_of_dvd (pow_pos hp.pos _) h2
    have := (Nat.pow_le_pow_iff_right hp.one_lt).mp this
    omega
  rw [W_mul t (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm)),
    W_prime_pow_vanish t p v hv, zero_mul]

/-! ## Bounds -/

section GaussBounds

variable {l : ℕ} [hl : Fact l.Prime]

lemma norm_mulChar_unit (φ : MulChar (ZMod l) ℂ) (u : (ZMod l)ˣ) : ‖φ u‖ = 1 := by
  have h := φ.pow_card_eq_one
  have hu := congrArg (fun ψ : MulChar (ZMod l) ℂ => ψ u) h
  simp only [MulChar.pow_apply' φ (Fintype.card_ne_zero), MulChar.one_apply_coe] at hu
  have hn := congrArg norm hu
  rw [norm_pow, norm_one] at hn
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp hn

lemma norm_gaussSum_sq (φ : MulChar (ZMod l) ℂ) (hφ : φ ≠ 1) (ψ : AddChar (ZMod l) ℂ)
    (hψ : ψ.IsPrimitive) : ‖gaussSum φ ψ‖ ^ 2 = l := by
  have h1 := gaussSum_mul_gaussSum_eq_card hφ hψ
  rw [← star_gaussSum_eq, Complex.star_def, Complex.mul_conj, ZMod.card,
    Complex.normSq_eq_norm_sq] at h1
  exact_mod_cast h1

lemma norm_charSum_le (φ : MulChar (ZMod l) ℂ) (hφ : φ ≠ 1) (ψ : AddChar (ZMod l) ℂ)
    (hψ : ψ.IsPrimitive) (t : ZMod l) :
    ‖∑ u : (ZMod l)ˣ, φ u * ψ (u * t)‖ ≤ Real.sqrt l := by
  rw [sum_units_chi φ (fun y => ψ (y * t))]
  by_cases ht : t = 0
  · simp only [ht, mul_zero, AddChar.map_zero_eq_one, mul_one, φ.sum_eq_zero_of_ne_one hφ,
      norm_zero]
    positivity
  · have hu := Ne.isUnit ht
    have e := gaussSum_mulShift_eq φ ψ hu.unit
    unfold gaussSum at e
    simp only [AddChar.mulShift_apply, IsUnit.unit_spec] at e
    simp_rw [mul_comm _ t]
    rw [e, norm_mul, MulChar.inv_apply_eq_inv', norm_inv, ← hu.unit_spec, norm_mulChar_unit, inv_one,
      one_mul]
    have h2 := norm_gaussSum_sq φ hφ ψ hψ
    unfold gaussSum at h2
    rw [← h2, Real.sqrt_sq (norm_nonneg _)]

/-- `‖R_ℓ(t)‖ φ(ℓ) ≤ (ℓ − 1) + 2ℓ√ℓ` at every prime, from the Gauss-sum formula. -/
lemma norm_Rsum_prime (ψ : AddChar (ZMod l) ℂ) (hψ : ψ.IsPrimitive) (hψn : ∀ x, ‖ψ x‖ = 1)
    (t : ZMod l) : ‖Rsum ψ 3 t‖ ≤ ((l : ℝ) - 1) + 2 * l * Real.sqrt l := by
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl.out.one_lt.le
  have hcard : ((Fintype.card (ZMod l)ˣ : ℕ) : ℝ) = (l : ℝ) - 1 := by
    rw [ZMod.card_units, Nat.cast_sub hl.out.one_lt.le]; simp
  have hplain : ‖∑ u : (ZMod l)ˣ, ψ (u * t)‖ ≤ (l : ℝ) - 1 := by
    refine (norm_sum_le _ _).trans ?_
    simp only [hψn, sum_const, card_univ, nsmul_eq_mul, mul_one]
    rw [hcard]
  have hs : 0 ≤ Real.sqrt l := Real.sqrt_nonneg _
  by_cases h3 : 3 ∣ l - 1
  · obtain ⟨χ, hχ⟩ := MulChar.exists_mulChar_orderOf (ZMod l) (n := 3)
      (by rw [ZMod.card]; exact h3) (Complex.isPrimitiveRoot_exp 3 (by norm_num))
    unfold Rsum
    simp_rw [Bsum_gauss h3 χ hχ ψ hψ, add_mul, Finset.sum_add_distrib, one_mul, mul_assoc]
    have e1 : ∑ x : (ZMod l)ˣ, χ x * (gaussSum χ ψ ^ 2 * ψ (x * t)) =
        gaussSum χ ψ ^ 2 * ∑ x : (ZMod l)ˣ, χ x * ψ (x * t) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    have e2 : ∑ x : (ZMod l)ˣ, χ x ^ 2 * (gaussSum (χ ^ 2) ψ ^ 2 * ψ (x * t)) =
        gaussSum (χ ^ 2) ψ ^ 2 * ∑ x : (ZMod l)ˣ, (χ ^ 2) x * ψ (x * t) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by
        rw [MulChar.pow_apply' χ (by norm_num : (2 : ℕ) ≠ 0)]; ring
    rw [e1, e2]
    refine norm_add₃_le.trans ?_
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_gaussSum_sq χ (chi_ne_one χ hχ) ψ hψ,
      norm_gaussSum_sq (χ ^ 2) (chi_sq_ne_one χ hχ) ψ hψ]
    have hb1 := norm_charSum_le χ (chi_ne_one χ hχ) ψ hψ t
    have hb2 := norm_charSum_le (χ ^ 2) (chi_sq_ne_one χ hχ) ψ hψ t
    have hl0 : (0 : ℝ) ≤ l := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hb1 hl0, mul_le_mul_of_nonneg_left hb2 hl0]
  · unfold Rsum
    simp_rw [Bsum_two_mod_three h3 ψ hψ, one_mul]
    refine hplain.trans ?_
    have : 0 ≤ 2 * (l : ℝ) * Real.sqrt l := by positivity
    linarith

/-- `Σ_{u unit} φ(ℓ) B(ℓ; u) = φ(ℓ)`, so `R_ℓ(0) = 1`. -/
lemma sum_Bsum_prime (ψ : AddChar (ZMod l) ℂ) (hψ : ψ.IsPrimitive) :
    ∑ u : (ZMod l)ˣ, Bsum ψ 3 u = (l : ℂ) - 1 := by
  have hcard : ((Fintype.card (ZMod l)ˣ : ℕ) : ℂ) = (l : ℂ) - 1 := by
    rw [ZMod.card_units, Nat.cast_sub hl.out.one_lt.le]; simp
  by_cases h3 : 3 ∣ l - 1
  · obtain ⟨χ, hχ⟩ := MulChar.exists_mulChar_orderOf (ZMod l) (n := 3)
      (by rw [ZMod.card]; exact h3) (Complex.isPrimitiveRoot_exp 3 (by norm_num))
    simp_rw [Bsum_gauss h3 χ hχ ψ hψ, Finset.sum_add_distrib, ← Finset.sum_mul]
    have h1 : ∑ x : (ZMod l)ˣ, χ x = 0 := by
      have e := sum_units_chi χ (fun _ => (1 : ℂ))
      simp only [mul_one] at e
      rw [e]; exact χ.sum_eq_zero_of_ne_one (chi_ne_one χ hχ)
    have h2 : ∑ x : (ZMod l)ˣ, χ x ^ 2 = 0 := by
      have e := sum_units_chi (χ ^ 2) (fun _ => (1 : ℂ))
      simp only [mul_one, MulChar.pow_apply' χ (by norm_num : (2 : ℕ) ≠ 0)] at e
      rw [e]
      have := (χ ^ 2).sum_eq_zero_of_ne_one (chi_sq_ne_one χ hχ)
      simpa only [MulChar.pow_apply' χ (by norm_num : (2 : ℕ) ≠ 0)] using this
    rw [h1, h2, sum_const, card_univ, nsmul_eq_mul, mul_one, hcard]
    ring
  · simp_rw [Bsum_two_mod_three h3 ψ hψ]
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one, hcard]

end GaussBounds

lemma norm_std (N : ℕ) [NeZero N] (x : ZMod N) : ‖(ZMod.stdAddChar (N := N) x : ℂ)‖ = 1 := by
  rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _

lemma norm_Rc_le (t : ℤ) (c : ℕ) : ‖Rc t c‖ ≤ (Nat.totient c : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp [Rc]
  have : NeZero c := ⟨hc.ne'⟩
  have hφ : (0 : ℝ) < Nat.totient c := by exact_mod_cast Nat.totient_pos.mpr hc
  rw [Rc_eq, norm_div, Complex.norm_natCast, div_le_iff₀ hφ]
  have hcard : (Fintype.card (ZMod c)ˣ : ℝ) = Nat.totient c := by
    rw [ZMod.card_units_eq_totient]
  have hK : ∀ m n : ZMod c, ‖kloost (ZMod.stdAddChar (N := c)) m n‖ ≤ Nat.totient c := by
    intro m n
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_std, sum_const, card_univ, nsmul_eq_mul, mul_one, hcard, le_refl]
  have hB : ∀ u : ZMod c, ‖Bsum (ZMod.stdAddChar (N := c)) 3 u‖ ≤ (Nat.totient c : ℝ) ^ 2 := by
    intro u
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun b _ => hK _ _).trans ?_
    simp only [sum_const, card_univ, nsmul_eq_mul, hcard]
    ring_nf; exact le_refl _
  unfold Rsum
  calc ‖∑ u : (ZMod c)ˣ, Bsum (ZMod.stdAddChar (N := c)) 3 (u : ZMod c) *
        ZMod.stdAddChar (N := c) ((u : ZMod c) * (t : ZMod c))‖
      ≤ ∑ u : (ZMod c)ˣ, ‖Bsum (ZMod.stdAddChar (N := c)) 3 (u : ZMod c) *
        ZMod.stdAddChar (N := c) ((u : ZMod c) * (t : ZMod c))‖ := norm_sum_le _ _
    _ ≤ ∑ u : (ZMod c)ˣ, (Nat.totient c : ℝ) ^ 2 :=
        Finset.sum_le_sum fun u _ => by rw [norm_mul, norm_std, mul_one]; exact hB _
    _ = (Nat.totient c : ℝ) ^ 2 * Nat.totient c := by
        rw [sum_const, card_univ, nsmul_eq_mul, hcard]; ring

lemma Gt_real (p k : ℕ) : Gt p k = ((((p : ℝ)⁻¹) ^ (2 * k) / (1 - ((p : ℝ)⁻¹) ^ 2) : ℝ) : ℂ) := by
  unfold Gt; push_cast; rfl

lemma norm_Gt_le (p : ℕ) (hp : p.Prime) (k : ℕ) (hk : 1 ≤ k) :
    ‖Gt p k‖ ≤ 1 / ((p : ℝ) ^ 2 - 1) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hx0 : 0 < (p : ℝ)⁻¹ := by positivity
  have hx1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hden : 0 < 1 - ((p : ℝ)⁻¹) ^ 2 := by
    have : ((p : ℝ)⁻¹) ^ 2 ≤ (1 / 2) ^ 2 := by
      have : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      exact pow_le_pow_left₀ hx0.le this 2
    nlinarith
  rw [Gt_real, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hpow : ((p : ℝ)⁻¹) ^ (2 * k) ≤ ((p : ℝ)⁻¹) ^ 2 :=
    pow_le_pow_of_le_one hx0.le hx1 (by omega)
  calc ((p : ℝ)⁻¹) ^ (2 * k) / (1 - ((p : ℝ)⁻¹) ^ 2)
      ≤ ((p : ℝ)⁻¹) ^ 2 / (1 - ((p : ℝ)⁻¹) ^ 2) := div_le_div_of_nonneg_right hpow hden.le
    _ = 1 / ((p : ℝ) ^ 2 - 1) := by
        have : (p : ℝ) ≠ 0 := by linarith
        have : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
        field_simp

/-- **The prime bound** (Gauss sums in place of Hasse's bound):
`|W(ℓ, t)| ≤ 4 / ((ℓ − 1)√(ℓ − 1))` for every prime `ℓ ≥ 5` and every `t`. -/
lemma norm_W_prime_le (t : ℤ) (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ‖W t p‖ ≤ 4 / (((p : ℝ) - 1) * Real.sqrt ((p : ℝ) - 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (p ^ 1).Prime := ⟨by rw [pow_one]; exact hp⟩
  have hW := W_prime_pow t p 1 le_rfl
  rw [pow_one] at hW
  rw [hW, norm_mul]
  have hG := norm_Gt_le p hp 1 le_rfl
  have hR := norm_Rsum_prime (l := p ^ 1) (ZMod.stdAddChar (N := p ^ 1))
    (ZMod.isPrimitive_stdAddChar _) (norm_std _) (t : ZMod (p ^ 1))
  rw [show ((p ^ 1 : ℕ) : ℝ) = (p : ℝ) by norm_num] at hR
  have hq : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have hφ : (Nat.totient (p ^ 1) : ℝ) = (p : ℝ) - 1 := by
    rw [pow_one, Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le]; simp
  have hRn : ‖Rn p 3 1 t‖ ≤ (((p : ℝ) - 1) + 2 * p * Real.sqrt p) / ((p : ℝ) - 1) := by
    unfold Rn
    rw [norm_div, Complex.norm_natCast, hφ]
    exact div_le_div_of_nonneg_right hR (by linarith)
  set q : ℝ := (p : ℝ) with hqdef
  set r := Real.sqrt (q - 1)
  set s := Real.sqrt q
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hrs : r ≤ s := Real.sqrt_le_sqrt (by linarith)
  have hss : s ^ 2 = q := Real.sq_sqrt (by linarith)
  have hsq : s ≤ q := by nlinarith
  have hq1 : 0 < q - 1 := by linarith
  have hq2 : 0 < q ^ 2 - 1 := by nlinarith
  calc ‖Gt p 1‖ * ‖Rn p 3 1 t‖ ≤ 1 / (q ^ 2 - 1) * ((q - 1 + 2 * q * s) / (q - 1)) :=
        mul_le_mul hG hRn (norm_nonneg _) (by positivity)
    _ ≤ 4 / ((q - 1) * r) := by
        rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : (q - 1 + 2 * q * s) * r ≤ (q - 1 + 2 * q * s) * s :=
          mul_le_mul_of_nonneg_left hrs (by positivity)
        have h2 : (q - 1 + 2 * q * s) * s ≤ 3 * q ^ 2 := by nlinarith
        nlinarith

/-- The comparison series `Σ 1/((n+1)√(n+1))`. -/
noncomputable def hser (n : ℕ) : ℝ := 1 / (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1))

lemma summable_hser : Summable hser := by
  have e : ∀ n : ℕ, hser n = ((((n + 1 : ℕ) : ℝ)) ^ (3 / 2 : ℝ))⁻¹ := by
    intro n
    unfold hser
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one,
      ← Real.sqrt_eq_rpow, one_div]
    push_cast
    ring
  rw [show hser = fun n : ℕ => ((((n + 1 : ℕ) : ℝ)) ^ (3 / 2 : ℝ))⁻¹ from funext e]
  exact (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr (by norm_num))

lemma sum_le_of_multiplicative' {F : ℕ → ℝ} (hF0 : ∀ n, 0 ≤ F n) (hFz : F 0 = 0) (hF1 : F 1 = 1)
    (hFmul : ∀ {m n : ℕ}, m.Coprime n → F (m * n) = F m * F n)
    (hfin : ∀ {p : ℕ}, p.Prime → ∀ e, 4 ≤ e → F (p ^ e) = 0) {B : ℝ}
    (hB : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∏ p ∈ S, ∑ e ∈ Finset.range 4, F (p ^ e) ≤ B)
    (u : Finset ℕ) : ∑ c ∈ u, F c ≤ B := by
  have hFp : ∀ {p : ℕ}, p.Prime → Summable (fun e : ℕ => ‖F (p ^ e)‖) := fun hp =>
    summable_of_ne_finset_zero (s := Finset.range 4) (fun e he => by
      rw [hfin hp e (by simp at he; omega), norm_zero])
  set N := u.sup id + 1
  obtain ⟨-, hsum⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    hF1 hFmul hFp N
  have hmem : ∀ c ∈ u, F c ≠ 0 → c ∈ N.smoothNumbers := fun c hc hFc => by
    have hc0 : c ≠ 0 := by rintro rfl; exact hFc hFz
    refine Nat.mem_smoothNumbers.mpr ⟨hc0, fun p hp => ?_⟩
    have h1 := Nat.le_of_mem_primeFactorsList hp
    have h2 : c ≤ u.sup id := Finset.le_sup (f := id) hc
    omega
  have hfac : ∀ p ∈ N.primesBelow, ∑' e, F (p ^ e) = ∑ e ∈ Finset.range 4, F (p ^ e) :=
    fun p hp => tsum_eq_sum (fun e he =>
      hfin (Nat.prime_of_mem_primesBelow hp) e (by simp at he; omega))
  calc ∑ c ∈ u, F c = ∑ c ∈ u with c ∈ N.smoothNumbers, F c :=
        (Finset.sum_filter_of_ne hmem).symm
    _ = ∑ c ∈ u.subtype (· ∈ N.smoothNumbers), F c := (Finset.sum_subtype_eq_sum_filter _).symm
    _ ≤ ∏ p ∈ N.primesBelow, ∑' e, F (p ^ e) := sum_le_hasSum _ (fun _ _ => hF0 _) hsum
    _ = ∏ p ∈ N.primesBelow, ∑ e ∈ Finset.range 4, F (p ^ e) := Finset.prod_congr rfl hfac
    _ ≤ B := hB _ (fun p hp => Nat.prime_of_mem_primesBelow hp)

/-- The constant `C₀ = 40 exp(4 Σ_n 1/((n+1)√(n+1)))`. -/
noncomputable def C0 : ℝ := 40 * Real.exp (4 * ∑' n, hser n)

lemma local_sum_le (t : ℤ) (p : ℕ) (hp : p.Prime) :
    ∑ e ∈ Finset.range 4, ‖W t (p ^ e)‖ ≤
      ((if p = 2 then 2 else 1) * (if p = 3 then 20 else 1)) * (1 + 4 * hser (p - 2)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hh0 : 0 ≤ hser (p - 2) := by unfold hser; positivity
  have hsmall : ∀ k, 1 ≤ k → ‖W t (p ^ k)‖ ≤ 1 / 3 * (Nat.totient (p ^ k) : ℝ) ^ 2 := by
    intro k hk
    rw [W, Gtc_prime_pow hp, Gloc, if_neg (by omega), norm_mul]
    have hG := norm_Gt_le p hp k hk
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hG3 : 1 / ((p : ℝ) ^ 2 - 1) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith
    exact mul_le_mul (hG.trans hG3) (norm_Rc_le t _) (norm_nonneg _) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, W_one, norm_one]
  by_cases h2 : p = 2
  · subst h2
    rw [W_prime_pow_vanish t 2 2 (by norm_num), W_prime_pow_vanish t 2 3 (by norm_num)]
    have := hsmall 1 le_rfl
    simp only [pow_one, Nat.totient_two, Nat.cast_one, one_pow, mul_one] at this
    simp only [norm_zero, add_zero, if_true, show (2 : ℕ) ≠ 3 by norm_num, if_false, mul_one,
      pow_one]
    nlinarith
  by_cases h3 : p = 3
  · subst h3
    rw [W_prime_pow_vanish t 3 3 (by norm_num)]
    have h31 := hsmall 1 le_rfl
    have h32 := hsmall 2 (by norm_num)
    rw [show Nat.totient (3 ^ 1) = 2 by decide] at h31
    rw [show Nat.totient (3 ^ 2) = 6 by decide] at h32
    simp only [pow_one] at h31
    simp only [norm_zero, add_zero, show (3 : ℕ) ≠ 2 by norm_num, if_false, if_true, one_mul]
    push_cast at h31 h32
    norm_num at h31 h32 ⊢
    nlinarith
  · rw [W_prime_pow_vanish t p 2 (by simp [h3]), W_prime_pow_vanish t p 3 (by simp [h3])]
    simp only [norm_zero, add_zero, h2, h3, if_false, mul_one, one_mul, pow_one]
    have h5 : 5 ≤ p := by
      have := hp.two_le
      rcases Nat.lt_or_ge p 5 with h | h
      · interval_cases p <;> first | (simp_all; done) | exact absurd hp (by decide)
      · exact h
    have hb := norm_W_prime_le t p hp h5
    have hcast : hser (p - 2) = 1 / (((p : ℝ) - 1) * Real.sqrt ((p : ℝ) - 1)) := by
      unfold hser
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring_nf
    rw [hcast]
    have : 4 / (((p : ℝ) - 1) * Real.sqrt ((p : ℝ) - 1)) =
        4 * (1 / (((p : ℝ) - 1) * Real.sqrt ((p : ℝ) - 1))) := by ring
    linarith

/-- **The uniform bound**: `Σ_{c ∈ u} |W(c, t)| ≤ C₀` for every finite `u` and every `t`. -/
theorem sum_norm_W_le (t : ℤ) (u : Finset ℕ) : ∑ c ∈ u, ‖W t c‖ ≤ C0 := by
  refine sum_le_of_multiplicative' (F := fun c => ‖W t c‖) (fun _ => norm_nonneg _)
    (by simp [W_zero]) (by simp [W_one]) (fun h => by simp only [W_mul t h, norm_mul])
    (fun {p} hp e he => by
      have : Fact p.Prime := ⟨hp⟩
      show ‖W t (p ^ e)‖ = 0
      rw [W_prime_pow_vanish t p e (by split_ifs <;> omega), norm_zero]) (fun S hS => ?_) u
  have hh0 : ∀ n, 0 ≤ hser n := fun n => by unfold hser; positivity
  calc ∏ p ∈ S, ∑ e ∈ Finset.range 4, ‖W t (p ^ e)‖
      ≤ ∏ p ∈ S, (((if p = 2 then 2 else 1) * (if p = 3 then 20 else 1)) *
          (1 + 4 * hser (p - 2))) :=
        Finset.prod_le_prod₀ (fun p _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (fun p hp => local_sum_le t p (hS p hp))
    _ = (∏ p ∈ S, (if p = 2 then (2 : ℝ) else 1)) * (∏ p ∈ S, (if p = 3 then (20 : ℝ) else 1)) *
          ∏ p ∈ S, (1 + 4 * hser (p - 2)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    _ ≤ 2 * 20 * Real.exp (4 * ∑' n, hser n) := by
        have h1 : ∏ p ∈ S, (if p = 2 then (2 : ℝ) else 1) ≤ 2 := by
          rw [Finset.prod_ite_eq']; split_ifs <;> norm_num
        have h2 : ∏ p ∈ S, (if p = 3 then (20 : ℝ) else 1) ≤ 20 := by
          rw [Finset.prod_ite_eq']; split_ifs <;> norm_num
        have h3 : ∏ p ∈ S, (1 + 4 * hser (p - 2)) ≤ Real.exp (4 * ∑' n, hser n) := by
          calc ∏ p ∈ S, (1 + 4 * hser (p - 2)) ≤ ∏ p ∈ S, Real.exp (4 * hser (p - 2)) :=
                Finset.prod_le_prod₀ (fun p _ => by have := hh0 (p - 2); positivity)
                  (fun p _ => by linarith [Real.add_one_le_exp (4 * hser (p - 2))])
            _ = Real.exp (4 * ∑ p ∈ S, hser (p - 2)) := by
                rw [Finset.mul_sum, Real.exp_sum]
            _ ≤ Real.exp (4 * ∑' n, hser n) := by
                apply Real.exp_le_exp.mpr
                apply mul_le_mul_of_nonneg_left _ (by norm_num)
                rw [← Finset.sum_image (g := fun p => p - 2) (f := hser) (fun x hx y hy hxy => by
                  have := (hS x hx).two_le
                  have := (hS y hy).two_le
                  simp only at hxy
                  omega)]
                exact summable_hser.sum_le_tsum _ (fun n _ => hh0 n)
        have h10 : 0 ≤ ∏ p ∈ S, (if p = 2 then (2 : ℝ) else 1) :=
          Finset.prod_nonneg (fun p _ => by split_ifs <;> norm_num)
        have h20 : 0 ≤ ∏ p ∈ S, (if p = 3 then (20 : ℝ) else 1) :=
          Finset.prod_nonneg (fun p _ => by split_ifs <;> norm_num)
        have h30 : 0 ≤ ∏ p ∈ S, (1 + 4 * hser (p - 2)) :=
          Finset.prod_nonneg (fun p _ => by have := hh0 (p - 2); positivity)
        gcongr
    _ = C0 := by unfold C0; ring

/-! ## Theorem D -/

/-- `f₃(t) = Σ_c W(c, t)`. -/
noncomputable def f3 (t : ℤ) : ℂ := ∑' c, W t c

/-- The Euler factor at a prime, as a function on `Nat.Primes`. -/
noncomputable def EP (t : ℤ) (p : Nat.Primes) : ℂ := @Eloc p ⟨p.2⟩ t

/-- **Theorem D (global identity)**: for every `t ∈ ℤ`, `Σ_c W(c, t)` converges absolutely, with
`Σ_c |W(c,t)| ≤ C₀` independently of `t`, and `f₃(t) = Σ_c W(c, t) = Π_ℓ E_ℓ(t)`. -/
theorem theoremD (t : ℤ) :
    Summable (fun c => ‖W t c‖) ∧ ∑' c, ‖W t c‖ ≤ C0 ∧ HasProd (EP t) (f3 t) := by
  have hs : Summable (fun c => ‖W t c‖) :=
    summable_of_sum_le (fun _ => norm_nonneg _) (sum_norm_W_le t)
  refine ⟨hs, hs.tsum_le_of_sum_le (sum_norm_W_le t), ?_⟩
  have h := EulerProduct.eulerProduct_hasProd (f := W t) (W_one t) (fun h => W_mul t h) hs
    (W_zero t)
  have e : (fun p : Nat.Primes => ∑' e, W t ((p : ℕ) ^ e)) = EP t := by
    funext p
    exact @tsum_W_prime_pow t p ⟨p.2⟩
  rw [e] at h
  exact h

/-- `Σ_{u unit mod 9} ψ(u) = 0` for a primitive `ψ`. -/
lemma sum_units_nine_psi (ψ : AddChar (ZMod 9) ℂ) (hψ : ψ.IsPrimitive) :
    ∑ u : (ZMod 9)ˣ, ψ u = 0 := by
  rw [sum_units_nine (fun x => ψ x)]
  have h := sum_periodic_eq_zero ψ hψ (fun k => if k ∈ U9 then 1 else 0) (by decide)
  rw [← h]
  simp only [ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- `E_ℓ(0) = (1 − ℓ⁻²)⁻¹` at every prime. -/
lemma Eloc_zero (p : ℕ) [hp : Fact p.Prime] : Eloc p 0 = (1 - ((p : ℂ)⁻¹) ^ 2)⁻¹ := by
  have hC := (theoremC_cubes p 0).tsum_eq
  unfold Eloc
  rw [hC]
  have : Fact (p ^ 1).Prime := ⟨by rw [pow_one]; exact hp.out⟩
  have hR1 : Rn p 3 1 0 = 1 := by
    unfold Rn Rsum
    simp only [Int.cast_zero, mul_zero, AddChar.map_zero_eq_one, mul_one]
    rw [sum_Bsum_prime (l := p ^ 1) _ (ZMod.isPrimitive_stdAddChar _), pow_one,
      Nat.totient_prime hp.out, Nat.cast_sub hp.out.one_lt.le, Nat.cast_one]
    have : (p : ℂ) - 1 ≠ 0 := by
      have := hp.out.one_lt
      intro h; have h' : (p : ℂ) = 1 := by linear_combination h
      norm_cast at h'; omega
    exact div_self this
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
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
  by_cases h3 : p = 3
  · subst h3
    have hR2 : Rn 3 3 2 0 = 0 := by
      unfold Rn
      change Rsum (ZMod.stdAddChar (N := 9)) 3 ((0 : ℤ) : ZMod 9) / (Nat.totient 9 : ℂ) = 0
      unfold Rsum
      simp only [Int.cast_zero, mul_zero, AddChar.map_zero_eq_one, mul_one]
      have hB : ∀ u : (ZMod 9)ˣ, Bsum (ZMod.stdAddChar (N := 9)) 3 (u : ZMod 9) =
          9 * (ZMod.stdAddChar (N := 9) (2 * (u : ZMod 9)) +
            ZMod.stdAddChar (N := 9) (-(2 * (u : ZMod 9)))) :=
        fun u => Bsum_nine _ (ZMod.isPrimitive_stdAddChar _) u
      simp_rw [hB, ← Finset.mul_sum, Finset.sum_add_distrib]
      have s1 : ∑ u : (ZMod 9)ˣ, ZMod.stdAddChar (N := 9) (2 * (u : ZMod 9)) = 0 := by
        rw [Fintype.sum_equiv (Equiv.mulLeft (ZMod.unitOfCoprime 2 (by norm_num) : (ZMod 9)ˣ))
          (fun u : (ZMod 9)ˣ => ZMod.stdAddChar (N := 9) (2 * (u : ZMod 9)))
          (fun u => ZMod.stdAddChar (N := 9) (u : ZMod 9)) (fun u => by simp)]
        exact sum_units_nine_psi _ (ZMod.isPrimitive_stdAddChar _)
      have s2 : ∑ u : (ZMod 9)ˣ, ZMod.stdAddChar (N := 9) (-(2 * (u : ZMod 9))) = 0 := by
        rw [Fintype.sum_equiv (Equiv.mulLeft (ZMod.unitOfCoprime 7 (by norm_num) : (ZMod 9)ˣ))
          (fun u : (ZMod 9)ˣ => ZMod.stdAddChar (N := 9) (-(2 * (u : ZMod 9))))
          (fun u => ZMod.stdAddChar (N := 9) (u : ZMod 9)) (fun u => by
            simp only [Equiv.coe_mulLeft, Units.val_mul, ZMod.coe_unitOfCoprime]
            congr 1
            have h7 : (-(2 : ZMod 9)) = ((7 : ℕ) : ZMod 9) := by decide
            rw [← neg_mul, h7])]
        exact sum_units_nine_psi _ (ZMod.isPrimitive_stdAddChar _)
      rw [s1, s2]; simp
    simp only [if_true]
    rw [show Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by norm_num), hR1, hR2]
    unfold Gt
    field_simp
    ring
  · simp only [h3, if_false]
    rw [show Icc 1 1 = {1} by decide, Finset.sum_singleton, hR1]
    unfold Gt
    rw [show 2 * 1 = 2 by norm_num, mul_one]
    generalize ((p : ℂ)⁻¹) ^ 2 = y at hp1 ⊢
    field_simp
    ring

/-- **`f₃(0) = ζ(2) = π²/6`.** -/
theorem f3_zero : f3 0 = (Real.pi : ℂ) ^ 2 / 6 := by
  have hD := (theoremD 0).2.2
  have hz := riemannZeta_eulerProduct_hasProd (s := 2) (by norm_num)
  have e : (fun p : Nat.Primes => (1 - (p : ℂ) ^ (-(2 : ℂ)))⁻¹) = EP 0 := by
    funext p
    unfold EP
    rw [@Eloc_zero p ⟨p.2⟩]
    congr 2
    rw [Complex.cpow_neg, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast, inv_pow]
  rw [e] at hz
  rw [hD.unique hz, riemannZeta_two]

end CubeMurmurations
