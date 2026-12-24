import PrimeCubeMurmurations.Descent
import PrimeCubeMurmurations.Levels
import PrimeCubeMurmurations.TwentySeven
import PrimeCubeMurmurations.ImportsC

/-!
# Theorem C: the local identity

With the standard characters `ψ_n(x) = e(x/pⁿ)` (`ZMod.stdAddChar`) define, for `t ∈ ℤ`,
* `ν p j n t = φ(pⁿ)⁻¹ Σ_{b unit} #{α mod pⁿ : α(t − α) = b^j}`, which is `ν_t(pⁿ)` of the paper
  by Lemma 1 (`cnt_eq_Nq`);
* `δ p j n t = Σ_{i ≤ n} (−1)^{n−i} ν_t(pⁱ)` and `E_p(t) = Σ_n δ_t(pⁿ) p⁻ⁿ`;
* `Rn p j n t = Σ_{u unit} B(pⁿ; u) e(ut/pⁿ)` with `B(pⁿ; u) = φ(pⁿ)⁻¹ Σ_b S(u²b^j, 1; pⁿ)`;
* `Gt p n = p^{−2n} (1 − p^{−2})⁻¹`.

`theoremC`: if `R_n(t) = 0` for all `n > s`, then
`HasSum (n ↦ δ_t(pⁿ) p⁻ⁿ) (1 + Σ_{n=1}^{s} G̃(pⁿ) R_n(t))`, i.e. `E_p(t) = 1 + Σ_{n ≥ 1} G̃(pⁿ) R_n(t)`.
`theoremC_cubes`: for `j = 3` the hypothesis holds with `s = 1` (`p ≠ 3`) and `s = 2` (`p = 3`),
by Lemma 3; so Theorem C holds at every prime for `j = 3`. `ν_stable` is the `ν`-side of Lemma 3.
-/

open Finset Complex

namespace CubeMurmurations

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! ## A series lemma -/

lemma series_lemma (x : ℂ) (hx : ‖x‖ < 1) (s : ℕ) (c : ℕ → ℂ) (ν : ℕ → ℂ) (hν0 : ν 0 = 1)
    (hν : ∀ n, 1 ≤ n → ν n = (1 - x) + ∑ m ∈ Icc 1 s, if m ≤ n then c m else 0) :
    HasSum (fun n => (∑ i ∈ range (n + 1), (-1 : ℂ) ^ (n - i) * ν i) * x ^ n)
      (1 + ∑ m ∈ Icc 1 s, c m * x ^ m / (1 - x ^ 2)) := by
  have h1x : (1 - x) ≠ 0 := by
    intro h
    have : x = 1 := by linear_combination -h
    rw [this] at hx; simp at hx
  have h1x' : (1 + x) ≠ 0 := by
    intro h
    have : x = -1 := by linear_combination h
    rw [this] at hx; simp at hx
  set a : ℕ → ℂ := fun n => ν n * x ^ n with ha
  have hclosed : ∀ n, a n = (1 - x) * x ^ n + (if n = 0 then x else 0) +
      ∑ m ∈ Icc 1 s, (if m ≤ n then c m * x ^ n else 0) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [ha, hν0, pow_zero, mul_one, if_true]
      rw [Finset.sum_eq_zero (fun m hm => by
        rw [if_neg]; have := (mem_Icc.mp hm).1; omega)]
      ring
    · simp only [ha, hν n hn, if_neg (by omega : n ≠ 0), add_zero, add_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs <;> ring
  have hg : HasSum (fun n => x ^ n) (1 - x)⁻¹ := hasSum_geometric_of_norm_lt_one hx
  have hA1 : HasSum (fun n => (1 - x) * x ^ n) 1 := by
    have := hg.mul_left (1 - x)
    rwa [mul_inv_cancel₀ h1x] at this
  have hA2 : HasSum (fun n : ℕ => if n = 0 then x else 0) x := hasSum_ite_eq 0 x
  have hA3 : ∀ m, HasSum (fun n => if m ≤ n then c m * x ^ n else 0)
      (c m * x ^ m * (1 - x)⁻¹) := by
    intro m
    rw [← hasSum_nat_add_iff' m]
    have h0 : ∑ i ∈ range m, (if m ≤ i then c m * x ^ i else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => if_neg (by have := mem_range.mp hi; omega)
    rw [h0, sub_zero]
    have h := hg.mul_left (c m * x ^ m)
    convert h using 1
    funext n
    rw [if_pos (by omega), pow_add]
    ring
  have hA : HasSum a (1 + x + ∑ m ∈ Icc 1 s, c m * x ^ m * (1 - x)⁻¹) := by
    have := (hA1.add hA2).add (hasSum_sum (s := Icc 1 s) (fun m _ => hA3 m))
    convert this using 1
    funext n
    rw [hclosed n]
  have hnorm : ∀ n, ‖a n‖ ≤ (‖1 - x‖ + 1 + ∑ m ∈ Icc 1 s, ‖c m‖) * ‖x‖ ^ n := by
    intro n
    rw [hclosed n]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) (norm_sum_le _ _)).trans ?_
    rw [add_mul, add_mul, Finset.sum_mul]
    refine add_le_add (add_le_add ?_ ?_) (Finset.sum_le_sum fun m _ => ?_)
    · rw [norm_mul, norm_pow]
    · split_ifs with h
      · subst h; simpa using hx.le
      · simp only [norm_zero, one_mul]; positivity
    · split_ifs
      · rw [norm_mul, norm_pow]
      · simp only [norm_zero]; positivity
  have hsa : Summable (fun n => ‖a n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hnorm
      ((summable_geometric_of_lt_one (norm_nonneg _) hx).mul_left _)
  have hx' : ‖-x‖ < 1 := by rwa [norm_neg]
  have hG : HasSum (fun n => (-x) ^ n) (1 + x)⁻¹ := by
    have := hasSum_geometric_of_norm_lt_one hx'
    rwa [sub_neg_eq_add] at this
  have hsg : Summable (fun n => ‖(-x) ^ n‖) := by
    simp only [norm_pow, norm_neg]
    exact summable_geometric_of_lt_one (norm_nonneg _) hx
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsa hsg
  have hsum := (summable_norm_sum_mul_antidiagonal_of_summable_norm hsa hsg).of_norm
  rw [hA.tsum_eq, hG.tsum_eq] at hprod
  have key : ∀ n, ∑ kl ∈ antidiagonal n, a kl.1 * (-x) ^ kl.2 =
      (∑ i ∈ range (n + 1), (-1 : ℂ) ^ (n - i) * ν i) * x ^ n := by
    intro n
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    simp only [ha]
    rw [neg_pow, show x ^ n = x ^ i * x ^ (n - i) by rw [← pow_add, Nat.add_sub_cancel' hin]]
    ring
  have hfinal := hsum.hasSum
  rw [← hprod] at hfinal
  simp_rw [key] at hfinal
  convert hfinal using 1
  rw [← Finset.sum_div, ← Finset.sum_mul]
  generalize ∑ m ∈ Icc 1 s, c m * x ^ m = S
  have h2 : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
  rw [h2]
  field_simp

/-! ## The local objects with the standard characters -/

variable (p : ℕ) [hp : Fact p.Prime] (j : ℕ)

/-- `ψ_n(x) = e(x/pⁿ)`. -/
noncomputable abbrev std (n : ℕ) : AddChar (ZMod (p ^ n)) ℂ := ZMod.stdAddChar

lemma indChar_std (i : ℕ) : indChar p i (std p (i + 1)) = std p i := by
  ext v
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective v
  rw [indChar_apply, mulP_intCast, show ((p : ZMod (p ^ (i + 1))) * (k : ZMod (p ^ (i + 1)))) =
    (((p * k : ℤ)) : ZMod (p ^ (i + 1))) by push_cast; ring]
  simp only [std, ZMod.stdAddChar_coe]
  congr 1
  have : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  push_cast
  field_simp
  ring

/-- `ν_t(pⁿ)`. -/
noncomputable def ν (n : ℕ) (t : ℤ) : ℂ :=
  (cnt (q := p ^ n) j (t : ZMod (p ^ n)) : ℂ) / (Nat.totient (p ^ n) : ℂ)

/-- `R_n(t) = Σ_{u unit} B(pⁿ; u) e(ut/pⁿ)`. -/
noncomputable def Rn (n : ℕ) (t : ℤ) : ℂ :=
  Rsum (std p n) j (t : ZMod (p ^ n)) / (Nat.totient (p ^ n) : ℂ)

/-- `δ_t(pⁿ) = Σ_{i ≤ n} (−1)^{n−i} ν_t(pⁱ)`. -/
noncomputable def δ (n : ℕ) (t : ℤ) : ℂ := ∑ i ∈ range (n + 1), (-1 : ℂ) ^ (n - i) * ν p j i t

/-- `G̃(pⁿ) = p^{−2n} (1 − p^{−2})⁻¹`. -/
noncomputable def Gt (n : ℕ) : ℂ := (p : ℂ)⁻¹ ^ (2 * n) / (1 - (p : ℂ)⁻¹ ^ 2)

lemma ν_zero (t : ℤ) : ν p j 0 t = 1 := by
  have hsub : ∀ a b : ZMod (p ^ 0), a = b := fun a b =>
    (ZMod.subsingleton_iff.mpr (pow_zero p)).elim a b
  unfold ν cnt
  rw [Finset.sum_congr rfl (g := fun _ => 1) (fun b _ => by
    rw [Finset.filter_true_of_mem (fun a _ => hsub _ _), card_univ, ZMod.card, pow_zero])]
  rw [sum_const, card_univ, ZMod.card_units_eq_totient, smul_eq_mul, mul_one]
  have : (Nat.totient (p ^ 0) : ℂ) ≠ 0 := by
    rw [pow_zero, Nat.totient_one]; norm_num
  exact div_self this

lemma κ_val (i : ℕ) : (κ p i : ℂ) = if i = 0 then (p : ℂ) - 1 else p := by
  have h := κ_mul_totient p i
  have hp1 := hp.out.one_lt
  rcases i with _ | i
  · simp only [pow_zero, Nat.totient_one, mul_one, zero_add, pow_one,
      Nat.totient_prime hp.out] at h
    simp [h, Nat.cast_sub hp1.le]
  · rw [Nat.totient_prime_pow_succ hp.out, Nat.totient_prime_pow_succ hp.out] at h
    have hpos : 0 < p ^ i * (p - 1) := Nat.mul_pos (pow_pos (by omega) _) (by omega)
    have : κ p (i + 1) = p := by
      have e : p ^ (i + 1) * (p - 1) = p * (p ^ i * (p - 1)) := by ring
      rw [e] at h
      exact Nat.eq_of_mul_eq_mul_right hpos h
    simp [this]

/-- **Lemma 2 in normalized form**: `ν_{i+1} = c_i ν_i + R_{i+1} p^{−(i+1)}`, with
`c_0 = 1 − 1/p` and `c_i = 1` for `i ≥ 1`. -/
theorem ν_succ (i : ℕ) (t : ℤ) :
    ν p j (i + 1) t = (if i = 0 then 1 - (p : ℂ)⁻¹ else 1) * ν p j i t +
      Rn p j (i + 1) t * (p : ℂ)⁻¹ ^ (i + 1) := by
  have hrec := cnt_rec p i (std p (i + 1)) (ZMod.isPrimitive_stdAddChar _) j
    (t : ZMod (p ^ (i + 1)))
  rw [map_intCast] at hrec
  have hK := κ_val p i
  have hKT : (κ p i : ℂ) * (Nat.totient (p ^ i) : ℂ) = Nat.totient (p ^ (i + 1)) := by
    exact_mod_cast κ_mul_totient p i
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hA : (Nat.totient (p ^ (i + 1)) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (pow_pos hp.out.pos _)).ne'
  have hB : (Nat.totient (p ^ i) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (pow_pos hp.out.pos _)).ne'
  unfold ν Rn
  push_cast at hrec
  generalize (cnt j (t : ZMod (p ^ (i + 1))) : ℂ) = C1 at hrec ⊢
  generalize (cnt j (t : ZMod (p ^ i)) : ℂ) = C0 at hrec ⊢
  generalize Rsum (std p (i + 1)) j (t : ZMod (p ^ (i + 1))) = Rs at hrec ⊢
  generalize (Nat.totient (p ^ (i + 1)) : ℂ) = A at hrec hKT hA ⊢
  generalize (Nat.totient (p ^ i) : ℂ) = B at hrec hKT hB ⊢
  generalize (κ p i : ℂ) = K at hrec hKT hK ⊢
  have hC1 : C1 = (Rs + K * K * ((p : ℂ) ^ i * C0)) / (p : ℂ) ^ (i + 1) := by
    rw [eq_div_iff (pow_ne_zero _ hp0), mul_comm]; exact hrec
  rw [hC1, ← hKT]
  have hp1 : (p : ℂ) - 1 ≠ 0 := by
    have := hp.out.one_lt
    intro h
    have h' : (p : ℂ) = 1 := by linear_combination h
    norm_cast at h'
    omega
  split_ifs at hK ⊢ with hi
  · subst hi
    rw [hK]
    simp only [pow_zero, zero_add, pow_one, one_mul]
    field_simp
    ring
  · rw [hK]
    simp only [inv_pow]
    field_simp
    ring

/-- The closed form of `ν` when `R_n(t) = 0` for `n > s`. -/
lemma ν_closed (t : ℤ) (s : ℕ) (hs : ∀ n, s < n → Rn p j n t = 0) :
    ∀ n, 1 ≤ n → ν p j n t = (1 - (p : ℂ)⁻¹) +
      ∑ m ∈ Icc 1 s, if m ≤ n then Rn p j m t * (p : ℂ)⁻¹ ^ m else 0 := by
  set c : ℕ → ℂ := fun m => Rn p j m t * (p : ℂ)⁻¹ ^ m with hc
  have hS0 : ∑ m ∈ Icc 1 s, (if m ≤ 0 then c m else 0) = 0 :=
    Finset.sum_eq_zero fun m hm => if_neg (by have := (mem_Icc.mp hm).1; omega)
  have hSs : ∀ n, ∑ m ∈ Icc 1 s, (if m ≤ n + 1 then c m else 0) =
      ∑ m ∈ Icc 1 s, (if m ≤ n then c m else 0) + c (n + 1) := by
    intro n
    have e : ∀ m, (if m ≤ n + 1 then c m else 0) =
        (if m ≤ n then c m else 0) + (if m = n + 1 then c m else 0) := by
      intro m
      by_cases h1 : m ≤ n
      · rw [if_pos (by omega), if_pos h1, if_neg (by omega), add_zero]
      · by_cases h2 : m = n + 1
        · rw [if_pos (by omega), if_neg h1, if_pos h2, zero_add]
        · rw [if_neg (by omega), if_neg h1, if_neg h2, add_zero]
    rw [Finset.sum_congr rfl (fun m _ => e m), Finset.sum_add_distrib, Finset.sum_ite_eq']
    congr 1
    split_ifs with h
    · rfl
    · have : s < n + 1 := by
        by_contra hc'; exact h (mem_Icc.mpr ⟨by omega, by omega⟩)
      simp only [hc, hs (n + 1) this, zero_mul]
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [ν_succ, if_pos rfl, ν_zero, hSs 0, hS0]
    simp only [mul_one, zero_add, hc]
  | succ n hn ih =>
    rw [ν_succ, if_neg (by omega), one_mul, ih, hSs n]
    simp only [hc]
    ring

/-- **The `ν`-side of Lemma 3**: if `R_n(t) = 0` for `n > s`, then `ν_t(pⁿ)` is constant for
`n ≥ max(s, 1)`. -/
theorem ν_stable (t : ℤ) (s : ℕ) (hs : ∀ n, s < n → Rn p j n t = 0) (n : ℕ)
    (hn : max s 1 ≤ n) : ν p j n t = ν p j (max s 1) t := by
  rw [ν_closed p j t s hs n (by omega), ν_closed p j t s hs (max s 1) (by omega)]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  have := (mem_Icc.mp hm).2
  rw [if_pos (by omega), if_pos (by omega)]

/-- **Theorem C** (the local identity) at a prime `p`, for any exponent `j`, given that the
levels stop at `s`: `E_p(t) = Σ_n δ_t(pⁿ) p⁻ⁿ = 1 + Σ_{n=1}^{s} G̃(pⁿ) R_n(t)`. -/
theorem theoremC (t : ℤ) (s : ℕ) (hs : ∀ n, s < n → Rn p j n t = 0) :
    HasSum (fun n => δ p j n t * (p : ℂ)⁻¹ ^ n) (1 + ∑ n ∈ Icc 1 s, Gt p n * Rn p j n t) := by
  have hx : ‖(p : ℂ)⁻¹‖ < 1 := by
    rw [norm_inv, Complex.norm_natCast]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have h := series_lemma (p : ℂ)⁻¹ hx s (fun m => Rn p j m t * (p : ℂ)⁻¹ ^ m)
    (fun i => ν p j i t) (ν_zero p j t) (ν_closed p j t s hs)
  unfold δ
  convert h using 2
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold Gt
  rw [two_mul, pow_add]
  ring

/-- The levels stop for `j = 3`: `R_n(t) = 0` for `n ≥ 2` if `p ≠ 3` and for `n ≥ 3` if `p = 3`. -/
theorem Rn_vanish_cubes (t : ℤ) (n : ℕ) (hn : (if p = 3 then 2 else 1) < n) :
    Rn p 3 n t = 0 := by
  have hB : ∀ u : (ZMod (p ^ n))ˣ, Bsum (std p n) 3 (u : ZMod (p ^ n)) = 0 := by
    intro u
    by_cases h3 : p = 3
    · subst h3
      rw [if_pos rfl] at hn
      rcases Nat.lt_or_ge n 4 with h4 | h4
      · obtain rfl : n = 3 := by omega
        exact Bsum_twentyseven _ (ZMod.isPrimitive_stdAddChar _) u
      · exact Bsum_three_pow_vanish n h4 _ (ZMod.isPrimitive_stdAddChar _) u
    · rw [if_neg h3] at hn
      have hnd : ¬ p ∣ 3 := by
        intro hd
        rcases (Nat.prime_three.eq_one_or_self_of_dvd p hd) with h | h
        · exact hp.out.one_lt.ne' h
        · exact h3 h
      exact Bsum_prime_pow_vanish p 3 hnd n (by omega) _ (ZMod.isPrimitive_stdAddChar _) u
  unfold Rn Rsum
  rw [Finset.sum_eq_zero (fun u _ => by rw [hB u, zero_mul]), zero_div]

/-- **Theorem C for cubes**, at every prime `p` and every integer `t`:
`E_p(t) = 1 + Σ_{n=1}^{s_p} G̃(pⁿ) R_n(t)`, with `s_p = 2` for `p = 3` and `s_p = 1` otherwise. -/
theorem theoremC_cubes (t : ℤ) :
    HasSum (fun n => δ p 3 n t * (p : ℂ)⁻¹ ^ n)
      (1 + ∑ n ∈ Icc 1 (if p = 3 then 2 else 1), Gt p n * Rn p 3 n t) :=
  theoremC p 3 t _ (fun n hn => Rn_vanish_cubes p t n hn)

/-- **Theorem C for any exponent `j` at a prime `p ∤ j`**: the levels stop at `1`, so
`E_p(t) = 1 + G̃(p) R_1(t)`. -/
theorem theoremC_coprime (hpj : ¬ p ∣ j) (t : ℤ) :
    HasSum (fun n => δ p j n t * (p : ℂ)⁻¹ ^ n) (1 + Gt p 1 * Rn p j 1 t) := by
  have h := theoremC p j t 1 (fun n hn => by
    unfold Rn Rsum
    rw [Finset.sum_eq_zero (fun u _ => by
      rw [Bsum_prime_pow_vanish p j hpj n (by omega) _ (ZMod.isPrimitive_stdAddChar _) u,
        zero_mul]), zero_div])
  simpa using h

end CubeMurmurations
