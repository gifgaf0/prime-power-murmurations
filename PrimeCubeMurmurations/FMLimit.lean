import PrimeCubeMurmurations.SecondMoment
import PrimeCubeMurmurations.Global

/-!
# Lemma 10: `F_M(t) → f₃(t)`, unconditionally and uniformly in `t`

`F_M(t) = Σ_n δ_t(n) n⁻¹ e^{−n/M}` (`FM`), with `δ_t(n) = Σ_{q ∣ n} λ(n/q) ν_t(q)` (`δA`, equal to the
`δn` of `SecondMoment.lean`). `lemma10`: for `0 < ε < 1/2` there is `C` with
`|F_M(t) − f₃(t)| ≤ C M^{−1/2+ε}` for every `t ∈ ℤ` and `M > 0`.

The paper proves this by shifting a Mellin integral. Here the proof is elementary:
* `ν_t` is multiplicative (`cnt_mul`, by the Chinese remainder theorem), hence so is `δ_t`;
* `δ_t = h ∗ 𝟙_□` with `𝟙_□` the indicator of the squares and `h(pᵉ) = ν_t(pᵉ) − ν_t(pᵉ⁻¹)`
  (`δA_eq_conv`), and `h(pᵉ) = 0` for `e ≥ 3` by Lemma 3;
* `|h(p)| ≤ 4 p^{−1/2}` for `p ≥ 5` (from the Gauss-sum bound on `R₁`), so
  `Σ_b |h(b)| b^{−1/2−ε} ≤ C` uniformly in `t` (`sum_h_le`);
* rearranging, `F_M(t) − f₃(t) = Σ_{b, k} h(b) (bk²)⁻¹ (e^{−bk²/M} − 1)`, and
  `1 − e^{−y} ≤ y^{1/2−ε}` gives the bound;
* `f₃(t) = Σ_n δ_t(n)/n` by comparing Euler products with Theorem D (`f3_eq_tsum`).
-/

open Finset

namespace CubeMurmurations

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! ## Multiplicativity of the local count -/

section CRT

variable {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]

lemma card_hyp_mul (h : q₁.Coprime q₂) (T B : ZMod (q₁ * q₂)) :
    #{α : ZMod (q₁ * q₂) | α * (T - α) = B} =
      #{α : ZMod q₁ | α * ((ZMod.chineseRemainder h T).1 - α) = (ZMod.chineseRemainder h B).1} *
      #{α : ZMod q₂ | α * ((ZMod.chineseRemainder h T).2 - α) = (ZMod.chineseRemainder h B).2} := by
  set e := ZMod.chineseRemainder h
  rw [← card_product]
  refine Finset.card_equiv e.toEquiv (fun α => ?_)
  simp only [mem_filter, mem_univ, true_and, mem_product, RingEquiv.toEquiv_eq_coe,
    EquivLike.coe_coe]
  constructor
  · intro hα
    have := congrArg e hα
    rw [map_mul, map_sub] at this
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  · rintro ⟨h1, h2⟩
    apply e.injective
    rw [map_mul, map_sub]
    exact Prod.ext h1 h2

/-- **`ν_t` is multiplicative**: the local count is multiplicative in the modulus. -/
theorem cnt_mul (h : q₁.Coprime q₂) (t : ℤ) :
    cnt (q := q₁ * q₂) 3 (t : ZMod (q₁ * q₂)) =
      cnt (q := q₁) 3 (t : ZMod q₁) * cnt (q := q₂) 3 (t : ZMod q₂) := by
  set e := ZMod.chineseRemainder h
  let E : (ZMod (q₁ * q₂))ˣ ≃ (ZMod q₁)ˣ × (ZMod q₂)ˣ :=
    ((Units.mapEquiv e.toMulEquiv).trans MulEquiv.prodUnits).toEquiv
  have hE : ∀ x : (ZMod (q₁ * q₂))ˣ, ((E x).1 : ZMod q₁) = (e x).1 ∧ ((E x).2 : ZMod q₂) = (e x).2 :=
    fun x => ⟨rfl, rfl⟩
  have hT : e (t : ZMod (q₁ * q₂)) = ((t : ZMod q₁), (t : ZMod q₂)) := by
    rw [map_intCast]; rfl
  unfold cnt
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← Fintype.sum_equiv E
    (fun x => #{α : ZMod q₁ | α * ((t : ZMod q₁) - α) = ((E x).1 : ZMod q₁) ^ 3} *
      #{α : ZMod q₂ | α * ((t : ZMod q₂) - α) = ((E x).2 : ZMod q₂) ^ 3}) _ (fun x => rfl)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [card_hyp_mul h, hT, map_pow, (hE x).1, (hE x).2]
  rfl

end CRT

/-! ## `ν`, `λ`, `δ` as arithmetic functions -/

/-- `ν_t(q)` (`0` at `q = 0`). -/
noncomputable def νc (t : ℤ) (q : ℕ) : ℂ :=
  if h : q = 0 then 0 else
    haveI : NeZero q := ⟨h⟩
    (cnt (q := q) 3 (t : ZMod q) : ℂ) / (q.totient : ℂ)

lemma νc_eq (t : ℤ) (q : ℕ) [NeZero q] :
    νc t q = (cnt (q := q) 3 (t : ZMod q) : ℂ) / (q.totient : ℂ) := by
  unfold νc; rw [dif_neg (NeZero.ne q)]

lemma νc_one (t : ℤ) : νc t 1 = 1 := by
  rw [νc_eq]
  unfold cnt
  have hu : (univ : Finset (ZMod 1)ˣ) = {1} := by decide
  rw [hu, sum_singleton, Finset.filter_true_of_mem (fun x _ => Subsingleton.elim _ _), card_univ,
    ZMod.card]
  simp

lemma νc_mul (t : ℤ) {m n : ℕ} (h : m.Coprime n) : νc t (m * n) = νc t m * νc t n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.coprime_zero_left] at h; subst h; simp [νc]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.coprime_zero_right] at h; subst h; simp [νc]
  haveI : NeZero m := ⟨hm.ne'⟩
  haveI : NeZero n := ⟨hn.ne'⟩
  rw [νc_eq, νc_eq, νc_eq, cnt_mul h, Nat.totient_mul h]
  push_cast
  rw [div_mul_div_comm]

lemma νc_prime_pow (t : ℤ) (p : ℕ) [Fact p.Prime] (e : ℕ) : νc t (p ^ e) = ν p 3 e t := by
  rw [νc_eq]; rfl

lemma norm_νc_le (t : ℤ) (q : ℕ) : ‖νc t q‖ ≤ q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [νc]
  haveI : NeZero q := ⟨hq.ne'⟩
  rw [νc_eq, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [div_le_iff₀ hφ]
  have : cnt (q := q) 3 (t : ZMod q) ≤ q.totient * q := by
    unfold cnt
    calc ∑ b : (ZMod q)ˣ, #{α : ZMod q | α * ((t : ZMod q) - α) = (b : ZMod q) ^ 3}
        ≤ ∑ _b : (ZMod q)ˣ, q := Finset.sum_le_sum fun b _ => by
          calc _ ≤ #(univ : Finset (ZMod q)) := Finset.card_le_univ _
            _ = q := by rw [card_univ, ZMod.card]
      _ = q.totient * q := by rw [sum_const, card_univ, ZMod.card_units_eq_totient, smul_eq_mul]
  calc (cnt (q := q) 3 (t : ZMod q) : ℝ) ≤ (q.totient * q : ℕ) := by exact_mod_cast this
    _ = q * q.totient := by push_cast; ring

/-- `ν_t` as an arithmetic function. -/
noncomputable def νA (t : ℤ) : ArithmeticFunction ℂ := ⟨νc t, by simp [νc]⟩

/-- The Liouville function as an arithmetic function. -/
noncomputable def lA : ArithmeticFunction ℂ := ⟨fun n => if n = 0 then 0 else (liouv n : ℂ), by simp⟩

lemma νA_mult (t : ℤ) : (νA t).IsMultiplicative :=
  ⟨νc_one t, fun h => νc_mul t h⟩

lemma lA_mult : lA.IsMultiplicative := by
  refine ⟨by simp [lA, liouv], fun {m n} h => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [lA]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [lA]
  show (if m * n = 0 then 0 else (liouv (m * n) : ℂ)) =
    (if m = 0 then 0 else (liouv m : ℂ)) * (if n = 0 then 0 else (liouv n : ℂ))
  rw [if_neg (by positivity), if_neg hm.ne', if_neg hn.ne']
  unfold liouv
  rw [ArithmeticFunction.cardFactors_mul hm.ne' hn.ne', pow_add]
  push_cast; ring

/-- `δ_t = λ ∗ ν_t`. -/
noncomputable def δA (t : ℤ) : ArithmeticFunction ℂ := lA * νA t

lemma δA_mult (t : ℤ) : (δA t).IsMultiplicative := lA_mult.mul (νA_mult t)

/-- `δA` agrees with the `δ_t(n)` of Lemma 8. -/
lemma δA_eq_δn (t : ℤ) (n : ℕ) [NeZero n] : δA t n = δn n t := by
  unfold δA δn
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' (f := fun a b => lA a * νA t b)]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq0 : q ≠ 0 := (Nat.pos_of_mem_divisors hq).ne'
  have hnq : n / q ≠ 0 := (Nat.div_pos (Nat.divisor_le hq) (Nat.pos_of_ne_zero hq0)).ne'
  rw [dif_neg hq0]
  show (if n / q = 0 then 0 else (liouv (n / q) : ℂ)) * νc t q = _
  rw [if_neg hnq, νc, dif_neg hq0]

/-- At prime powers, `δA` is the `δ` of Theorem C. -/
lemma δA_prime_pow (t : ℤ) (p : ℕ) [hp : Fact p.Prime] (k : ℕ) : δA t (p ^ k) = δ p 3 k t := by
  unfold δA δ
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' (f := fun a b => lA a * νA t b),
    Nat.divisors_prime_pow hp.out, Finset.sum_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
  simp only [Function.Embedding.coeFn_mk]
  rw [Nat.pow_div hik hp.out.pos]
  show (if p ^ (k - i) = 0 then 0 else (liouv (p ^ (k - i)) : ℂ)) * νc t (p ^ i) = _
  rw [if_neg (pow_ne_zero _ hp.out.ne_zero), νc_prime_pow]
  unfold liouv
  rw [ArithmeticFunction.cardFactors_apply_prime_pow hp.out]
  push_cast; ring

/-! ## Multiplicative functions from local data -/

/-- The multiplicative function with local values `g p e` (`g p 0 = 1`). -/
noncomputable def ofLocal (g : ℕ → ℕ → ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else n.factorization.prod g, by simp⟩

lemma ofLocal_apply (g : ℕ → ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) :
    ofLocal g n = n.factorization.prod g := by
  show (if n = 0 then 0 else n.factorization.prod g) = _
  rw [if_neg hn]

lemma ofLocal_mult (g : ℕ → ℕ → ℂ) : (ofLocal g).IsMultiplicative := by
  refine ⟨by rw [ofLocal_apply g one_ne_zero]; simp, fun {m n} h => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.coprime_zero_left] at h; subst h; simp [ofLocal]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.coprime_zero_right] at h; subst h; simp [ofLocal]
  rw [ofLocal_apply g (by positivity), ofLocal_apply g hm.ne', ofLocal_apply g hn.ne',
    Nat.factorization_mul_of_coprime h, Finsupp.prod_add_index_of_disjoint h.disjoint_primeFactors]

lemma ofLocal_prime_pow (g : ℕ → ℕ → ℂ) (hg : ∀ p, g p 0 = 1) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ofLocal g (p ^ k) = g p k := by
  rw [ofLocal_apply g (pow_ne_zero _ hp.ne_zero), hp.factorization_pow,
    Finsupp.prod_single_index (hg p)]

/-- The local factor of `h`: `h(pᵉ) = ν_t(pᵉ) − ν_t(pᵉ⁻¹)`, `h(1) = 1`. -/
noncomputable def hloc (t : ℤ) (p e : ℕ) : ℂ := if e = 0 then 1 else νc t (p ^ e) - νc t (p ^ (e - 1))

/-- The local factor of the indicator of the squares. -/
noncomputable def sqloc (_p e : ℕ) : ℂ := if e % 2 = 0 then 1 else 0

noncomputable def hA (t : ℤ) : ArithmeticFunction ℂ := ofLocal (hloc t)
noncomputable def sqA : ArithmeticFunction ℂ := ofLocal sqloc

lemma hloc_zero (t : ℤ) (p : ℕ) : hloc t p 0 = 1 := by simp [hloc]
lemma sqloc_zero (p : ℕ) : sqloc p 0 = 1 := by simp [sqloc]

/-- The convolution identity at a prime power. -/
lemma conv_local (v : ℕ → ℂ) (hv0 : v 0 = 1) (k : ℕ) :
    ∑ i ∈ range (k + 1), (if k - i = 0 then 1 else v (k - i) - v (k - i - 1)) *
        (if i % 2 = 0 then (1 : ℂ) else 0) =
      ∑ i ∈ range (k + 1), (-1 : ℂ) ^ (k - i) * v i := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | k
    · rw [Finset.sum_range_one, Finset.sum_range_one]; simp [hv0]
    · simp [Finset.sum_range_succ, hv0]; ring
    · have h1 := ih k (by omega)
      rw [Finset.sum_range_succ' _ (k + 2), Finset.sum_range_succ' _ (k + 1)]
      rw [Finset.sum_range_succ _ (k + 2), Finset.sum_range_succ _ (k + 1)]
      have e1 : ∀ i ∈ range (k + 1), (if k + 2 - (i + 1 + 1) = 0 then (1 : ℂ) else
          v (k + 2 - (i + 1 + 1)) - v (k + 2 - (i + 1 + 1) - 1)) *
          (if (i + 1 + 1) % 2 = 0 then (1 : ℂ) else 0) =
          (if k - i = 0 then 1 else v (k - i) - v (k - i - 1)) * (if i % 2 = 0 then 1 else 0) := by
        intro i hi
        have : k + 2 - (i + 1 + 1) = k - i := by omega
        rw [this, show (i + 1 + 1) % 2 = i % 2 by omega]
      have e2 : ∀ i ∈ range (k + 1), (-1 : ℂ) ^ (k + 2 - i) * v i = (-1) ^ (k - i) * v i := by
        intro i hi
        have hi' : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
        rw [show k + 2 - i = (k - i) + 2 by omega, pow_add, neg_one_sq, mul_one]
      rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, h1]
      have f1 : (if k + 2 - (0 + 1) = 0 then (1 : ℂ) else
          v (k + 2 - (0 + 1)) - v (k + 2 - (0 + 1) - 1)) *
          (if (0 + 1) % 2 = 0 then (1 : ℂ) else 0) = 0 := by simp
      have f0 : (if k + 2 - 0 = 0 then (1 : ℂ) else v (k + 2 - 0) - v (k + 2 - 0 - 1)) *
          (if 0 % 2 = 0 then (1 : ℂ) else 0) = v (k + 2) - v (k + 1) := by
        rw [if_neg (by omega), if_pos (by norm_num), mul_one]; rfl
      have g1 : (-1 : ℂ) ^ (k + 2 - (k + 1)) = -1 := by rw [show k + 2 - (k + 1) = 1 by omega]; simp
      have g2 : (-1 : ℂ) ^ (k + 2 - (k + 2)) = 1 := by simp
      rw [f1, f0, g1, g2]
      ring

/-- **`δ_t = h ∗ 𝟙_□`**. -/
theorem δA_eq_conv (t : ℤ) : δA t = hA t * sqA := by
  refine (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ (δA_mult t) _
    ((ofLocal_mult _).mul (ofLocal_mult _))).mpr
    (fun p k hp => ?_)
  haveI : Fact p.Prime := ⟨hp⟩
  rw [δA_prime_pow, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (f := fun a b => ofLocal (hloc t) a * ofLocal sqloc b),
    Nat.divisors_prime_pow hp, Finset.sum_map]
  unfold δ
  rw [← conv_local (fun i => ν p 3 i t) (ν_zero p 3 t) k]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
  simp only [Function.Embedding.coeFn_mk]
  rw [Nat.pow_div hik hp.pos, ofLocal_prime_pow _ (hloc_zero t) hp,
    ofLocal_prime_pow _ sqloc_zero hp, hloc, sqloc]
  split_ifs <;> simp_all [νc_prime_pow]

/-! ## The squares -/

lemma sqA_ne_zero {a : ℕ} (ha : sqA a ≠ 0) : ∃ m : ℕ, a = (m + 1) ^ 2 := by
  have ha0 : a ≠ 0 := by rintro rfl; exact ha (by simp [sqA, ofLocal])
  rw [sqA, ofLocal_apply _ ha0] at ha
  unfold Finsupp.prod at ha
  have hev : ∀ p ∈ a.factorization.support, a.factorization p % 2 = 0 := by
    intro p hp
    by_contra hne
    apply ha
    exact Finset.prod_eq_zero hp (by simp [sqloc, hne])
  set m := a.factorization.prod (fun p e => p ^ (e / 2))
  have hm : a = m ^ 2 := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self ha0]
    unfold Finsupp.prod
    rw [show m ^ 2 = ∏ p ∈ a.factorization.support, (p ^ (a.factorization p / 2)) ^ 2 by
      simp only [m, Finsupp.prod]; rw [Finset.prod_pow]]
    refine Finset.prod_congr rfl fun p hp => ?_
    simp only
    rw [← pow_mul, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (hev p hp))]
  have hm0 : m ≠ 0 := by rintro h; rw [h] at hm; simp at hm; exact ha0 hm
  exact ⟨m - 1, by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)]; exact hm⟩

lemma sqA_sq (m : ℕ) : sqA ((m + 1) ^ 2) = 1 := by
  rw [sqA, ofLocal_apply _ (by positivity), Nat.factorization_pow]
  unfold Finsupp.prod
  refine Finset.prod_eq_one fun p hp => ?_
  show (if ((2 • (m + 1).factorization) p) % 2 = 0 then (1 : ℂ) else 0) = 1
  rw [Finsupp.smul_apply, smul_eq_mul, Nat.mul_mod_right, if_pos rfl]

lemma sqA_cases (a : ℕ) : sqA a = 0 ∨ sqA a = 1 := by
  by_cases h : sqA a = 0
  · exact Or.inl h
  · obtain ⟨m, rfl⟩ := sqA_ne_zero h; exact Or.inr (sqA_sq m)

/-! ## Rearranging a Dirichlet convolution -/

lemma hasSum_conv {R : Type*} [NormedCommRing R] [CompleteSpace R]
    (f g : ArithmeticFunction R) (w : ℕ → R)
    (hs : Summable (fun x : ℕ × ℕ => f x.1 * g x.2 * w (x.1 * x.2))) :
    HasSum (fun n => (f * g) n * w n) (∑' x : ℕ × ℕ, f x.1 * g x.2 * w (x.1 * x.2)) := by
  set F : ℕ × ℕ → R := fun x => f x.1 * g x.2 * w (x.1 * x.2)
  have h1 : HasSum (F ∘ (Equiv.sigmaFiberEquiv (fun x : ℕ × ℕ => x.1 * x.2))) (∑' x, F x) :=
    (Equiv.hasSum_iff _).mpr hs.hasSum
  refine h1.sigma (fun n => ?_)
  simp only [Function.comp, Equiv.sigmaFiberEquiv_apply]
  rcases eq_or_ne n 0 with rfl | hn
  · have : ∀ c : {x : ℕ × ℕ // x.1 * x.2 = 0}, F c.1 = 0 := by
      rintro ⟨⟨a, b⟩, hab⟩
      show f a * g b * w (a * b) = 0
      simp only at hab
      rcases mul_eq_zero.mp hab with h | h
      · rw [h, ArithmeticFunction.map_zero, zero_mul, zero_mul]
      · rw [h, ArithmeticFunction.map_zero, mul_zero, zero_mul]
    simp only [this, ArithmeticFunction.map_zero, zero_mul]
    exact hasSum_zero
  · let e : {x : ℕ × ℕ // x.1 * x.2 = n} ≃ {x // x ∈ n.divisorsAntidiagonal} :=
      Equiv.subtypeEquivRight (fun x => by rw [Nat.mem_divisorsAntidiagonal]; simp [hn])
    have h2 := Finset.hasSum (n.divisorsAntidiagonal) F
    have h3 : (f * g) n * w n = ∑ x ∈ n.divisorsAntidiagonal, F x := by
      rw [ArithmeticFunction.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [F, (Nat.mem_divisorsAntidiagonal.mp hx).1]
    rw [h3]
    exact (e.hasSum_iff).mpr h2

/-! ## Bounds for `h` -/


lemma hloc_vanish (t : ℤ) (p : ℕ) (hp : p.Prime) (e : ℕ) (he : 3 ≤ e) : hloc t p e = 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hs := ν_stable p 3 t (if p = 3 then 2 else 1) (fun n hn => Rn_vanish_cubes p t n hn)
  have hmax : max (if p = 3 then 2 else 1) 1 ≤ 2 := by split_ifs <;> simp
  rw [hloc, if_neg (by omega), νc_prime_pow, νc_prime_pow, hs e (by omega), hs (e - 1) (by omega),
    sub_self]

lemma norm_hloc_le (t : ℤ) (p e : ℕ) (hp : 1 ≤ p) (he : 1 ≤ e) : ‖hloc t p e‖ ≤ 2 * (p : ℝ) ^ e := by
  rw [hloc, if_neg (by omega)]
  calc ‖νc t (p ^ e) - νc t (p ^ (e - 1))‖ ≤ ‖νc t (p ^ e)‖ + ‖νc t (p ^ (e - 1))‖ :=
        norm_sub_le _ _
    _ ≤ (p ^ e : ℕ) + (p ^ (e - 1) : ℕ) := add_le_add (norm_νc_le _ _) (norm_νc_le _ _)
    _ ≤ 2 * (p : ℝ) ^ e := by
        push_cast
        have : (p : ℝ) ^ (e - 1) ≤ (p : ℝ) ^ e :=
          pow_le_pow_right₀ (by exact_mod_cast hp) (by omega)
        linarith

/-- `|h(p)| ≤ 4 p^{−1/2}` for `p ≥ 5`, from the Gauss-sum bound on `R₁(t)`. -/
lemma norm_hloc_one_le (t : ℤ) (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ‖hloc t p 1‖ ≤ 4 / Real.sqrt p := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact (p ^ 1).Prime := ⟨by rw [pow_one]; exact hp⟩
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
  have hν1 : ν p 3 1 t = (1 - (p : ℂ)⁻¹) + Rn p 3 1 t * (p : ℂ)⁻¹ := by
    have := ν_succ p 3 0 t
    rw [if_pos rfl, ν_zero, mul_one, zero_add, pow_one] at this
    exact this
  have hh : hloc t p 1 = (Rn p 3 1 t - 1) * (p : ℂ)⁻¹ := by
    rw [hloc, if_neg one_ne_zero, Nat.sub_self, pow_zero, νc_one, νc_prime_pow, hν1]
    ring
  rw [hh, norm_mul, norm_inv, Complex.norm_natCast]
  set s := Real.sqrt (p : ℝ)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hss : s ^ 2 = p := Real.sq_sqrt (by linarith)
  have hs2 : 2 ≤ s := by nlinarith
  have h1 : ‖Rn p 3 1 t - 1‖ ≤ 2 + 3 * s := by
    calc ‖Rn p 3 1 t - 1‖ ≤ ‖Rn p 3 1 t‖ + 1 := by
          have := norm_sub_le (Rn p 3 1 t) 1; simpa using this
      _ ≤ (((p : ℝ) - 1) + 2 * p * s) / ((p : ℝ) - 1) + 1 := by linarith
      _ ≤ 2 + 3 * s := by
          rw [div_add_one (by linarith), div_le_iff₀ (by linarith)]
          nlinarith
  calc ‖Rn p 3 1 t - 1‖ * (p : ℝ)⁻¹ ≤ (2 + 3 * s) * (p : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ 4 / s := by
        rw [← hss]
        field_simp
        nlinarith

lemma pow_rpow_swap {x : ℝ} (hx : 0 ≤ x) (e : ℕ) (σ : ℝ) : (x ^ e) ^ σ = (x ^ σ) ^ e := by
  rw [← Real.rpow_natCast x e, ← Real.rpow_mul hx, ← Real.rpow_natCast (x ^ σ) e,
    ← Real.rpow_mul hx, mul_comm]

/-- `F(b) = |h(b)| b^{−σ}`. -/
noncomputable def hw (t : ℤ) (σ : ℝ) (b : ℕ) : ℝ := ‖hA t b‖ * ((b : ℝ) ^ σ)⁻¹

/-- The comparison constant `B_ε = 200² exp(4 Σ n^{−1−ε})`. -/
noncomputable def Bε (ε : ℝ) : ℝ := 200 * 200 * Real.exp (4 * ∑' n : ℕ, ((n : ℝ) ^ (1 + ε))⁻¹)

section Bounds

variable (ε : ℝ) (hε : 0 < ε)
include hε

lemma summable_inv_rpow : Summable (fun n : ℕ => ((n : ℝ) ^ (1 + ε))⁻¹) :=
  Real.summable_nat_rpow_inv.mpr (by linarith)

lemma local_hw_le (t : ℤ) (p : ℕ) (hp : p.Prime) :
    ∑ e ∈ range 4, hw t (1 / 2 + ε) (p ^ e) ≤
      ((if p = 2 then 200 else 1) * (if p = 3 then 200 else 1)) *
        (1 + 4 * ((p : ℝ) ^ (1 + ε))⁻¹) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hval : ∀ e, hw t (1 / 2 + ε) (p ^ e) = ‖hloc t p e‖ * (((p : ℝ) ^ (1 / 2 + ε)) ^ e)⁻¹ := by
    intro e
    rw [hw, hA, ofLocal_prime_pow _ (hloc_zero t) hp]
    push_cast
    rw [pow_rpow_swap hp0.le]
  have hpow1 : ∀ e, 1 ≤ ((p : ℝ) ^ (1 / 2 + ε)) ^ e := fun e =>
    one_le_pow₀ (Real.one_le_rpow (by linarith) (by linarith))
  have hsmall : ∀ e, 1 ≤ e → hw t (1 / 2 + ε) (p ^ e) ≤ 2 * (p : ℝ) ^ e := by
    intro e he
    rw [hval]
    calc ‖hloc t p e‖ * (((p : ℝ) ^ (1 / 2 + ε)) ^ e)⁻¹ ≤ ‖hloc t p e‖ * 1 :=
          mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (hpow1 e)) (norm_nonneg _)
      _ ≤ 2 * (p : ℝ) ^ e := by rw [mul_one]; exact norm_hloc_le t p e hp.one_lt.le he
  have h0 : hw t (1 / 2 + ε) (p ^ 0) = 1 := by rw [hval]; simp [hloc]
  have h3 : hw t (1 / 2 + ε) (p ^ 3) = 0 := by rw [hval, hloc_vanish t p hp 3 le_rfl]; simp
  have hnn : 0 ≤ ((p : ℝ) ^ (1 + ε))⁻¹ := by positivity
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h3, add_zero]
  by_cases hp23 : p = 2 ∨ p = 3
  · have hle : (p : ℝ) ≤ 3 := by rcases hp23 with rfl | rfl <;> norm_num
    have a1 := hsmall 1 le_rfl
    have a2 := hsmall 2 (by norm_num)
    have hp3 : (p : ℝ) ^ 2 ≤ 9 := by nlinarith
    have hfac : (200 : ℝ) ≤ (if p = 2 then 200 else 1) * (if p = 3 then 200 else 1) := by
      rcases hp23 with rfl | rfl <;> norm_num
    calc 1 + hw t (1 / 2 + ε) (p ^ 1) + hw t (1 / 2 + ε) (p ^ 2) ≤ 200 := by
          simp only [pow_one] at a1 ⊢; nlinarith
      _ ≤ (if p = 2 then 200 else 1) * (if p = 3 then 200 else 1) * 1 := by linarith
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · push Not at hp23
    have hp5 : 5 ≤ p := by
      have := hp.two_le
      rcases Nat.lt_or_ge p 5 with h | h
      · interval_cases p <;> first | (simp_all; done) | exact absurd hp (by decide)
      · exact h
    rw [if_neg hp23.1, if_neg hp23.2, one_mul, one_mul]
    have h2 : hw t (1 / 2 + ε) (p ^ 2) = 0 := by
      rw [hval]
      have : hloc t p 2 = 0 := by
        haveI : Fact p.Prime := ⟨hp⟩
        have hs := ν_stable p 3 t 1 (fun n hn => Rn_vanish_cubes p t n (by simp [hp23.2]; omega))
        rw [hloc, if_neg (by norm_num), νc_prime_pow, νc_prime_pow, hs 2 (by norm_num),
          hs (2 - 1) (by norm_num), sub_self]
      rw [this]; simp
    rw [h2, add_zero, hval, pow_one]
    have hb := norm_hloc_one_le t p hp hp5
    have hsq : Real.sqrt p = (p : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    have : ‖hloc t p 1‖ * ((p : ℝ) ^ (1 / 2 + ε))⁻¹ ≤ 4 * ((p : ℝ) ^ (1 + ε))⁻¹ := by
      calc ‖hloc t p 1‖ * ((p : ℝ) ^ (1 / 2 + ε))⁻¹ ≤ 4 / Real.sqrt p * ((p : ℝ) ^ (1 / 2 + ε))⁻¹ :=
            mul_le_mul_of_nonneg_right hb (by positivity)
        _ = 4 * ((p : ℝ) ^ (1 + ε))⁻¹ := by
            have key : (p : ℝ) ^ (1 + ε) = Real.sqrt p * (p : ℝ) ^ (1 / 2 + ε) := by
              rw [hsq, ← Real.rpow_add hp0]; ring_nf
            rw [key, mul_inv, div_eq_mul_inv]
            ring
    linarith

/-- **The uniform bound** `Σ_b |h(b)| b^{−1/2−ε} ≤ B_ε`, for every `t`. -/
theorem sum_hw_le (t : ℤ) (u : Finset ℕ) : ∑ b ∈ u, hw t (1 / 2 + ε) b ≤ Bε ε := by
  have hmulA := ofLocal_mult (hloc t)
  refine sum_le_of_multiplicative' (F := hw t (1 / 2 + ε)) (fun _ => by unfold hw; positivity)
    (by simp [hw]) (by simp [hw, hA, hmulA.map_one]) (fun {m n} h => ?_)
    (fun {p} hp e he => ?_) (fun S hS => ?_) u
  · unfold hw
    rw [show hA t (m * n) = hA t m * hA t n from hmulA.map_mul_of_coprime h, norm_mul]
    push_cast
    rw [Real.mul_rpow (by positivity) (by positivity), mul_inv]
    ring
  · show hw t (1 / 2 + ε) (p ^ e) = 0
    rw [hw, hA, ofLocal_prime_pow _ (hloc_zero t) hp, hloc_vanish t p hp e (by omega)]
    simp
  · have hh0 : ∀ n : ℕ, 0 ≤ ((n : ℝ) ^ (1 + ε))⁻¹ := fun n => by positivity
    calc ∏ p ∈ S, ∑ e ∈ range 4, hw t (1 / 2 + ε) (p ^ e)
        ≤ ∏ p ∈ S, (((if p = 2 then (200 : ℝ) else 1) * (if p = 3 then 200 else 1)) *
            (1 + 4 * ((p : ℝ) ^ (1 + ε))⁻¹)) :=
          Finset.prod_le_prod₀ (fun p _ => Finset.sum_nonneg fun _ _ => by unfold hw; positivity)
            (fun p hp => local_hw_le ε hε t p (hS p hp))
      _ = (∏ p ∈ S, (if p = 2 then (200 : ℝ) else 1)) * (∏ p ∈ S, (if p = 3 then (200 : ℝ) else 1)) *
            ∏ p ∈ S, (1 + 4 * ((p : ℝ) ^ (1 + ε))⁻¹) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      _ ≤ 200 * 200 * Real.exp (4 * ∑' n : ℕ, ((n : ℝ) ^ (1 + ε))⁻¹) := by
          have h1 : ∏ p ∈ S, (if p = 2 then (200 : ℝ) else 1) ≤ 200 := by
            rw [Finset.prod_ite_eq']; split_ifs <;> norm_num
          have h2 : ∏ p ∈ S, (if p = 3 then (200 : ℝ) else 1) ≤ 200 := by
            rw [Finset.prod_ite_eq']; split_ifs <;> norm_num
          have h3 : ∏ p ∈ S, (1 + 4 * ((p : ℝ) ^ (1 + ε))⁻¹) ≤
              Real.exp (4 * ∑' n : ℕ, ((n : ℝ) ^ (1 + ε))⁻¹) := by
            calc ∏ p ∈ S, (1 + 4 * ((p : ℝ) ^ (1 + ε))⁻¹)
                ≤ ∏ p ∈ S, Real.exp (4 * ((p : ℝ) ^ (1 + ε))⁻¹) :=
                  Finset.prod_le_prod₀ (fun p _ => by have := hh0 p; positivity)
                    (fun p _ => by linarith [Real.add_one_le_exp (4 * ((p : ℝ) ^ (1 + ε))⁻¹)])
              _ = Real.exp (4 * ∑ p ∈ S, ((p : ℝ) ^ (1 + ε))⁻¹) := by
                  rw [Finset.mul_sum, Real.exp_sum]
              _ ≤ Real.exp (4 * ∑' n : ℕ, ((n : ℝ) ^ (1 + ε))⁻¹) := by
                  apply Real.exp_le_exp.mpr
                  apply mul_le_mul_of_nonneg_left _ (by norm_num)
                  exact (summable_inv_rpow ε hε).sum_le_tsum _ (fun n _ => hh0 n)
          have h10 : 0 ≤ ∏ p ∈ S, (if p = 2 then (200 : ℝ) else 1) :=
            Finset.prod_nonneg (fun p _ => by split_ifs <;> norm_num)
          have h20 : 0 ≤ ∏ p ∈ S, (if p = 3 then (200 : ℝ) else 1) :=
            Finset.prod_nonneg (fun p _ => by split_ifs <;> norm_num)
          have h30 : 0 ≤ ∏ p ∈ S, (1 + 4 * ((p : ℝ) ^ (1 + ε))⁻¹) :=
            Finset.prod_nonneg (fun p _ => by have := hh0 p; positivity)
          gcongr
      _ = Bε ε := by unfold Bε; ring

lemma summable_hw (t : ℤ) : Summable (hw t (1 / 2 + ε)) :=
  summable_of_sum_le (fun _ => by unfold hw; positivity) (sum_hw_le ε hε t)

lemma tsum_hw_le (t : ℤ) : ∑' b, hw t (1 / 2 + ε) b ≤ Bε ε :=
  (summable_hw ε hε t).tsum_le_of_sum_le (sum_hw_le ε hε t)

end Bounds

/-! ## The square sum -/

/-- `v_σ(a) = 𝟙_□(a) a^{−σ}`, summable for `σ > 1/2`. -/
lemma summable_sq_rpow (σ : ℝ) (hσ : 1 / 2 < σ) :
    Summable (fun a : ℕ => ‖sqA a‖ * ((a : ℝ) ^ σ)⁻¹) ∧
      ∑' a : ℕ, ‖sqA a‖ * ((a : ℝ) ^ σ)⁻¹ = ∑' m : ℕ, ((((m + 1 : ℕ) : ℝ)) ^ (2 * σ))⁻¹ := by
  set g : ℕ → ℕ := fun m => (m + 1) ^ 2
  have hg : Function.Injective g := by
    intro x y hxy
    simp only [g] at hxy
    have := Nat.pow_left_injective (by norm_num : 2 ≠ 0) hxy
    omega
  have hsupp : Function.support (fun a : ℕ => ‖sqA a‖ * ((a : ℝ) ^ σ)⁻¹) ⊆ Set.range g := by
    intro a ha
    have : sqA a ≠ 0 := by
      intro h; apply ha; simp [h]
    obtain ⟨m, rfl⟩ := sqA_ne_zero this
    exact ⟨m, rfl⟩
  have hcomp : (fun a : ℕ => ‖sqA a‖ * ((a : ℝ) ^ σ)⁻¹) ∘ g =
      fun m : ℕ => ((((m + 1 : ℕ) : ℝ)) ^ (2 * σ))⁻¹ := by
    funext m
    simp only [Function.comp, g, sqA_sq, norm_one, one_mul]
    push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hs : Summable (fun m : ℕ => ((((m + 1 : ℕ) : ℝ)) ^ (2 * σ))⁻¹) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr (by linarith))
  refine ⟨?_, ?_⟩
  · rw [← hg.summable_iff (fun x hx => by
      by_contra h; exact hx (hsupp (Function.mem_support.mpr h)))]
    rw [hcomp]; exact hs
  · rw [← hg.tsum_eq hsupp]
    exact congrArg (fun f => ∑' m, f m) hcomp

/-! ## Lemma 10 -/

/-- `F_M(t) = Σ_n δ_t(n) n⁻¹ e^{−n/M}`. -/
noncomputable def FM (t : ℤ) (M : ℝ) : ℂ :=
  ∑' n : ℕ, δA t n * ((n : ℂ)⁻¹ * (Real.exp (-(n : ℝ) / M) : ℂ))

/-- The weights `w(n) = n⁻¹ e^{−n/M}` and `w(n) = n⁻¹`. -/
noncomputable def wM (M : ℝ) (n : ℕ) : ℂ := (n : ℂ)⁻¹ * (Real.exp (-(n : ℝ) / M) : ℂ)
noncomputable def w1 (n : ℕ) : ℂ := (n : ℂ)⁻¹

section Main

variable (ε : ℝ) (hε : 0 < ε) (hε2 : ε < 1 / 2)
include hε hε2

/-- Any weight with `|w(n)| ≤ c n^{−1}` gives a summable convolution family. -/
lemma summable_family (t : ℤ) (w : ℕ → ℂ) (c : ℝ) (hwb : ∀ n, ‖w n‖ ≤ c * ((n : ℝ))⁻¹) :
    Summable (fun x : ℕ × ℕ => hA t x.1 * sqA x.2 * w (x.1 * x.2)) := by
  have h1 : Summable (fun b : ℕ => hw t (1 / 2 + ε) b) := summable_hw ε hε t
  have h2 := (summable_sq_rpow (1 / 2 + ε) (by linarith)).1
  have hprod := Summable.mul_of_nonneg h1 h2 (fun _ => by unfold hw; positivity)
    (fun _ => by positivity)
  refine Summable.of_norm_bounded (hprod.mul_left c) (fun x => ?_)
  obtain ⟨b, a⟩ := x
  simp only
  rw [norm_mul, norm_mul]
  have hc : 0 ≤ c := by
    have := hwb 1; simp at this; linarith [norm_nonneg (w 1)]
  have hwn : ∀ b, 0 ≤ hw t (1 / 2 + ε) b := fun b => by unfold hw; positivity
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp only [hA, ofLocal, ArithmeticFunction.coe_mk, if_true, norm_zero, zero_mul]
    exact mul_nonneg hc (mul_nonneg (hwn 0) (by positivity))
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [sqA, ofLocal, ArithmeticFunction.coe_mk, if_true, norm_zero, mul_zero, zero_mul]
    first | exact le_rfl | exact mul_nonneg hc (mul_nonneg (hwn b) (by positivity))
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hwb' := hwb (b * a)
  push_cast at hwb'
  have hσ : 0 ≤ 1 / 2 + ε := by linarith
  have hbσ : ((b : ℝ))⁻¹ ≤ ((b : ℝ) ^ (1 / 2 + ε))⁻¹ := by
    apply inv_anti₀ (by positivity)
    calc (b : ℝ) ^ (1 / 2 + ε) ≤ (b : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)
      _ = b := Real.rpow_one _
  have haσ : ((a : ℝ))⁻¹ ≤ ((a : ℝ) ^ (1 / 2 + ε))⁻¹ := by
    apply inv_anti₀ (by positivity)
    calc (a : ℝ) ^ (1 / 2 + ε) ≤ (a : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le ha1 (by linarith)
      _ = a := Real.rpow_one _
  unfold hw
  calc ‖hA t b‖ * ‖sqA a‖ * ‖w (b * a)‖ ≤ ‖hA t b‖ * ‖sqA a‖ * (c * ((b : ℝ) * a)⁻¹) :=
        mul_le_mul_of_nonneg_left hwb' (by positivity)
    _ = c * ((‖hA t b‖ * (b : ℝ)⁻¹) * (‖sqA a‖ * (a : ℝ)⁻¹)) := by rw [mul_inv]; ring
    _ ≤ c * ((‖hA t b‖ * ((b : ℝ) ^ (1 / 2 + ε))⁻¹) * (‖sqA a‖ * ((a : ℝ) ^ (1 / 2 + ε))⁻¹)) := by
        gcongr
    _ = _ := rfl

lemma norm_wM_le (M : ℝ) (hM : 0 < M) (n : ℕ) : ‖wM M n‖ ≤ 1 * ((n : ℝ))⁻¹ := by
  rw [wM, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), one_mul]
  have : Real.exp (-(n : ℝ) / M) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simp) hM.le)
  calc ((n : ℝ))⁻¹ * Real.exp (-(n : ℝ) / M) ≤ ((n : ℝ))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := mul_one _

lemma norm_w1_le (n : ℕ) : ‖w1 n‖ ≤ 1 * ((n : ℝ))⁻¹ := by
  rw [w1, norm_inv, Complex.norm_natCast, one_mul]

end Main

/-! ## The main estimate -/

/-- `1 − e^{−y} ≤ y^α` for `y ≥ 0`, `0 ≤ α ≤ 1`. -/
lemma one_sub_exp_le (y α : ℝ) (hy : 0 ≤ y) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    1 - Real.exp (-y) ≤ y ^ α := by
  rcases le_or_gt y 1 with h1 | h1
  · rcases eq_or_lt_of_le hy with h0 | h0
    · subst h0; simp; exact Real.rpow_nonneg (le_refl 0) α
    have e1 : 1 - Real.exp (-y) ≤ y := by linarith [Real.add_one_le_exp (-y)]
    have e2 : y ≤ y ^ α := by
      calc y = y ^ (1 : ℝ) := (Real.rpow_one y).symm
        _ ≤ y ^ α := Real.rpow_le_rpow_of_exponent_ge h0 h1 hα1
    linarith
  · have : 1 ≤ y ^ α := Real.one_le_rpow h1.le hα0
    linarith [Real.exp_pos (-y)]

section Main2

variable (ε : ℝ) (hε : 0 < ε) (hε2 : ε < 1 / 2)
include hε hε2

/-- The weight difference: `|n⁻¹ e^{−n/M} − n⁻¹| ≤ M^{−(1/2−ε)} n^{−(1/2+ε)}`. -/
lemma norm_wM_sub_le (M : ℝ) (hM : 0 < M) (n : ℕ) :
    ‖wM M n - w1 n‖ ≤ M ^ (-(1 / 2 - ε)) * ((n : ℝ) ^ (1 / 2 + ε))⁻¹ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [wM, w1]; positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e : wM M n - w1 n = (((n : ℝ)⁻¹ * (Real.exp (-(n : ℝ) / M) - 1) : ℝ) : ℂ) := by
    simp only [wM, w1]; push_cast; ring
  have hexp : Real.exp (-(n : ℝ) / M) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hM.le
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hn0),
    abs_of_nonpos (by linarith)]
  have hy : 0 ≤ (n : ℝ) / M := by positivity
  have hb := one_sub_exp_le ((n : ℝ) / M) (1 / 2 - ε) hy (by linarith) (by linarith)
  calc (n : ℝ)⁻¹ * -(Real.exp (-(n : ℝ) / M) - 1) = (n : ℝ)⁻¹ * (1 - Real.exp (-((n : ℝ) / M))) := by
        rw [neg_div]; ring
    _ ≤ (n : ℝ)⁻¹ * ((n : ℝ) / M) ^ (1 / 2 - ε) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = M ^ (-(1 / 2 - ε)) * ((n : ℝ) ^ (1 / 2 + ε))⁻¹ := by
        rw [Real.div_rpow hn0.le hM.le, Real.rpow_neg hM.le]
        have : (n : ℝ) ^ (1 / 2 + ε) = (n : ℝ) * ((n : ℝ) ^ (1 / 2 - ε))⁻¹ := by
          rw [show (1 / 2 + ε) = 1 - (1 / 2 - ε) by ring, Real.rpow_sub hn0, Real.rpow_one,
            div_eq_mul_inv]
        rw [this]
        have : (0 : ℝ) < (n : ℝ) ^ (1 / 2 - ε) := Real.rpow_pos_of_pos hn0 _
        field_simp

/-- The square sum `Z_ε = Σ_m (m+1)^{−(1+2ε)}`. -/
noncomputable def Zε (ε : ℝ) : ℝ := ∑' m : ℕ, ((((m + 1 : ℕ) : ℝ)) ^ (2 * (1 / 2 + ε)))⁻¹

lemma hasSum_FM (t : ℤ) (M : ℝ) (hM : 0 < M) :
    HasSum (fun n => δA t n * wM M n) (∑' x : ℕ × ℕ, hA t x.1 * sqA x.2 * wM M (x.1 * x.2)) := by
  rw [δA_eq_conv]
  exact hasSum_conv _ _ _ (summable_family ε hε hε2 t _ 1 (norm_wM_le ε hε hε2 M hM))

lemma hasSum_F1 (t : ℤ) :
    HasSum (fun n => δA t n * w1 n) (∑' x : ℕ × ℕ, hA t x.1 * sqA x.2 * w1 (x.1 * x.2)) := by
  rw [δA_eq_conv]
  exact hasSum_conv _ _ _ (summable_family ε hε hε2 t _ 1 (norm_w1_le ε hε hε2))

/-- `|δ_t(n)|/n` is summable. -/
lemma summable_norm_δA (t : ℤ) : Summable (fun n => ‖δA t n * w1 n‖) := by
  let hR : ArithmeticFunction ℝ := ⟨fun n => ‖hA t n‖, by simp⟩
  let sR : ArithmeticFunction ℝ := ⟨fun n => ‖sqA n‖, by simp⟩
  have hfam : Summable (fun x : ℕ × ℕ => hR x.1 * sR x.2 * ((x.1 * x.2 : ℕ) : ℝ)⁻¹) := by
    have h1 := summable_hw ε hε t
    have h2 := (summable_sq_rpow (1 / 2 + ε) (by linarith)).1
    have hprod := Summable.mul_of_nonneg h1 h2 (fun _ => by unfold hw; positivity)
      (fun _ => by positivity)
    refine Summable.of_nonneg_of_le (fun x => by
      show 0 ≤ ‖hA t x.1‖ * ‖sqA x.2‖ * ((x.1 * x.2 : ℕ) : ℝ)⁻¹
      positivity) (fun x => ?_) hprod
    obtain ⟨b, a⟩ := x
    simp only [hR, sR, ArithmeticFunction.coe_mk, hw]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp [hA, ofLocal]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [sqA, ofLocal]
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hbσ : ((b : ℝ))⁻¹ ≤ ((b : ℝ) ^ (1 / 2 + ε))⁻¹ := by
      apply inv_anti₀ (by positivity)
      calc (b : ℝ) ^ (1 / 2 + ε) ≤ (b : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)
        _ = b := Real.rpow_one _
    have haσ : ((a : ℝ))⁻¹ ≤ ((a : ℝ) ^ (1 / 2 + ε))⁻¹ := by
      apply inv_anti₀ (by positivity)
      calc (a : ℝ) ^ (1 / 2 + ε) ≤ (a : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le ha1 (by linarith)
        _ = a := Real.rpow_one _
    push_cast
    rw [mul_inv]
    calc ‖hA t b‖ * ‖sqA a‖ * ((b : ℝ)⁻¹ * (a : ℝ)⁻¹) = (‖hA t b‖ * (b : ℝ)⁻¹) * (‖sqA a‖ * (a : ℝ)⁻¹) := by
          ring
      _ ≤ (‖hA t b‖ * ((b : ℝ) ^ (1 / 2 + ε))⁻¹) * (‖sqA a‖ * ((a : ℝ) ^ (1 / 2 + ε))⁻¹) := by
          gcongr
  have hconv := (hasSum_conv hR sR (fun n => ((n : ℕ) : ℝ)⁻¹) hfam).summable
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hconv
  rw [δA_eq_conv, norm_mul, w1, norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  refine le_trans (norm_sum_le _ _) (le_of_eq ?_)
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [norm_mul]; rfl

/-- **`f₃(t) = Σ_n δ_t(n)/n`**, by comparing Euler products with Theorem D. -/
theorem f3_eq_tsum (t : ℤ) : f3 t = ∑' n, δA t n * w1 n := by
  have hmul := δA_mult t
  have h1 : δA t 1 * w1 1 = 1 := by rw [hmul.map_one, w1]; simp
  have hm : ∀ {m n : ℕ}, m.Coprime n → δA t (m * n) * w1 (m * n) =
      δA t m * w1 m * (δA t n * w1 n) := by
    intro m n h
    rw [hmul.map_mul_of_coprime h, w1, w1, w1]
    push_cast
    rw [mul_inv]; ring
  have h0 : δA t 0 * w1 0 = 0 := by simp
  have hEP := EulerProduct.eulerProduct_hasProd (f := fun n => δA t n * w1 n) h1 hm
    (summable_norm_δA ε hε hε2 t) h0
  have e : (fun p : Nat.Primes => ∑' e, δA t ((p : ℕ) ^ e) * w1 ((p : ℕ) ^ e)) = EP t := by
    funext p
    haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
    unfold EP Eloc
    congr 1
    funext e
    rw [δA_prime_pow, w1]
    push_cast
    rw [inv_pow]
  rw [e] at hEP
  exact (theoremD t).2.2.unique hEP

/-- **Lemma 10**: for `0 < ε < 1/2` there is `C` with `|F_M(t) − f₃(t)| ≤ C M^{−1/2+ε}` for every
`t ∈ ℤ` and every `M > 0`. -/
theorem lemma10 : ∃ C : ℝ, 0 < C ∧ ∀ (t : ℤ) (M : ℝ), 0 < M →
    ‖FM t M - f3 t‖ ≤ C * M ^ (-(1 / 2 : ℝ) + ε) := by
  have hZ := summable_sq_rpow (1 / 2 + ε) (by linarith)
  set Z := ∑' a : ℕ, ‖sqA a‖ * ((a : ℝ) ^ (1 / 2 + ε))⁻¹
  have hZ0 : 0 ≤ Z := tsum_nonneg (fun _ => by positivity)
  have hB0 : 0 ≤ Bε ε := by unfold Bε; positivity
  refine ⟨Bε ε * Z + 1, by positivity, fun t M hM => ?_⟩
  have hF := hasSum_FM ε hε hε2 t M hM
  have h1 := hasSum_F1 ε hε hε2 t
  have hFM : FM t M = ∑' n, δA t n * wM M n := rfl
  rw [hFM, f3_eq_tsum ε hε hε2 t, hF.tsum_eq, h1.tsum_eq]
  have hsM := summable_family ε hε hε2 t _ 1 (norm_wM_le ε hε hε2 M hM)
  have hs1 := summable_family ε hε hε2 t _ 1 (norm_w1_le ε hε hε2)
  rw [← hsM.tsum_sub hs1]
  set u : ℕ → ℝ := hw t (1 / 2 + ε)
  set v : ℕ → ℝ := fun a => ‖sqA a‖ * ((a : ℝ) ^ (1 / 2 + ε))⁻¹
  have hu := summable_hw ε hε t
  have hprod := Summable.mul_of_nonneg hu hZ.1 (fun _ => by simp only [u]; unfold hw; positivity)
    (fun _ => by positivity)
  have hbound : ∀ x : ℕ × ℕ, ‖hA t x.1 * sqA x.2 * wM M (x.1 * x.2) -
      hA t x.1 * sqA x.2 * w1 (x.1 * x.2)‖ ≤ M ^ (-(1 / 2 - ε)) * (u x.1 * v x.2) := by
    rintro ⟨b, a⟩
    simp only
    rw [← mul_sub, norm_mul, norm_mul]
    have hw' := norm_wM_sub_le ε hε hε2 M hM (b * a)
    push_cast at hw'
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp [u, hw, hA, ofLocal]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [v, sqA, ofLocal]
    have hb0 : (0 : ℝ) ≤ b := by positivity
    have ha0 : (0 : ℝ) ≤ a := by positivity
    rw [Real.mul_rpow hb0 ha0, mul_inv] at hw'
    calc ‖hA t b‖ * ‖sqA a‖ * ‖wM M (b * a) - w1 (b * a)‖
        ≤ ‖hA t b‖ * ‖sqA a‖ * (M ^ (-(1 / 2 - ε)) *
            (((b : ℝ) ^ (1 / 2 + ε))⁻¹ * ((a : ℝ) ^ (1 / 2 + ε))⁻¹)) :=
          mul_le_mul_of_nonneg_left hw' (by positivity)
      _ = M ^ (-(1 / 2 - ε)) * (u b * v a) := by simp only [u, v, hw]; ring
  have hsumd : Summable (fun x : ℕ × ℕ => ‖hA t x.1 * sqA x.2 * wM M (x.1 * x.2) -
      hA t x.1 * sqA x.2 * w1 (x.1 * x.2)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound (hprod.mul_left _)
  calc ‖∑' x : ℕ × ℕ, (hA t x.1 * sqA x.2 * wM M (x.1 * x.2) - hA t x.1 * sqA x.2 * w1 (x.1 * x.2))‖
      ≤ ∑' x : ℕ × ℕ, ‖hA t x.1 * sqA x.2 * wM M (x.1 * x.2) - hA t x.1 * sqA x.2 * w1 (x.1 * x.2)‖ :=
        norm_tsum_le_tsum_norm hsumd
    _ ≤ ∑' x : ℕ × ℕ, M ^ (-(1 / 2 - ε)) * (u x.1 * v x.2) :=
        hsumd.tsum_le_tsum hbound (hprod.mul_left _)
    _ = M ^ (-(1 / 2 - ε)) * ((∑' b, u b) * (∑' a, v a)) := by
        rw [tsum_mul_left, tsum_mul_tsum_of_summable_norm (by simpa only [Real.norm_eq_abs] using hu.abs)
          (by simpa only [Real.norm_eq_abs] using hZ.1.abs)]
    _ ≤ M ^ (-(1 / 2 - ε)) * (Bε ε * Z) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right (tsum_hw_le ε hε t) hZ0
    _ ≤ (Bε ε * Z + 1) * M ^ (-(1 / 2 : ℝ) + ε) := by
        rw [show -(1 / 2 - ε) = -(1 / 2 : ℝ) + ε by ring]
        have : 0 ≤ M ^ (-(1 / 2 : ℝ) + ε) := by positivity
        nlinarith

end Main2

end CubeMurmurations
