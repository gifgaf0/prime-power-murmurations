import EvenPowerMurmurations.PrimeSeparation
import EvenPowerMurmurations.ExactValues
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Complete separation: `ν_j ≠ ν_{j'}` for every pair `j ≠ j' ≥ 1`

For `j ≠ j'` some prime `q` and some `b ≥ 1` have `q^b` dividing one of them and not the other
(`exists_sep_prime_pow`). Then a level `c` and a primitive `ψ` mod `c` separate
`B^{(j)}(c; ·)` from `B^{(j')}(c; ·)` (`sep_core`):

* `q = 2`, `b = 1` (one of `j, j'` odd, the other even): `c = 4`, where `B = 0` against `B = −2`
  (`Bsum_four_odd`, `Bsum_four_even`).
* `q = 2`, `b ≥ 2`: a prime `ℓ ≡ 1 (mod 2^b)` (`exists_prime_Bsum_separate`, step 2).
* `q` odd: a prime `ℓ ≡ 1 (mod 4q^b)` and `χ` of exact order `q^b` (`Bsum_separate_odd`).
  The `χ²`-coefficient (`inner_chiSq_Bsum`) is `0` for `j` (`q^b ∤ 2j`). For `j'` it is
  `(ℓ−1) g(χ)²` if `j'` is odd and `(ℓ−1) · 2 g(χ²) S` if `j'` is even, with
  `S = Σ_{x ∈ T} χ(x(1−x))`. Here `J(ε, ε) = −ε(−1) = −1` (`4 ∣ ℓ − 1`) gives `2#T = ℓ − 3`
  (`two_card_Tset`), so `#T ≡ −1 (mod q)` and `S ≠ 0` by `card_dvd_of_sum_pow_eq_zero`.

**`Bsum_separate_all`**: for `0 < j`, `0 < j'`, `j ≠ j'` there are `c`, a primitive `ψ` mod `c`
and a unit `u` with `B^{(j)}(c; u) ≠ B^{(j')}(c; u)`. Since `ν_j` determines every `B^{(j)}(c; ·)`
(recoverability), the map `j ↦ ν_j` is injective on `j ≥ 1`.

STATUS: compiled (Lean v4.36.0-rc1, Mathlib 64fa0ec); axioms `propext`, `Classical.choice`,
`Quot.sound`.
-/

open Finset CubeMurmurations OddMurmurations

namespace EvenMurmurations

set_option linter.unusedSectionVars false
set_option linter.deprecated false

section OddQ

variable {l : ℕ} [hl : Fact l.Prime]

/-- The `x` with `x(1 − x) ≠ 0`. -/
def NZset (l : ℕ) [Fact l.Prime] : Finset (ZMod l) :=
  Finset.univ.filter (fun x : ZMod l => ¬ (x * (1 - x) = 0))

lemma card_NZset : (NZset l).card + 2 = l := by
  have h : (Finset.univ.filter (fun x : ZMod l => x * (1 - x) = 0)).card + (NZset l).card =
      Fintype.card (ZMod l) := Finset.card_filter_add_card_filter_not _
  have hz : Finset.univ.filter (fun x : ZMod l => x * (1 - x) = 0) = {0, 1} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, mul_eq_zero, sub_eq_zero]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr h.symm
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr h.symm
  rw [hz, Finset.card_pair zero_ne_one, ZMod.card] at h
  omega

/-- `ε(−1) = 1` when `4 ∣ ℓ − 1`. -/
lemma eps_neg_one (ε : MulChar (ZMod l) ℂ) (hε : orderOf ε = 2) (h4 : 4 ∣ l - 1) :
    ε (-1) = 1 := by
  have hl2 := hl.out.two_le
  have hl4 : l % 4 ≠ 3 := by omega
  obtain ⟨y, hy⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr hl4
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hy
    exact one_ne_zero (neg_eq_zero.mp hy)
  rw [hy, map_mul, ← sq]
  have := chi_pow_eq_one ε two_pos hε (Units.mk0 y hy0)
  rwa [Units.val_mk0] at this

/-- **`2 #T + 1 = ℓ − 2`** when `4 ∣ ℓ − 1`, from `J(ε, ε) = −ε(−1) = −1`. -/
lemma two_card_Tset (ε : MulChar (ZMod l) ℂ) (hε : orderOf ε = 2) (h4 : 4 ∣ l - 1) :
    2 * (Tset ε).card + 1 = l - 2 := by
  have hεinv : ε⁻¹ = ε := inv_eq_of_mul_eq_one_right (by rw [← sq, ← hε, pow_orderOf_eq_one])
  have hε1 : ε ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hε
    norm_num at hε
  have hJ : jacobiSum ε ε = -1 := by
    have := jacobiSum_nontrivial_inv hε1
    rw [hεinv, eps_neg_one ε hε h4] at this
    exact this
  have hne : (-1 : ℂ) ≠ 1 := by norm_num
  have hpt : ∀ x : ZMod l, ε x * ε (1 - x) =
      2 * (if x ∈ Tset ε then (1 : ℂ) else 0) - (if x ∈ NZset l then (1 : ℂ) else 0) := by
    intro x
    rw [← map_mul]
    by_cases h0 : x * (1 - x) = 0
    · have hT : x ∉ Tset ε := by
        unfold Tset
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun h => h.1 h0
      have hN : x ∉ NZset l := by
        unfold NZset
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun h => h h0
      rw [h0, MulChar.map_zero, if_neg hT, if_neg hN]
      ring
    · have hN : x ∈ NZset l := by
        unfold NZset
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact h0
      rw [if_pos hN]
      have hu : ε (x * (1 - x)) * ε (x * (1 - x)) = 1 := by
        have := chi_pow_eq_one ε two_pos hε (Units.mk0 _ h0)
        rw [Units.val_mk0] at this
        rw [← sq]
        exact this
      rcases mul_self_eq_one_iff.mp hu with h1 | h1
      · have hT : x ∈ Tset ε := by
          unfold Tset
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨h0, h1⟩
        rw [if_pos hT, h1]
        ring
      · have hT : x ∉ Tset ε := by
          unfold Tset
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact fun h => hne (h1 ▸ h.2)
        rw [if_neg hT, h1]
        ring
  have hJ2 : jacobiSum ε ε = 2 * ((Tset ε).card : ℂ) - ((NZset l).card : ℂ) := by
    unfold jacobiSum
    rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hc := card_NZset (l := l)
  rw [hJ] at hJ2
  have h3 : ((2 * (Tset ε).card + 1 : ℕ) : ℂ) = ((NZset l).card : ℂ) := by
    push_cast
    linear_combination -hJ2
  have h4 : 2 * (Tset ε).card + 1 = (NZset l).card := by exact_mod_cast h3
  omega

/-- `q ∤ #T` for an odd prime `q ∣ ℓ − 1`, when `4 ∣ ℓ − 1`. -/
lemma Tset_card_not_dvd (ε : MulChar (ZMod l) ℂ) (hε : orderOf ε = 2) (h4 : 4 ∣ l - 1)
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hql : q ∣ l - 1) : ¬ q ∣ (Tset ε).card := by
  have hT := two_card_Tset ε hε h4
  have hl2 := hl.out.two_le
  have hl1 : l - 1 = 2 * (Tset ε).card + 2 := by omega
  rintro ⟨a, ha⟩
  rw [hl1, ha] at hql
  have h2 : q ∣ 2 := (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_mul_right q a) 2)).mp hql
  have := Nat.le_of_dvd two_pos h2
  have := hq.two_le
  omega

/-- `S ≠ 0` for `χ` of order `q^{c+1}`, when `q ∤ #T`. -/
lemma S_ne_zero_q (χ ε : MulChar (ZMod l) ℂ) {q c : ℕ} (hq : q.Prime)
    (hχ : orderOf χ = q ^ (c + 1)) (hT : ¬ q ∣ (Tset ε).card) :
    ∑ x ∈ Tset ε, χ (x * (1 - x)) ≠ 0 := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ (q ^ (c + 1)) :=
    ⟨_, Complex.isPrimitiveRoot_exp (q ^ (c + 1)) (pow_ne_zero _ hq.ne_zero)⟩
  have hk : ∀ x : ZMod l, ∃ k : ℕ, x * (1 - x) ≠ 0 → ζ ^ k = χ (x * (1 - x)) := by
    intro x
    by_cases h0 : x * (1 - x) = 0
    · exact ⟨0, fun h => absurd h0 h⟩
    · have hpow : χ (x * (1 - x)) ^ q ^ (c + 1) = 1 := by
        have := chi_pow_eq_one χ (pow_pos hq.pos _) hχ (Units.mk0 _ h0)
        rwa [Units.val_mk0] at this
      have : NeZero (q ^ (c + 1)) := ⟨pow_ne_zero _ hq.ne_zero⟩
      obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hpow
      exact ⟨i, fun _ => hi⟩
  choose k hk using hk
  have hS : ∑ x ∈ Tset ε, χ (x * (1 - x)) = ∑ x ∈ Tset ε, ζ ^ k x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    unfold Tset at hx
    exact (hk x (Finset.mem_filter.mp hx).2.1).symm
  rw [hS]
  intro h
  exact hT (card_dvd_of_sum_pow_eq_zero hq hζ (Tset ε) k h)

/-- **Separation for an odd prime `q`**: if `4 q^b ∣ ℓ − 1`, `b ≥ 1`, `q^b ∤ j` and `q^b ∣ j'`, then
`B^{(j)}(ℓ; ·) ≠ B^{(j')}(ℓ; ·)` on the units mod `ℓ`. -/
theorem Bsum_separate_odd {q b : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hb : 1 ≤ b)
    (hdvd : 4 * q ^ b ∣ l - 1) (ψ : AddChar (ZMod l) ℂ) (hψ : ψ.IsPrimitive) {j j' : ℕ}
    (hj0 : j ≠ 0) (hj'0 : j' ≠ 0) (hj : ¬ q ^ b ∣ j) (hj' : q ^ b ∣ j') :
    ∃ u : (ZMod l)ˣ, Bsum ψ j u ≠ Bsum ψ j' u := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  have hqb : q ^ (c + 1) ∣ l - 1 := (dvd_mul_left (q ^ (c + 1)) 4).trans hdvd
  have h4 : 4 ∣ l - 1 := (dvd_mul_right 4 (q ^ (c + 1))).trans hdvd
  have h2 : 2 ∣ l - 1 := (by norm_num : 2 ∣ 4).trans h4
  have hql : q ∣ l - 1 := (dvd_pow_self q (Nat.succ_ne_zero c)).trans hqb
  have hq1 : 1 < q ^ (c + 1) := Nat.one_lt_pow (Nat.succ_ne_zero c) hq.one_lt
  obtain ⟨χ, hχ⟩ := exists_chi_order (l := l) hqb (pow_pos hq.pos _)
  obtain ⟨ε, hε⟩ := exists_chi_order (l := l) h2 two_pos
  have hcop : Nat.Coprime (q ^ (c + 1)) 2 :=
    Nat.Coprime.pow_left _ ((Nat.coprime_primes hq Nat.prime_two).mpr hq2)
  have hεε : ε * ε = 1 := by rw [← sq, ← hε, pow_orderOf_eq_one]
  have hε1 : ε ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hε
    norm_num at hε
  -- the low exponent: both indicators vanish
  have hA : χ ^ j ≠ 1 := by
    intro h
    have h' := orderOf_dvd_of_pow_eq_one h
    rw [hχ] at h'
    exact hj h'
  have hB : (χ * ε) ^ j ≠ 1 := by
    intro h
    have h' : χ ^ (2 * j) = 1 := by
      have e : (χ * ε) ^ (2 * j) = χ ^ (2 * j) := by
        rw [mul_pow, pow_mul ε 2 j, sq ε, hεε, one_pow, mul_one]
      rw [← e, pow_mul', h, one_pow]
    have hd := orderOf_dvd_of_pow_eq_one h'
    rw [hχ] at hd
    exact hj (hcop.dvd_of_dvd_mul_left hd)
  have hlow := inner_chiSq_Bsum χ ε hε h2 ψ hj0
  rw [if_neg hA, if_neg hB, add_zero, mul_zero] at hlow
  -- the high exponent
  have hA' : χ ^ j' = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, hχ]
    exact hj'
  have hχ1 : χ ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hχ
    omega
  have hcard : (Fintype.card (ZMod l)ˣ : ℂ) ≠ 0 := by
    rw [ZMod.card_units]
    exact Nat.cast_ne_zero.mpr (by have := hl.out.two_le; omega)
  have hne : ∑ u : (ZMod l)ˣ, χ u ^ 2 * Bsum ψ j' u ≠ 0 := by
    have hhigh := inner_chiSq_Bsum χ ε hε h2 ψ hj'0
    rw [if_pos hA'] at hhigh
    rcases Nat.even_or_odd j' with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hB' : (χ * ε) ^ j' = 1 := by
        rw [mul_pow, hA', one_mul, hr, ← two_mul, pow_mul, sq ε, hεε, one_pow]
      rw [if_pos hB'] at hhigh
      have hχ2 : χ * χ ≠ 1 := by
        intro h
        have hd := orderOf_dvd_of_pow_eq_one (show χ ^ 2 = 1 by rw [sq]; exact h)
        rw [hχ] at hd
        have := hcop.eq_one_of_dvd hd
        omega
      rw [hhigh, gauss_sq_pair χ ε hεε hχ2 ψ, jacobi_pair χ ε hε]
      exact mul_ne_zero hcard (mul_ne_zero (gaussSum_ne_zero' _ hχ2 ψ hψ)
        (mul_ne_zero two_ne_zero
          (S_ne_zero_q χ ε hq hχ (Tset_card_not_dvd ε hε h4 hq hq2 hql))))
    · have hB' : (χ * ε) ^ j' ≠ 1 := by
        rw [mul_pow, hA', one_mul, hr, pow_succ, pow_mul, sq ε, hεε, one_pow, one_mul]
        exact hε1
      rw [if_neg hB', add_zero] at hhigh
      rw [hhigh]
      exact mul_ne_zero hcard (pow_ne_zero 2 (gaussSum_ne_zero' χ hχ1 ψ hψ))
  by_contra hall
  push Not at hall
  have hsum : ∑ u : (ZMod l)ˣ, χ u ^ 2 * Bsum ψ j' u = ∑ u : (ZMod l)ˣ, χ u ^ 2 * Bsum ψ j u :=
    Finset.sum_congr rfl fun u _ => by rw [hall u]
  exact hne (hsum.trans hlow)

end OddQ

/-- A prime `ℓ ≡ 1 (mod k)`, for every `k ≠ 0`. -/
lemma exists_prime_dvd_sub_one {k : ℕ} (hk : k ≠ 0) : ∃ l : ℕ, l.Prime ∧ k ∣ l - 1 := by
  obtain ⟨l, hlp, -, hmod⟩ := Nat.exists_prime_gt_modEq_one 0 hk
  exact ⟨l, hlp, (Nat.modEq_iff_dvd' hlp.one_le).mp hmod.symm⟩

/-- If every prime power dividing `j` divides `j'`, then `v_p(j) ≤ v_p(j')`. -/
lemma factorization_le_of {j j' : ℕ} (hj'0 : 0 < j')
    (h : ∀ q b : ℕ, q.Prime → 1 ≤ b → q ^ b ∣ j → q ^ b ∣ j') (p : ℕ) (hp : p.Prime) :
    j.factorization p ≤ j'.factorization p := by
  rcases Nat.eq_zero_or_pos (j.factorization p) with h0 | hpos
  · rw [h0]
    exact Nat.zero_le _
  · exact (hp.pow_dvd_iff_le_factorization hj'0.ne').mp (h p _ hp hpos (Nat.ordProj_dvd j p))

/-- The separating level for `q^b ∣ j'`, `q^b ∤ j`. -/
theorem sep_core {j j' q b : ℕ} (hj0 : 0 < j) (hj'0 : 0 < j') (hq : q.Prime) (hb : 1 ≤ b)
    (hd : q ^ b ∣ j') (hnd : ¬ q ^ b ∣ j) :
    ∃ (c : ℕ) (_ : NeZero c) (ψ : AddChar (ZMod c) ℂ), ψ.IsPrimitive ∧
      ∃ u : (ZMod c)ˣ, Bsum ψ j u ≠ Bsum ψ j' u := by
  by_cases hq2 : q = 2
  · subst hq2
    by_cases hb1 : b = 1
    · subst hb1
      rw [pow_one] at hd hnd
      have hodd : Odd j := Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp hnd)
      have heven : Even j' := even_iff_two_dvd.mpr hd
      refine ⟨4, inferInstance, ZMod.stdAddChar, ZMod.isPrimitive_stdAddChar _, 1, ?_⟩
      rw [Bsum_four_odd _ (ZMod.isPrimitive_stdAddChar _) hodd,
        Bsum_four_even _ (ZMod.isPrimitive_stdAddChar _) heven]
      norm_num
    · obtain ⟨l, hl, h⟩ := exists_prime_Bsum_separate (b := b) (by omega) hj0.ne' hj'0.ne' hnd hd
      exact ⟨l, ⟨hl.out.ne_zero⟩, ZMod.stdAddChar, ZMod.isPrimitive_stdAddChar _,
        h _ (ZMod.isPrimitive_stdAddChar _)⟩
  · obtain ⟨l, hlp, hdvd⟩ := exists_prime_dvd_sub_one (k := 4 * q ^ b)
      (mul_ne_zero (by norm_num) (pow_ne_zero _ hq.ne_zero))
    have : Fact l.Prime := ⟨hlp⟩
    exact ⟨l, ⟨hlp.ne_zero⟩, ZMod.stdAddChar, ZMod.isPrimitive_stdAddChar _,
      Bsum_separate_odd hq hq2 hb hdvd _ (ZMod.isPrimitive_stdAddChar _) hj0.ne' hj'0.ne' hnd hd⟩

/-- **Complete separation**: for every pair `j ≠ j'` of positive exponents there is a level `c`,
a primitive additive character `ψ` mod `c` and a unit `u` with `B^{(j)}(c; u) ≠ B^{(j')}(c; u)`. -/
theorem Bsum_separate_all {j j' : ℕ} (hj0 : 0 < j) (hj'0 : 0 < j') (hne : j ≠ j') :
    ∃ (c : ℕ) (_ : NeZero c) (ψ : AddChar (ZMod c) ℂ), ψ.IsPrimitive ∧
      ∃ u : (ZMod c)ˣ, Bsum ψ j u ≠ Bsum ψ j' u := by
  by_cases hA : ∃ q b : ℕ, q.Prime ∧ 1 ≤ b ∧ q ^ b ∣ j' ∧ ¬ q ^ b ∣ j
  · obtain ⟨q, b, hq, hb, hd, hnd⟩ := hA
    exact sep_core hj0 hj'0 hq hb hd hnd
  · by_cases hB : ∃ q b : ℕ, q.Prime ∧ 1 ≤ b ∧ q ^ b ∣ j ∧ ¬ q ^ b ∣ j'
    · obtain ⟨q, b, hq, hb, hd, hnd⟩ := hB
      obtain ⟨c, hc, ψ, hψ, u, hu⟩ := sep_core hj'0 hj0 hq hb hd hnd
      exact ⟨c, hc, ψ, hψ, u, Ne.symm hu⟩
    · exfalso
      apply hne
      apply Nat.eq_of_factorization_eq hj0.ne' hj'0.ne'
      intro p
      by_cases hp : p.Prime
      · exact le_antisymm
          (factorization_le_of hj'0 (fun q b hq hb hd => by
            by_contra hn
            exact hB ⟨q, b, hq, hb, hd, hn⟩) p hp)
          (factorization_le_of hj0 (fun q b hq hb hd => by
            by_contra hn
            exact hA ⟨q, b, hq, hb, hd, hn⟩) p hp)
      · rw [Nat.factorization_eq_zero_of_not_prime j hp, Nat.factorization_eq_zero_of_not_prime j' hp]

end EvenMurmurations
