import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# A sum of an odd number of `2^{b+1}`-th roots of unity is never zero

`card_even_of_sum_pow_eq_zero`: if `ζ` is a primitive `2^{b+1}`-th root of unity in `ℂ` and
`Σ_{i ∈ s} ζ^{k(i)} = 0`, then `#s` is even.

Proof: `P = Σ_{i ∈ s} X^{k(i)} ∈ ℤ[X]` has `P(ζ) = 0`, so the minimal polynomial of `ζ`, which is
the cyclotomic polynomial `Φ_{2^{b+1}}` (`cyclotomic_eq_minpoly`), divides `P` in `ℤ[X]`; evaluating
at `1`, `Φ_{2^{b+1}}(1) = 2` (`eval_one_cyclotomic_prime_pow`) divides `P(1) = #s`.

This is the final step of the prime-level separation of `ν_j` and `ν_{j'}` when `v₂(j) < v₂(j') = b'`,
`b' ≥ 2`: there `S = Σ_{x ≠ 0,1, x(1−x) ∈ □} χ(x(1−x))` is a sum of `(ℓ − 3)/2` (odd) roots of unity
of order dividing `2^{b'}`, hence `S ≠ 0`.

STATUS: compiled (Lean v4.36.0-rc1, Mathlib 64fa0ec); axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

open Polynomial

namespace EvenMurmurations

theorem card_even_of_sum_pow_eq_zero {ζ : ℂ} {b : ℕ} (hζ : IsPrimitiveRoot ζ (2 ^ (b + 1)))
    {ι : Type*} (s : Finset ι) (k : ι → ℕ) (h : ∑ i ∈ s, ζ ^ k i = 0) : Even s.card := by
  set P : ℤ[X] := ∑ i ∈ s, X ^ k i with hP
  have hpos : 0 < 2 ^ (b + 1) := by positivity
  have haeval : aeval ζ P = 0 := by
    rw [hP, map_sum]
    simpa [map_pow, aeval_X] using h
  have hint : IsIntegral ℤ ζ := hζ.isIntegral hpos
  have hdvd : minpoly ℤ ζ ∣ P := minpoly.isIntegrallyClosed_dvd hint haeval
  rw [← cyclotomic_eq_minpoly hζ hpos] at hdvd
  have h1 : eval 1 (cyclotomic (2 ^ (b + 1)) ℤ) = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have := eval_one_cyclotomic_prime_pow (R := ℤ) (p := 2) b
    exact_mod_cast this
  have h2 : eval 1 P = (s.card : ℤ) := by
    change evalRingHom 1 P = (s.card : ℤ)
    rw [hP, map_sum]
    simp
  have h3 := eval_dvd (x := (1 : ℤ)) hdvd
  rw [h1, h2] at h3
  exact even_iff_two_dvd.mpr (by exact_mod_cast h3)

/-- The same statement for a sum indexed by a finset of naturals with exponents in a function. -/
theorem sum_pow_ne_zero_of_odd_card {ζ : ℂ} {b : ℕ} (hζ : IsPrimitiveRoot ζ (2 ^ (b + 1)))
    {ι : Type*} (s : Finset ι) (k : ι → ℕ) (hodd : Odd s.card) : ∑ i ∈ s, ζ ^ k i ≠ 0 := by
  intro h
  exact (Nat.not_even_iff_odd.mpr hodd) (card_even_of_sum_pow_eq_zero hζ s k h)

/-- **Any prime `q`**: if `ζ` is a primitive `q^{b+1}`-th root of unity and `Σ_{i ∈ s} ζ^{k(i)} = 0`,
then `q ∣ #s` (`Φ_{q^{b+1}}(1) = q`). -/
theorem card_dvd_of_sum_pow_eq_zero {ζ : ℂ} {q b : ℕ} (hq : q.Prime)
    (hζ : IsPrimitiveRoot ζ (q ^ (b + 1))) {ι : Type*} (s : Finset ι) (k : ι → ℕ)
    (h : ∑ i ∈ s, ζ ^ k i = 0) : q ∣ s.card := by
  set P : ℤ[X] := ∑ i ∈ s, X ^ k i with hP
  have hpos : 0 < q ^ (b + 1) := pow_pos hq.pos _
  have haeval : aeval ζ P = 0 := by
    rw [hP, map_sum]
    simpa [map_pow, aeval_X] using h
  have hint : IsIntegral ℤ ζ := hζ.isIntegral hpos
  have hdvd : minpoly ℤ ζ ∣ P := minpoly.isIntegrallyClosed_dvd hint haeval
  rw [← cyclotomic_eq_minpoly hζ hpos] at hdvd
  have h1 : eval 1 (cyclotomic (q ^ (b + 1)) ℤ) = q := by
    have : Fact (Nat.Prime q) := ⟨hq⟩
    have := eval_one_cyclotomic_prime_pow (R := ℤ) (p := q) b
    exact_mod_cast this
  have h2 : eval 1 P = (s.card : ℤ) := by
    change evalRingHom 1 P = (s.card : ℤ)
    rw [hP, map_sum]
    simp
  have h3 := eval_dvd (x := (1 : ℤ)) hdvd
  rw [h1, h2] at h3
  exact_mod_cast h3

end EvenMurmurations
