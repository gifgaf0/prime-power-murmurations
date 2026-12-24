import OddPowerMurmurations.SecondMomentOdd
import PrimeCubeMurmurations.SecondMomentSquares

/-!
# The local second moment for every exponent `j ≥ 1` (even `j` included)

The odd-power file bounds `#{x ∈ (ℤ/q)ˣ : x^j = 1} ≤ j^{ω(q)}` for odd `j`; for even `j` the
`2`-part can be larger. Here:

* `card_pow_two_pow_le`: `#{x ∈ (ℤ/2^k)ˣ : x^{2^a} = 1} ≤ 4^a` (squaring maps the set to the one for
  `a − 1`, with fibres of size `≤ #{z : z² = 1} ≤ 4`, `Squares.card_sq_one_two_pow`).
* `card_unit_pow_one_primePow_all`: `#{x ∈ (ℤ/p^k)ˣ : x^j = 1} ≤ j²` for every `j ≥ 1`
  (`p = 2`: `x^j = 1 ⟹ x^{2^a} = 1` with `2^a = gcd(j, 2^{k−1}) ≤ j`, so `≤ 4^a ≤ j²`;
  `p` odd: cyclic, `≤ j`).
* `card_unit_pow_one_le_all`: `#{x ∈ (ℤ/q)ˣ : x^j = 1} ≤ (j²)^{ω(q)}` (CRT, as in the odd file).
* **`Qlocj_le_all`**: uniformly in `t`, `Q^{(j)}(q) = Σ_{c unit} N_q(t² − 4c^j)² ≤ (j²)^{ω(q)} · 2τ(q) q`.

This constant is weaker than the sharp `2 · 2^{min(v₂(j), k−2)}` count at `2^k` (which needs the
structure of `(ℤ/2^k)ˣ`), but it gives the same `Q^{(j)}(q) ≪_{j,ε} q^{1+ε}`, which is all the
analytic argument uses.

STATUS: compiled (Lean v4.36.0-rc1, Mathlib 64fa0ec); axioms `propext`, `Classical.choice`,
`Quot.sound`.
-/

open Finset CubeMurmurations OddMurmurations

namespace EvenMurmurations

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-- `#{x ∈ (ℤ/2^k)ˣ : x^{2^a} = 1} ≤ 4^a`. -/
lemma card_pow_two_pow_le (k : ℕ) [NeZero (2 ^ k)] (a : ℕ) :
    #{x : (ZMod (2 ^ k))ˣ | x ^ (2 ^ a) = 1} ≤ 4 ^ a := by
  induction a with
  | zero =>
    calc #{x : (ZMod (2 ^ k))ˣ | x ^ (2 ^ 0) = 1} ≤ #({1} : Finset (ZMod (2 ^ k))ˣ) := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, pow_zero, pow_one] at hx
          simp [hx]
      _ = 4 ^ 0 := by simp
  | succ a ih =>
    calc #{x : (ZMod (2 ^ k))ˣ | x ^ (2 ^ (a + 1)) = 1}
        ≤ 4 * #{y : (ZMod (2 ^ k))ˣ | y ^ (2 ^ a) = 1} := by
          refine Finset.card_le_mul_card_image_of_maps_to (f := fun x => x ^ 2) ?_ 4 ?_
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            rw [← pow_mul, ← pow_succ']
            exact hx
          · intro y _
            by_cases hex : ∃ x0 : (ZMod (2 ^ k))ˣ, x0 ^ 2 = y
            · obtain ⟨x0, hx0⟩ := hex
              refine le_trans (Finset.card_le_card_of_injOn
                (t := ({z : (ZMod (2 ^ k))ˣ | z ^ 2 = 1} : Finset (ZMod (2 ^ k))ˣ))
                (fun x => x * x0⁻¹) ?_ ?_) (_root_.CubeMurmurations.Squares.card_sq_one_two_pow k)
              · intro x hx
                simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
                  Set.mem_setOf_eq] at hx ⊢
                rw [mul_pow, hx.2, ← hx0, inv_pow, mul_inv_cancel]
              · intro x _ x' _ h
                simpa using h
            · rw [Finset.card_eq_zero.mpr
                (Finset.filter_eq_empty_iff.mpr fun x _ hx => hex ⟨x, hx⟩)]
              exact Nat.zero_le _
      _ ≤ 4 * 4 ^ a := Nat.mul_le_mul_left 4 ih
      _ = 4 ^ (a + 1) := by ring

/-- `#{x ∈ (ℤ/p^k)ˣ : x^j = 1} ≤ j²` for every `j ≥ 1`. -/
lemma card_unit_pow_one_primePow_all {j : ℕ} (hj : 0 < j) (p k : ℕ) (hp : p.Prime) (hk : 0 < k)
    [NeZero (p ^ k)] : #{x : (ZMod (p ^ k))ˣ | x ^ j = 1} ≤ j ^ 2 := by
  by_cases hp2 : p = 2
  · subst hp2
    have hcard : Fintype.card (ZMod (2 ^ k))ˣ = 2 ^ (k - 1) := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow Nat.prime_two hk]; simp
    obtain ⟨a, -, hg⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_right j (2 ^ (k - 1)))
    have hsub : #{x : (ZMod (2 ^ k))ˣ | x ^ j = 1} ≤ #{x : (ZMod (2 ^ k))ˣ | x ^ (2 ^ a) = 1} := by
      apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have h2 : x ^ (2 ^ (k - 1)) = 1 := by rw [← hcard]; exact pow_card_eq_one
      have hg' : x ^ Nat.gcd j (2 ^ (k - 1)) = 1 := pow_gcd_eq_one.mpr ⟨hx, h2⟩
      rwa [hg] at hg'
    have hdvd : 2 ^ a ∣ j := hg ▸ Nat.gcd_dvd_left j (2 ^ (k - 1))
    have hle : 2 ^ a ≤ j := Nat.le_of_dvd hj hdvd
    calc #{x : (ZMod (2 ^ k))ˣ | x ^ j = 1} ≤ 4 ^ a := hsub.trans (card_pow_two_pow_le k a)
      _ = (2 ^ a) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ j ^ 2 := Nat.pow_le_pow_left hle 2
  · have := ZMod.isCyclic_units_of_prime_pow p hp hp2 k
    exact le_trans (IsCyclic.card_pow_eq_one_le hj) (Nat.le_self_pow two_ne_zero j)

/-- `#{x ∈ (ZMod q)ˣ : x^j = 1} ≤ (j²)^{ω(q)}` for every `j ≥ 1`. -/
theorem card_unit_pow_one_le_all {j : ℕ} (hj : 0 < j) (q : ℕ) [NeZero q] :
    #{x : (ZMod q)ˣ | x ^ j = 1} ≤ (j ^ 2) ^ #q.primeFactors := by
  suffices h : ∀ n : ℕ, n ≠ 0 →
      Nat.card {x : (ZMod n)ˣ // x ^ j = 1} ≤ (j ^ 2) ^ #n.primeFactors by
    have := h q (NeZero.ne q)
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro hn
    have : NeZero (p ^ k) := ⟨hn⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.primeFactors_prime_pow hk.ne' hp,
      card_singleton, pow_one]
    exact card_unit_pow_one_primePow_all hj p k hp hk
  | zero => intro h; exact absurd rfl h
  | one =>
    intro _
    rw [Nat.primeFactors_one, card_empty, pow_zero]
    have : Subsingleton (ZMod 1)ˣ := inferInstance
    exact Finite.card_le_one_iff_subsingleton.mpr inferInstance
  | coprime a b ha hb hab iha ihb =>
    intro _
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    let e : (ZMod (a * b))ˣ ≃* (ZMod a)ˣ × (ZMod b)ˣ :=
      (Units.mapEquiv (ZMod.chineseRemainder hab).toMulEquiv).trans MulEquiv.prodUnits
    have e1 : Nat.card {x : (ZMod (a * b))ˣ // x ^ j = 1} =
        Nat.card {y : (ZMod a)ˣ × (ZMod b)ˣ // y.1 ^ j = 1 ∧ y.2 ^ j = 1} := by
      refine Nat.card_congr (e.toEquiv.subtypeEquiv fun x => ?_)
      rw [← Prod.mk.injEq, ← Prod.pow_mk, Prod.mk.eta, ← Prod.one_eq_mk, MulEquiv.toEquiv_eq_coe,
        MulEquiv.coe_toEquiv, ← map_pow, MulEquiv.map_eq_one_iff]
    have e2 : Nat.card {y : (ZMod a)ˣ × (ZMod b)ˣ // y.1 ^ j = 1 ∧ y.2 ^ j = 1} =
        Nat.card {g : (ZMod a)ˣ // g ^ j = 1} * Nat.card {g : (ZMod b)ˣ // g ^ j = 1} := by
      rw [← Nat.card_prod]
      exact Nat.card_congr (Equiv.subtypeProdEquivProd (p := fun g : (ZMod a)ˣ => g ^ j = 1)
        (q := fun g : (ZMod b)ˣ => g ^ j = 1))
    rw [e1, e2, Nat.Coprime.primeFactors_mul hab, card_union_of_disjoint hab.disjoint_primeFactors,
      pow_add]
    exact Nat.mul_le_mul (iha ha0) (ihb hb0)

/-- A value has at most `(j²)^{ω(q)}` unit `j`-th roots. -/
lemma card_unit_pow_roots_le_all {j : ℕ} (hj : 0 < j) (q : ℕ) [NeZero q] (B : ZMod q) :
    #{c : (ZMod q)ˣ | (c : ZMod q) ^ j = B} ≤ (j ^ 2) ^ #q.primeFactors := by
  by_cases hex : ∃ c0 : (ZMod q)ˣ, (c0 : ZMod q) ^ j = B
  · obtain ⟨c0, hc0⟩ := hex
    refine le_trans ?_ (card_unit_pow_one_le_all hj q)
    refine Finset.card_le_card_of_injOn (fun c => c * c0⁻¹) ?_ ?_
    · intro c hc
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hc ⊢
      have : c ^ j = c0 ^ j := Units.ext (by push_cast; rw [hc, hc0])
      rw [mul_pow, this, inv_pow, mul_inv_cancel]
    · intro c _ c' _ h
      simpa using h
  · push Not at hex
    rw [Finset.card_eq_zero.mpr]
    · exact Nat.zero_le _
    · ext c; simp [hex c]

/-- **The local moment bound for every `j ≥ 1`**, uniform in `t`:
`Q^{(j)}(q) ≤ (j²)^{ω(q)} · 2 τ(q) q`. -/
theorem Qlocj_le_all {j : ℕ} (hj : 0 < j) (q : ℕ) [NeZero q] (t : ZMod q) :
    Qlocj j t ≤ (j ^ 2) ^ #q.primeFactors * (2 * (#q.divisors * q)) := by
  set S : Finset (ZMod q × ZMod q) := {p | p.1 * (t - p.1) = p.2 * (t - p.2)}
  set T : Finset ((ZMod q)ˣ × (ZMod q × ZMod q)) :=
    {x | x.2.1 * (t - x.2.1) = (x.1 : ZMod q) ^ j ∧ x.2.2 * (t - x.2.2) = (x.1 : ZMod q) ^ j}
  have hQ : Qlocj j t = #T := by
    have h1 : Qlocj j t = ∑ c : (ZMod q)ˣ, #{p : ZMod q × ZMod q |
        p.1 * (t - p.1) = (c : ZMod q) ^ j ∧ p.2 * (t - p.2) = (c : ZMod q) ^ j} := by
      unfold Qlocj hc
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [sq, ← card_product]
      congr 1
      ext p
      simp [mem_product]
    rw [h1, Finset.card_filter, Fintype.sum_prod_type]
    simp_rw [Finset.card_filter]
  rw [hQ]
  calc #T ≤ (j ^ 2) ^ #q.primeFactors * #S := by
        refine card_le_mul_card_image_of_maps_to (f := Prod.snd) ?_ _ ?_
        · intro x hx
          simp only [T, S, mem_filter, mem_univ, true_and] at hx ⊢
          rw [hx.1, hx.2]
        · intro p _
          calc #{x ∈ T | x.2 = p} ≤ #{c : (ZMod q)ˣ | (c : ZMod q) ^ j = p.1 * (t - p.1)} := by
                refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
                · intro x hx
                  simp only [T, coe_filter, mem_filter, mem_univ, true_and,
                    Set.mem_setOf_eq] at hx ⊢
                  rw [← hx.2, hx.1.1]
                · intro x hx x' hx' h
                  simp only [T, coe_filter, mem_filter, mem_univ, true_and,
                    Set.mem_setOf_eq] at hx hx'
                  exact Prod.ext h (hx.2.trans hx'.2.symm)
            _ ≤ (j ^ 2) ^ #q.primeFactors := card_unit_pow_roots_le_all hj q _
    _ ≤ (j ^ 2) ^ #q.primeFactors * (2 * (#q.divisors * q)) :=
        Nat.mul_le_mul_left _ (card_pairs_le t)

end EvenMurmurations
