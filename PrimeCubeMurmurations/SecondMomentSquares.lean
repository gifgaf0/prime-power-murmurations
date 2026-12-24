import PrimeCubeMurmurations.SecondMoment

/-!
# Lemma 7 of the prime-square paper: the second moment, for `t² − 4b²`

This is the exponent-2 version of `SecondMoment.lean` (Lemma 8 of the prime-cube paper), and it
formalizes Lemma 7 of *Murmurations of Hecke eigenvalues at prime squares in the weight aspect*.

For `n ≥ 1`, `t ∈ ℤ` and a unit `b` mod `n` put `a(b) = a_{t² − 4b²}(n) = Σ_{q ∣ n} λ(n/q) N_q(t² − 4b²)`
(`aCoef2`). The lemma says that, uniformly in `t` (including `t = 0`),
* `Σ_b a(b)² ≪_ε n^{1+ε}` (`secondMoment2`), and
* writing `a = Σ_χ â(χ) χ` over the Dirichlet characters mod `n` (`ahat2`, `ahat2_inversion`),
  `â(χ₀) = δ_t(n)` (`ahat2_one`) and `Σ_χ |â(χ)| ≪_ε n^{1/2+ε}` (`sum_norm_ahat2`).

The proof is the one of the cube paper. By Lemma 1 (`hyperbola`), `N_q(t² − 4B) = #{α : α(t − α) = B}`,
so `Q(q) = Σ_{c unit} N_q(t² − 4c²)²` counts triples `(c, α, α')` with `α(t−α) = α'(t−α') = c²`.
The pairs `(α, α')` lie in a set of at most `2 τ(q) q` elements (`card_pairs_le`), and a value has
at most `4^{ω(q)}` unit square roots (`card_sq_roots_le`): a unit square root of `1` modulo `p^k`
is one of `±1` for odd `p` (the units are cyclic), and one of `±1, 2^{k−1} ± 1` for `p = 2`.
So `Q(q) ≤ 2 · 4^{ω(q)} τ(q) q` (`Qloc2_le`) for every `t`, and
`Σ_b a(b)² ≤ 2 · 4^{ω(n)} τ(n)³ n` (`secondMoment2_explicit`). The paper's constant
`τ(n)² φ(n) max_{q ∣ n} c(q)` with `c(q) = Π 128 j` is replaced by this one; only `≪_ε n^{1+ε}`
is used downstream.
-/

open Finset

namespace CubeMurmurations

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Squares

/-! ## Square roots of unity: at most `4^{ω(q)}` -/

/-- An odd `a < 4N`, `N` a power of `2`, with `4N ∣ a² − 1` is one of `1, 2N − 1, 2N + 1, 4N − 1`. -/
lemma sq_one_cases (r a : ℕ) (ha : a < 4 * 2 ^ r)
    (h : ((4 * 2 ^ r : ℕ) : ℤ) ∣ (a : ℤ) * a - 1) :
    a = 1 ∨ a = 2 * 2 ^ r - 1 ∨ a = 2 * 2 ^ r + 1 ∨ a = 4 * 2 ^ r - 1 := by
  set N := 2 ^ r with hNdef
  have hNpos : 0 < N := by positivity
  -- `a` is odd
  have h2 : (2 : ℤ) ∣ (a : ℤ) * a - 1 :=
    dvd_trans ⟨2 * N, by push_cast; ring⟩ h
  obtain ⟨m, hm⟩ : Odd a := by
    rcases Nat.even_or_odd a with ⟨m, hm⟩ | hodd
    · exfalso
      subst hm
      obtain ⟨c, hc⟩ := h2
      push_cast at hc
      have h1 : (2 : ℤ) ∣ 1 := ⟨2 * m * m - c, by linear_combination (-1 : ℤ) * hc⟩
      omega
    · exact hodd
  subst hm
  -- `N ∣ m (m + 1)`
  have hdvd : (N : ℤ) ∣ (m : ℤ) * (m + 1) := by
    obtain ⟨c, hc⟩ := h
    refine ⟨c, ?_⟩
    push_cast at hc
    linarith
  have hdvdN : N ∣ m * (m + 1) := by exact_mod_cast hdvd
  have hcop : ∀ x : ℕ, Odd x → Nat.Coprime N x := by
    intro x hx
    rw [hNdef]
    exact Nat.Coprime.pow_left r (Nat.coprime_two_left.mpr hx)
  rcases Nat.even_or_odd m with hme | hmo
  · -- `N ∣ m`
    have hmN : N ∣ m :=
      (hcop (m + 1) (Even.add_one hme)).dvd_of_dvd_mul_right hdvdN
    obtain ⟨i, hi⟩ := hmN
    subst hi
    have hi2 : i < 2 := by
      by_contra hc
      push Not at hc
      have : N * 2 ≤ N * i := Nat.mul_le_mul_left N hc
      omega
    interval_cases i <;> omega
  · -- `N ∣ m + 1`
    have hmN : N ∣ m + 1 :=
      (hcop m hmo).dvd_of_dvd_mul_left hdvdN
    obtain ⟨i, hi⟩ := hmN
    have hi1 : 1 ≤ i := by
      rcases i with _ | i
      · omega
      · omega
    have hi3 : i < 3 := by
      by_contra hc
      push Not at hc
      have : N * 3 ≤ N * i := Nat.mul_le_mul_left N hc
      omega
    interval_cases i <;> omega

lemma card_sq_one_two_pow (k : ℕ) [NeZero (2 ^ k)] :
    #{x : (ZMod (2 ^ k))ˣ | x ^ 2 = 1} ≤ 4 := by
  by_cases hk : k ≤ 3
  · have ht : (2 ^ k).totient ≤ 4 := by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp
      · rw [Nat.totient_prime_pow Nat.prime_two hk0]
        calc 2 ^ (k - 1) * (2 - 1) = 2 ^ (k - 1) := by norm_num
          _ ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 4 := by norm_num
    calc #{x : (ZMod (2 ^ k))ˣ | x ^ 2 = 1} ≤ #(univ : Finset (ZMod (2 ^ k))ˣ) :=
          card_le_card (filter_subset _ _)
      _ = (2 ^ k).totient := by rw [card_univ, ZMod.card_units_eq_totient]
      _ ≤ 4 := ht
  · push Not at hk
    obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
    have hq : 2 ^ (r + 2) = 4 * 2 ^ r := by ring
    set S : Finset ℕ := {1, 2 * 2 ^ r - 1, 2 * 2 ^ r + 1, 4 * 2 ^ r - 1} with hS
    calc #{x : (ZMod (2 ^ (r + 2)))ˣ | x ^ 2 = 1} ≤ #S := by
          refine Finset.card_le_card_of_injOn (fun x => (x : ZMod (2 ^ (r + 2))).val) ?_ ?_
          · intro x hx
            simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx
            have hlt : (x : ZMod (2 ^ (r + 2))).val < 4 * 2 ^ r := by
              rw [← hq]; exact ZMod.val_lt _
            have hd : ((4 * 2 ^ r : ℕ) : ℤ) ∣
                ((x : ZMod (2 ^ (r + 2))).val : ℤ) * (x : ZMod (2 ^ (r + 2))).val - 1 := by
              rw [← hq, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
              push_cast
              rw [ZMod.natCast_zmod_val, ← sq, ← Units.val_pow_eq_pow_val, hx, Units.val_one,
                sub_self]
            have := sq_one_cases r _ hlt hd
            simp only [S, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
            exact this
          · intro x _ y _ h
            exact Units.ext (ZMod.val_injective _ h)
      _ ≤ 4 := card_le_four

lemma card_sq_one_primePow (p k : ℕ) (hp : p.Prime) (hk : 0 < k) [NeZero (p ^ k)] :
    #{x : (ZMod (p ^ k))ˣ | x ^ 2 = 1} ≤ 4 := by
  by_cases hp2 : p = 2
  · subst hp2
    exact card_sq_one_two_pow k
  · have := ZMod.isCyclic_units_of_prime_pow p hp hp2 k
    exact le_trans (IsCyclic.card_pow_eq_one_le (by norm_num)) (by norm_num)

/-- `#{x ∈ (ZMod q)ˣ : x² = 1} ≤ 4^{ω(q)}`. -/
theorem card_sq_one_le (q : ℕ) [NeZero q] :
    #{x : (ZMod q)ˣ | x ^ 2 = 1} ≤ 4 ^ #q.primeFactors := by
  suffices h : ∀ n : ℕ, n ≠ 0 → Nat.card {x : (ZMod n)ˣ // x ^ 2 = 1} ≤ 4 ^ #n.primeFactors by
    have := h q (NeZero.ne q)
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro hn
    haveI : NeZero (p ^ k) := ⟨hn⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.primeFactors_prime_pow hk.ne' hp,
      card_singleton, pow_one]
    exact card_sq_one_primePow p k hp hk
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
    have e1 : Nat.card {x : (ZMod (a * b))ˣ // x ^ 2 = 1} =
        Nat.card {y : (ZMod a)ˣ × (ZMod b)ˣ // y.1 ^ 2 = 1 ∧ y.2 ^ 2 = 1} := by
      refine Nat.card_congr (e.toEquiv.subtypeEquiv fun x => ?_)
      rw [← Prod.mk.injEq, ← Prod.pow_mk, Prod.mk.eta, ← Prod.one_eq_mk, MulEquiv.toEquiv_eq_coe,
        MulEquiv.coe_toEquiv, ← map_pow, MulEquiv.map_eq_one_iff]
    have e2 : Nat.card {y : (ZMod a)ˣ × (ZMod b)ˣ // y.1 ^ 2 = 1 ∧ y.2 ^ 2 = 1} =
        Nat.card {g : (ZMod a)ˣ // g ^ 2 = 1} * Nat.card {g : (ZMod b)ˣ // g ^ 2 = 1} := by
      rw [← Nat.card_prod]
      exact Nat.card_congr (Equiv.subtypeProdEquivProd (p := fun g : (ZMod a)ˣ => g ^ 2 = 1)
        (q := fun g : (ZMod b)ˣ => g ^ 2 = 1))
    rw [e1, e2, Nat.Coprime.primeFactors_mul hab, card_union_of_disjoint hab.disjoint_primeFactors,
      pow_add]
    exact Nat.mul_le_mul (iha ha0) (ihb hb0)

/-- A value has at most `4^{ω(q)}` unit square roots. -/
lemma card_sq_roots_le (q : ℕ) [NeZero q] (B : ZMod q) :
    #{c : (ZMod q)ˣ | (c : ZMod q) ^ 2 = B} ≤ 4 ^ #q.primeFactors := by
  by_cases hex : ∃ c0 : (ZMod q)ˣ, (c0 : ZMod q) ^ 2 = B
  · obtain ⟨c0, hc0⟩ := hex
    refine le_trans ?_ (card_sq_one_le q)
    refine Finset.card_le_card_of_injOn (fun c => c * c0⁻¹) ?_ ?_
    · intro c hc
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hc ⊢
      have : c ^ 2 = c0 ^ 2 := Units.ext (by push_cast; rw [hc, hc0])
      rw [mul_pow, this, inv_pow, mul_inv_cancel]
    · intro c _ c' _ h
      simpa using h
  · push Not at hex
    rw [Finset.card_eq_zero.mpr]
    · exact Nat.zero_le _
    · ext c; simp [hex c]

/-! ## The local moment -/

section Local

variable {q : ℕ} [NeZero q]

/-- The local moment `Q(q) = Σ_{c unit} N_q(t² − 4c²)²`, in the hyperbola form. -/
def Qloc2 (t : ZMod q) : ℕ := ∑ c : (ZMod q)ˣ, hc t ((c : ZMod q) ^ 2) ^ 2

/-- **The local moment bound**, uniform in `t`: `Q(q) ≤ 4^{ω(q)} · 2 τ(q) q`. -/
theorem Qloc2_le (q : ℕ) [NeZero q] (t : ZMod q) :
    Qloc2 t ≤ 4 ^ #q.primeFactors * (2 * (#q.divisors * q)) := by
  set S : Finset (ZMod q × ZMod q) := {p | p.1 * (t - p.1) = p.2 * (t - p.2)}
  set T : Finset ((ZMod q)ˣ × (ZMod q × ZMod q)) :=
    {x | x.2.1 * (t - x.2.1) = (x.1 : ZMod q) ^ 2 ∧ x.2.2 * (t - x.2.2) = (x.1 : ZMod q) ^ 2}
  have hQ : Qloc2 t = #T := by
    have h1 : Qloc2 t = ∑ c : (ZMod q)ˣ, #{p : ZMod q × ZMod q |
        p.1 * (t - p.1) = (c : ZMod q) ^ 2 ∧ p.2 * (t - p.2) = (c : ZMod q) ^ 2} := by
      unfold Qloc2 hc
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [sq, ← card_product]
      congr 1
      ext p
      simp [mem_product]
    rw [h1, Finset.card_filter, Fintype.sum_prod_type]
    simp_rw [Finset.card_filter]
  rw [hQ]
  calc #T ≤ 4 ^ #q.primeFactors * #S := by
        refine card_le_mul_card_image_of_maps_to (f := Prod.snd) ?_ _ ?_
        · intro x hx
          simp only [T, S, mem_filter, mem_univ, true_and] at hx ⊢
          rw [hx.1, hx.2]
        · intro p _
          calc #{x ∈ T | x.2 = p} ≤ #{c : (ZMod q)ˣ | (c : ZMod q) ^ 2 = p.1 * (t - p.1)} := by
                refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
                · intro x hx
                  simp only [T, coe_filter, mem_filter, mem_univ, true_and,
                    Set.mem_setOf_eq] at hx ⊢
                  rw [← hx.2, hx.1.1]
                · intro x hx x' hx' h
                  simp only [T, coe_filter, mem_filter, mem_univ, true_and,
                    Set.mem_setOf_eq] at hx hx'
                  exact Prod.ext h (hx.2.trans hx'.2.symm)
            _ ≤ 4 ^ #q.primeFactors := card_sq_roots_le q _
    _ ≤ 4 ^ #q.primeFactors * (2 * (#q.divisors * q)) :=
        Nat.mul_le_mul_left _ (card_pairs_le t)

end Local

/-! ## The second moment at level `n` -/

/-- `a(b) = a_{t² − 4b²}(n) = Σ_{q ∣ n} λ(n/q) N_q(t² − 4b²)`, `b` lifted to `0 ≤ b < n`. -/
def aCoef2 (n : ℕ) (t : ℤ) (b : ZMod n) : ℤ :=
  ∑ q ∈ n.divisors, liouv (n / q) * (Nq q (t ^ 2 - 4 * ((b.val : ℕ) : ℤ) ^ 2) : ℤ)

lemma Nq_eq_hc2 {n q : ℕ} [NeZero n] [NeZero q] (hqn : q ∣ n) (t : ℤ) (u : (ZMod n)ˣ) :
    Nq q (t ^ 2 - 4 * (((u : ZMod n).val : ℕ) : ℤ) ^ 2) =
      hc (t : ZMod q) ((ZMod.unitsMap hqn u : ZMod q) ^ 2) := by
  rw [hyperbola, hc, ZMod.unitsMap_val, ZMod.cast_eq_val]
  push_cast
  rfl

/-- **Lemma 7, explicit form**: uniformly in `t`, `Σ_b a(b)² ≤ 2 · 4^{ω(n)} τ(n)³ n`. -/
theorem secondMoment2_explicit (n : ℕ) [NeZero n] (t : ℤ) :
    ∑ u : (ZMod n)ˣ, aCoef2 n t u ^ 2 ≤
      2 * 4 ^ #n.primeFactors * (#n.divisors : ℤ) ^ 3 * n := by
  have hn0 : n ≠ 0 := NeZero.ne n
  have hCS : ∀ u : (ZMod n)ˣ, aCoef2 n t u ^ 2 ≤ (#n.divisors : ℤ) *
      ∑ q ∈ n.divisors, (Nq q (t ^ 2 - 4 * (((u : ZMod n).val : ℕ) : ℤ) ^ 2) : ℤ) ^ 2 := by
    intro u
    refine le_trans (sq_sum_le_card_mul_sum_sq) (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [mul_pow, liouv_sq, one_mul]
  have hq : ∀ q ∈ n.divisors, ∑ u : (ZMod n)ˣ,
      (Nq q (t ^ 2 - 4 * (((u : ZMod n).val : ℕ) : ℤ) ^ 2) : ℤ) ^ 2 ≤
        2 * 4 ^ #n.primeFactors * #n.divisors * n := by
    intro q hqd
    have hqn := Nat.dvd_of_mem_divisors hqd
    haveI : NeZero q := ⟨(Nat.pos_of_mem_divisors hqd).ne'⟩
    have e : ∑ u : (ZMod n)ˣ, (Nq q (t ^ 2 - 4 * (((u : ZMod n).val : ℕ) : ℤ) ^ 2) : ℤ) ^ 2 =
        ((#{u : (ZMod n)ˣ | ZMod.unitsMap hqn u = 1} * Qloc2 (t : ZMod q) : ℕ) : ℤ) := by
      rw [Qloc2, ← sum_unitsMap hqn (fun c => hc (t : ZMod q) ((c : ZMod q) ^ 2) ^ 2)]
      push_cast
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Nq_eq_hc2 hqn]
    rw [e]
    have h1 := kernel_le hqn
    have h2 := Qloc2_le q (t : ZMod q)
    have h3 : #q.primeFactors ≤ #n.primeFactors :=
      Finset.card_le_card (Nat.primeFactors_mono hqn hn0)
    have h4 : #q.divisors ≤ #n.divisors :=
      Finset.card_le_card (Nat.divisors_subset_of_dvd hn0 hqn)
    have h5 : n / q * q = n := Nat.div_mul_cancel hqn
    have key : #{u : (ZMod n)ˣ | ZMod.unitsMap hqn u = 1} * Qloc2 (t : ZMod q) ≤
        2 * 4 ^ #n.primeFactors * #n.divisors * n :=
      calc _ ≤ (n / q) * (4 ^ #q.primeFactors * (2 * (#q.divisors * q))) := Nat.mul_le_mul h1 h2
        _ = 2 * 4 ^ #q.primeFactors * #q.divisors * (n / q * q) := by ring
        _ ≤ 2 * 4 ^ #n.primeFactors * #n.divisors * n := by
            rw [h5]
            gcongr
    exact_mod_cast key
  calc ∑ u : (ZMod n)ˣ, aCoef2 n t u ^ 2
      ≤ ∑ u : (ZMod n)ˣ, (#n.divisors : ℤ) *
          ∑ q ∈ n.divisors, (Nq q (t ^ 2 - 4 * (((u : ZMod n).val : ℕ) : ℤ) ^ 2) : ℤ) ^ 2 :=
        Finset.sum_le_sum fun u _ => hCS u
    _ = (#n.divisors : ℤ) * ∑ q ∈ n.divisors, ∑ u : (ZMod n)ˣ,
          (Nq q (t ^ 2 - 4 * (((u : ZMod n).val : ℕ) : ℤ) ^ 2) : ℤ) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (#n.divisors : ℤ) * ∑ _q ∈ n.divisors, (2 * 4 ^ #n.primeFactors * #n.divisors * n : ℤ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q hqd => by exact_mod_cast hq q hqd)
          (by positivity)
    _ = 2 * 4 ^ #n.primeFactors * (#n.divisors : ℤ) ^ 3 * n := by
        rw [sum_const, nsmul_eq_mul]; ring

/-- **Lemma 7(a)** (the second moment): for every `ε > 0` there is `C` such that
`Σ_b a(b)² ≤ C n^{1+ε}` for every `n ≥ 1` and every `t ∈ ℤ`. -/
theorem secondMoment2 (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] (t : ℤ),
      (∑ u : (ZMod n)ˣ, aCoef2 n t u ^ 2 : ℝ) ≤ C * (n : ℝ) ^ (1 + ε) := by
  obtain ⟨C, hC, hb⟩ := factorization_prod_le (fun k => 4 * ((k : ℝ) + 1) ^ 3)
    (fun k => by positivity) 4 (by norm_num) 3 (fun k => le_rfl) ε hε
  refine ⟨2 * C, by positivity, fun n _ t => ?_⟩
  have hn0 : n ≠ 0 := NeZero.ne n
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hexp := secondMoment2_explicit n t
  have hg : (4 : ℝ) ^ #n.primeFactors * (#n.divisors : ℝ) ^ 3 ≤ C * (n : ℝ) ^ ε := by
    have := hb n hn0
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow] at this
    rw [Nat.card_divisors hn0]
    push_cast
    exact this
  calc (∑ u : (ZMod n)ˣ, aCoef2 n t u ^ 2 : ℝ)
      ≤ 2 * 4 ^ #n.primeFactors * (#n.divisors : ℝ) ^ 3 * n := by exact_mod_cast hexp
    _ = 2 * ((4 : ℝ) ^ #n.primeFactors * (#n.divisors : ℝ) ^ 3) * n := by ring
    _ ≤ 2 * (C * (n : ℝ) ^ ε) * n := by gcongr
    _ = 2 * C * (n : ℝ) ^ (1 + ε) := by
        rw [Real.rpow_add hnpos, Real.rpow_one]; ring

/-! ## The character expansion (Lemma 7(b)) -/

section Characters

variable (n : ℕ) [NeZero n] (t : ℤ)

/-- `â(χ) = φ(n)⁻¹ Σ_b a(b) χ(b⁻¹)`. -/
noncomputable def ahat2 (χ : DirichletCharacter ℂ n) : ℂ :=
  (n.totient : ℂ)⁻¹ * ∑ u : (ZMod n)ˣ, (aCoef2 n t u : ℂ) * χ ((u : ZMod n)⁻¹)

/-- **Fourier inversion**: `a(b) = Σ_χ â(χ) χ(b)` for every unit `b`. -/
theorem ahat2_inversion (v : (ZMod n)ˣ) :
    (aCoef2 n t v : ℂ) = ∑ χ : DirichletCharacter ℂ n, ahat2 n t χ * χ v := by
  unfold ahat2
  simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_char_units]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, if_true]
  field_simp [totient_ne_zero n]

/-- **Plancherel**: `Σ_χ |â(χ)|² = φ(n)⁻¹ Σ_b a(b)²`. -/
theorem ahat2_plancherel :
    ∑ χ : DirichletCharacter ℂ n, ‖ahat2 n t χ‖ ^ 2 =
      (n.totient : ℝ)⁻¹ * ∑ u : (ZMod n)ˣ, (aCoef2 n t u : ℝ) ^ 2 := by
  have hφ := totient_ne_zero n
  have key : ∑ χ : DirichletCharacter ℂ n, ahat2 n t χ * (starRingEnd ℂ) (ahat2 n t χ) =
      (n.totient : ℂ)⁻¹ * ∑ u : (ZMod n)ˣ, (aCoef2 n t u : ℂ) ^ 2 := by
    have hc : ∀ χ : DirichletCharacter ℂ n, (starRingEnd ℂ) (ahat2 n t χ) =
        (n.totient : ℂ)⁻¹ * ∑ v : (ZMod n)ˣ, (aCoef2 n t v : ℂ) * χ v := by
      intro χ
      unfold ahat2
      rw [map_mul, map_inv₀, map_natCast, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [map_mul, map_intCast, conj_char_inv]
    simp_rw [hc]
    unfold ahat2
    have hprod : ∀ χ : DirichletCharacter ℂ n,
        (n.totient : ℂ)⁻¹ * (∑ u : (ZMod n)ˣ, (aCoef2 n t u : ℂ) * χ ((u : ZMod n)⁻¹)) *
          ((n.totient : ℂ)⁻¹ * ∑ v : (ZMod n)ˣ, (aCoef2 n t v : ℂ) * χ v) =
        (n.totient : ℂ)⁻¹ ^ 2 * ∑ u : (ZMod n)ˣ, ∑ v : (ZMod n)ˣ,
          (aCoef2 n t u : ℂ) * (aCoef2 n t v : ℂ) * (χ ((u : ZMod n)⁻¹) * χ v) := by
      intro χ
      calc _ = (n.totient : ℂ)⁻¹ ^ 2 *
            ((∑ u : (ZMod n)ˣ, (aCoef2 n t u : ℂ) * χ ((u : ZMod n)⁻¹)) *
              ∑ v : (ZMod n)ˣ, (aCoef2 n t v : ℂ) * χ v) := by ring
        _ = _ := by
          rw [Finset.sum_mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          ring
    have hswap : ∑ χ : DirichletCharacter ℂ n, ∑ u : (ZMod n)ˣ, ∑ v : (ZMod n)ˣ,
        (aCoef2 n t u : ℂ) * (aCoef2 n t v : ℂ) * (χ ((u : ZMod n)⁻¹) * χ v) =
        ∑ u : (ZMod n)ˣ, (aCoef2 n t u : ℂ) ^ 2 * n.totient := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, sum_char_units]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, mem_univ, if_true]
      ring
    simp_rw [hprod]
    rw [← Finset.mul_sum, hswap, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    field_simp
  have hnorm : ∀ z : ℂ, ((‖z‖ : ℝ) : ℂ) ^ 2 = z * (starRingEnd ℂ) z := by
    intro z; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  apply Complex.ofReal_injective
  push_cast
  simp_rw [hnorm]
  rw [key]

/-- Cauchy–Schwarz over the `φ(n)` characters and Plancherel:
`Σ_χ |â(χ)| ≤ (Σ_b a(b)²)^{1/2}`. -/
theorem sum_norm_ahat2_le_sqrt :
    ∑ χ : DirichletCharacter ℂ n, ‖ahat2 n t χ‖ ≤
      Real.sqrt (∑ u : (ZMod n)ˣ, (aCoef2 n t u : ℝ) ^ 2) := by
  have hφ : (0 : ℝ) < n.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [Real.le_sqrt (by positivity) (by positivity)]
  calc (∑ χ : DirichletCharacter ℂ n, ‖ahat2 n t χ‖) ^ 2
      ≤ #(univ : Finset (DirichletCharacter ℂ n)) *
          ∑ χ : DirichletCharacter ℂ n, ‖ahat2 n t χ‖ ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ = ∑ u : (ZMod n)ˣ, (aCoef2 n t u : ℝ) ^ 2 := by
        rw [card_univ, card_characters, ahat2_plancherel, ← mul_assoc, mul_inv_cancel₀ hφ.ne',
          one_mul]

/-- **Lemma 7(b)**: `Σ_χ |â(χ)| ≪_ε n^{1/2+ε}`, uniformly in `t`. -/
theorem sum_norm_ahat2 (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] (t : ℤ),
      ∑ χ : DirichletCharacter ℂ n, ‖ahat2 n t χ‖ ≤ C * (n : ℝ) ^ (1 / 2 + ε) := by
  obtain ⟨C, hC, hb⟩ := secondMoment2 (2 * ε) (by positivity)
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, fun n _ t => ?_⟩
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine le_trans (sum_norm_ahat2_le_sqrt n t) ?_
  calc Real.sqrt (∑ u : (ZMod n)ˣ, (aCoef2 n t u : ℝ) ^ 2)
      ≤ Real.sqrt (C * (n : ℝ) ^ (1 + 2 * ε)) := Real.sqrt_le_sqrt (hb n t)
    _ = Real.sqrt C * (n : ℝ) ^ (1 / 2 + ε) := by
        rw [Real.sqrt_mul hC.le]
        congr 1
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn]
        congr 1; ring

/-- `δ_t(n) = Σ_{q ∣ n} λ(n/q) ν_t(q)` with `ν_t(q) = φ(q)⁻¹ Σ_{c unit} N_q(t² − 4c²)`, in the
hyperbola form `cnt 2` of `Local.lean`. -/
noncomputable def δn2 : ℂ :=
  ∑ q ∈ n.divisors, if h : q = 0 then 0 else
    haveI : NeZero q := ⟨h⟩
    (liouv (n / q) : ℂ) * ((cnt (q := q) 2 (t : ZMod q) : ℂ) / (q.totient : ℂ))

/-- **`â(χ₀) = δ_t(n)`**: the mean of `a` over the units is `δ_t(n)`. -/
theorem ahat2_one : ahat2 n t 1 = δn2 n t := by
  unfold ahat2 δn2 aCoef2
  have h1 : ∀ u : (ZMod n)ˣ, (1 : DirichletCharacter ℂ n) ((u : ZMod n)⁻¹) = 1 := by
    intro u; rw [ZMod.inv_coe_unit]; exact MulChar.one_apply (Units.isUnit _)
  simp_rw [h1, mul_one]
  push_cast
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hqd => ?_
  have hq0 : q ≠ 0 := (Nat.pos_of_mem_divisors hqd).ne'
  rw [dif_neg hq0]
  haveI : NeZero q := ⟨hq0⟩
  have hqn := Nat.dvd_of_mem_divisors hqd
  rw [← Finset.mul_sum]
  have e : ∑ u : (ZMod n)ˣ, (Nq q (t ^ 2 - 4 * (((u : ZMod n).val : ℕ) : ℤ) ^ 2) : ℂ) =
      ((#{u : (ZMod n)ˣ | ZMod.unitsMap hqn u = 1} * cnt (q := q) 2 (t : ZMod q) : ℕ) : ℂ) := by
    rw [cnt, ← sum_unitsMap hqn
      (fun c => #{α : ZMod q | α * ((t : ZMod q) - α) = (c : ZMod q) ^ 2})]
    push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Nq_eq_hc2 hqn]; rfl
  have hk := kernel_mul_totient hqn
  have hφq : (q.totient : ℂ) ≠ 0 := totient_ne_zero q
  have hφn := totient_ne_zero n
  have hk' : (#{u : (ZMod n)ˣ | ZMod.unitsMap hqn u = 1} : ℂ) = (n.totient : ℂ) / q.totient := by
    rw [eq_div_iff hφq]; exact_mod_cast hk
  rw [e]
  push_cast
  rw [hk']
  field_simp

end Characters

end Squares

end CubeMurmurations
