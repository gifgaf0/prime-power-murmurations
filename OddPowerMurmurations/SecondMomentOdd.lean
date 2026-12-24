import PrimeCubeMurmurations.SecondMoment

/-!
# Lemma 8 for every odd exponent `j`: the second moment

For `n ≥ 1`, `t ∈ ℤ` and a unit `b` mod `n` put
`a^{(j)}(b) = a_{t² − 4b^j}(n) = Σ_{q ∣ n} λ(n/q) N_q(t² − 4b^j)` (`aCoefj`).

* `card_unit_pow_one_le`: for odd `j`, `#{x ∈ (ℤ/q)ˣ : x^j = 1} ≤ j^{ω(q)}` (at `2^k` only `x = 1`,
  since `j` is odd; at odd prime powers the units are cyclic).
* `Qlocj_le`: uniformly in `t`, `Q^{(j)}(q) = Σ_{c unit} N_q(t² − 4c^j)² ≤ 2 · j^{ω(q)} τ(q) q`.
  The pairs `(α, α')` with `α(t − α) = α'(t − α')` are counted exactly as for `j = 3`
  (`CubeMurmurations.card_pairs_le`); only the root count changes.
* `secondMomentj_explicit`: `Σ_b a^{(j)}(b)² ≤ 2 · j^{ω(n)} τ(n)³ n`, and `secondMomentj`:
  `≪_{j,ε} n^{1+ε}` uniformly in `t`.
* The character expansion `a^{(j)} = Σ_χ â^{(j)}(χ) χ` (`ahatj_inversion`), Plancherel,
  `Σ_χ |â^{(j)}(χ)| ≪_{j,ε} n^{1/2+ε}` (`sum_norm_ahatj`) and `â^{(j)}(χ₀) = δ^{(j)}_t(n)`
  (`ahatj_one`).
-/

open Finset CubeMurmurations

namespace OddMurmurations

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! ## `j`-th roots of unity: at most `j^{ω(q)}` -/

lemma card_unit_pow_one_primePow {j : ℕ} (hj : Odd j) (p k : ℕ) (hp : p.Prime) (hk : 0 < k)
    [NeZero (p ^ k)] : #{x : (ZMod (p ^ k))ˣ | x ^ j = 1} ≤ j := by
  by_cases hp2 : p = 2
  · subst hp2
    have hcard : Fintype.card (ZMod (2 ^ k))ˣ = 2 ^ (k - 1) := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow Nat.prime_two hk]; simp
    have hall : ∀ x : (ZMod (2 ^ k))ˣ, x ^ j = 1 → x = 1 := by
      intro x hx
      have h2 : x ^ (2 ^ (k - 1)) = 1 := by rw [← hcard]; exact pow_card_eq_one
      have hg : x ^ Nat.gcd j (2 ^ (k - 1)) = 1 := pow_gcd_eq_one.mpr ⟨hx, h2⟩
      have hcop : Nat.gcd j (2 ^ (k - 1)) = 1 :=
        Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hj)
      rwa [hcop, pow_one] at hg
    calc #{x : (ZMod (2 ^ k))ˣ | x ^ j = 1} ≤ #({1} : Finset (ZMod (2 ^ k))ˣ) := by
          apply Finset.card_le_card
          intro x hx
          simp only [mem_filter, mem_univ, true_and] at hx
          simp [hall x hx]
      _ ≤ j := by rw [card_singleton]; exact hj.pos
  · haveI := ZMod.isCyclic_units_of_prime_pow p hp hp2 k
    exact IsCyclic.card_pow_eq_one_le hj.pos

/-- For odd `j`, `#{x ∈ (ZMod q)ˣ : x^j = 1} ≤ j^{ω(q)}`. -/
theorem card_unit_pow_one_le {j : ℕ} (hj : Odd j) (q : ℕ) [NeZero q] :
    #{x : (ZMod q)ˣ | x ^ j = 1} ≤ j ^ #q.primeFactors := by
  suffices h : ∀ n : ℕ, n ≠ 0 → Nat.card {x : (ZMod n)ˣ // x ^ j = 1} ≤ j ^ #n.primeFactors by
    have := h q (NeZero.ne q)
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro hn
    haveI : NeZero (p ^ k) := ⟨hn⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.primeFactors_prime_pow hk.ne' hp,
      card_singleton, pow_one]
    exact card_unit_pow_one_primePow hj p k hp hk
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

/-- A value has at most `j^{ω(q)}` unit `j`-th roots, for odd `j`. -/
lemma card_unit_pow_roots_le {j : ℕ} (hj : Odd j) (q : ℕ) [NeZero q] (B : ZMod q) :
    #{c : (ZMod q)ˣ | (c : ZMod q) ^ j = B} ≤ j ^ #q.primeFactors := by
  by_cases hex : ∃ c0 : (ZMod q)ˣ, (c0 : ZMod q) ^ j = B
  · obtain ⟨c0, hc0⟩ := hex
    refine le_trans ?_ (card_unit_pow_one_le hj q)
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

/-! ## The local moment -/

/-- `Q^{(j)}(q) = Σ_{c unit} N_q(t² − 4c^j)²`, in the hyperbola form. -/
def Qlocj {q : ℕ} [NeZero q] (j : ℕ) (t : ZMod q) : ℕ :=
  ∑ c : (ZMod q)ˣ, hc t ((c : ZMod q) ^ j) ^ 2

/-- **The local moment bound**, uniform in `t`: `Q^{(j)}(q) ≤ j^{ω(q)} · 2 τ(q) q` for odd `j`. -/
theorem Qlocj_le {j : ℕ} (hj : Odd j) (q : ℕ) [NeZero q] (t : ZMod q) :
    Qlocj j t ≤ j ^ #q.primeFactors * (2 * (#q.divisors * q)) := by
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
  calc #T ≤ j ^ #q.primeFactors * #S := by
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
            _ ≤ j ^ #q.primeFactors := card_unit_pow_roots_le hj q _
    _ ≤ j ^ #q.primeFactors * (2 * (#q.divisors * q)) :=
        Nat.mul_le_mul_left _ (card_pairs_le t)

/-! ## The second moment at level `n` -/

/-- `a^{(j)}(b) = Σ_{q ∣ n} λ(n/q) N_q(t² − 4b^j)`, `b` lifted to `0 ≤ b < n`. -/
def aCoefj (n j : ℕ) (t : ℤ) (b : ZMod n) : ℤ :=
  ∑ q ∈ n.divisors, liouv (n / q) * (Nq q (t ^ 2 - 4 * ((b.val : ℕ) : ℤ) ^ j) : ℤ)

lemma Nq_eq_hc_j {n q : ℕ} [NeZero n] [NeZero q] (hqn : q ∣ n) (j : ℕ) (t : ℤ)
    (u : (ZMod n)ˣ) :
    Nq q (t ^ 2 - 4 * (((u : ZMod n).val : ℕ) : ℤ) ^ j) =
      hc (t : ZMod q) ((ZMod.unitsMap hqn u : ZMod q) ^ j) := by
  rw [hyperbola, hc, ZMod.unitsMap_val, ZMod.cast_eq_val]
  push_cast
  rfl

/-- **Lemma 8 for odd `j`, explicit form**: uniformly in `t`,
`Σ_b a^{(j)}(b)² ≤ 2 · j^{ω(n)} τ(n)³ n`. -/
theorem secondMomentj_explicit {j : ℕ} (hj : Odd j) (n : ℕ) [NeZero n] (t : ℤ) :
    ∑ u : (ZMod n)ˣ, aCoefj n j t u ^ 2 ≤
      2 * j ^ #n.primeFactors * (#n.divisors : ℤ) ^ 3 * n := by
  have hn0 : n ≠ 0 := NeZero.ne n
  have hCS : ∀ u : (ZMod n)ˣ, aCoefj n j t u ^ 2 ≤ (#n.divisors : ℤ) *
      ∑ q ∈ n.divisors, (Nq q (t ^ 2 - 4 * (((u : ZMod n).val : ℕ) : ℤ) ^ j) : ℤ) ^ 2 := by
    intro u
    refine le_trans (sq_sum_le_card_mul_sum_sq) (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [mul_pow, liouv_sq, one_mul]
  have hq : ∀ q ∈ n.divisors, ∑ u : (ZMod n)ˣ,
      (Nq q (t ^ 2 - 4 * (((u : ZMod n).val : ℕ) : ℤ) ^ j) : ℤ) ^ 2 ≤
        2 * j ^ #n.primeFactors * #n.divisors * n := by
    intro q hqd
    have hqn := Nat.dvd_of_mem_divisors hqd
    haveI : NeZero q := ⟨(Nat.pos_of_mem_divisors hqd).ne'⟩
    have e : ∑ u : (ZMod n)ˣ, (Nq q (t ^ 2 - 4 * (((u : ZMod n).val : ℕ) : ℤ) ^ j) : ℤ) ^ 2 =
        ((#{u : (ZMod n)ˣ | ZMod.unitsMap hqn u = 1} * Qlocj j (t : ZMod q) : ℕ) : ℤ) := by
      rw [Qlocj, ← sum_unitsMap hqn (fun c => hc (t : ZMod q) ((c : ZMod q) ^ j) ^ 2)]
      push_cast
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Nq_eq_hc_j hqn]
    rw [e]
    have h1 := kernel_le hqn
    have h2 := Qlocj_le hj q (t : ZMod q)
    have h3 : #q.primeFactors ≤ #n.primeFactors :=
      Finset.card_le_card (Nat.primeFactors_mono hqn hn0)
    have h4 : #q.divisors ≤ #n.divisors := Finset.card_le_card (Nat.divisors_subset_of_dvd hn0 hqn)
    have h5 : n / q * q = n := Nat.div_mul_cancel hqn
    have hj1 : 1 ≤ j := hj.pos
    have key : #{u : (ZMod n)ˣ | ZMod.unitsMap hqn u = 1} * Qlocj j (t : ZMod q) ≤
        2 * j ^ #n.primeFactors * #n.divisors * n :=
      calc _ ≤ (n / q) * (j ^ #q.primeFactors * (2 * (#q.divisors * q))) := Nat.mul_le_mul h1 h2
        _ = 2 * j ^ #q.primeFactors * #q.divisors * (n / q * q) := by ring
        _ ≤ 2 * j ^ #n.primeFactors * #n.divisors * n := by
            rw [h5]
            gcongr
    exact_mod_cast key
  calc ∑ u : (ZMod n)ˣ, aCoefj n j t u ^ 2
      ≤ ∑ u : (ZMod n)ˣ, (#n.divisors : ℤ) *
          ∑ q ∈ n.divisors, (Nq q (t ^ 2 - 4 * (((u : ZMod n).val : ℕ) : ℤ) ^ j) : ℤ) ^ 2 :=
        Finset.sum_le_sum fun u _ => hCS u
    _ = (#n.divisors : ℤ) * ∑ q ∈ n.divisors, ∑ u : (ZMod n)ˣ,
          (Nq q (t ^ 2 - 4 * (((u : ZMod n).val : ℕ) : ℤ) ^ j) : ℤ) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (#n.divisors : ℤ) * ∑ _q ∈ n.divisors, (2 * j ^ #n.primeFactors * #n.divisors * n : ℤ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q hqd => by exact_mod_cast hq q hqd)
          (by positivity)
    _ = 2 * j ^ #n.primeFactors * (#n.divisors : ℤ) ^ 3 * n := by
        rw [sum_const, nsmul_eq_mul]; ring

/-- **Lemma 8 for odd `j`**: for every `ε > 0` there is `C` such that
`Σ_b a^{(j)}(b)² ≤ C n^{1+ε}` for every `n ≥ 1` and every `t ∈ ℤ`. -/
theorem secondMomentj {j : ℕ} (hj : Odd j) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] (t : ℤ),
      (∑ u : (ZMod n)ˣ, aCoefj n j t u ^ 2 : ℝ) ≤ C * (n : ℝ) ^ (1 + ε) := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj.pos
  obtain ⟨C, hC, hb⟩ := factorization_prod_le (fun k => (j : ℝ) * ((k : ℝ) + 1) ^ 3)
    (fun k => by positivity) j hj1 3 (fun k => le_rfl) ε hε
  refine ⟨2 * C, by positivity, fun n _ t => ?_⟩
  have hn0 : n ≠ 0 := NeZero.ne n
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hexp := secondMomentj_explicit hj n t
  have hg : (j : ℝ) ^ #n.primeFactors * (#n.divisors : ℝ) ^ 3 ≤ C * (n : ℝ) ^ ε := by
    have := hb n hn0
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow] at this
    rw [Nat.card_divisors hn0]
    push_cast
    exact this
  calc (∑ u : (ZMod n)ˣ, aCoefj n j t u ^ 2 : ℝ)
      ≤ 2 * (j : ℝ) ^ #n.primeFactors * (#n.divisors : ℝ) ^ 3 * n := by exact_mod_cast hexp
    _ = 2 * ((j : ℝ) ^ #n.primeFactors * (#n.divisors : ℝ) ^ 3) * n := by ring
    _ ≤ 2 * (C * (n : ℝ) ^ ε) * n := by gcongr
    _ = 2 * C * (n : ℝ) ^ (1 + ε) := by
        rw [Real.rpow_add hnpos, Real.rpow_one]; ring

/-! ## The character expansion -/

section Characters

variable (n j : ℕ) [NeZero n] (t : ℤ)

/-- `â^{(j)}(χ) = φ(n)⁻¹ Σ_b a^{(j)}(b) χ(b⁻¹)`. -/
noncomputable def ahatj (χ : DirichletCharacter ℂ n) : ℂ :=
  (n.totient : ℂ)⁻¹ * ∑ u : (ZMod n)ˣ, (aCoefj n j t u : ℂ) * χ ((u : ZMod n)⁻¹)

/-- **Fourier inversion**: `a^{(j)}(b) = Σ_χ â^{(j)}(χ) χ(b)` for every unit `b`. -/
theorem ahatj_inversion (v : (ZMod n)ˣ) :
    (aCoefj n j t v : ℂ) = ∑ χ : DirichletCharacter ℂ n, ahatj n j t χ * χ v := by
  unfold ahatj
  simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_char_units]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, if_true]
  field_simp [totient_ne_zero n]

/-- **Plancherel**: `Σ_χ |â^{(j)}(χ)|² = φ(n)⁻¹ Σ_b a^{(j)}(b)²`. -/
theorem ahatj_plancherel :
    ∑ χ : DirichletCharacter ℂ n, ‖ahatj n j t χ‖ ^ 2 =
      (n.totient : ℝ)⁻¹ * ∑ u : (ZMod n)ˣ, (aCoefj n j t u : ℝ) ^ 2 := by
  have hφ := totient_ne_zero n
  have key : ∑ χ : DirichletCharacter ℂ n, ahatj n j t χ * (starRingEnd ℂ) (ahatj n j t χ) =
      (n.totient : ℂ)⁻¹ * ∑ u : (ZMod n)ˣ, (aCoefj n j t u : ℂ) ^ 2 := by
    have hc : ∀ χ : DirichletCharacter ℂ n, (starRingEnd ℂ) (ahatj n j t χ) =
        (n.totient : ℂ)⁻¹ * ∑ v : (ZMod n)ˣ, (aCoefj n j t v : ℂ) * χ v := by
      intro χ
      unfold ahatj
      rw [map_mul, map_inv₀, map_natCast, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [map_mul, map_intCast, conj_char_inv]
    simp_rw [hc]
    unfold ahatj
    have hprod : ∀ χ : DirichletCharacter ℂ n,
        (n.totient : ℂ)⁻¹ * (∑ u : (ZMod n)ˣ, (aCoefj n j t u : ℂ) * χ ((u : ZMod n)⁻¹)) *
          ((n.totient : ℂ)⁻¹ * ∑ v : (ZMod n)ˣ, (aCoefj n j t v : ℂ) * χ v) =
        (n.totient : ℂ)⁻¹ ^ 2 * ∑ u : (ZMod n)ˣ, ∑ v : (ZMod n)ˣ,
          (aCoefj n j t u : ℂ) * (aCoefj n j t v : ℂ) * (χ ((u : ZMod n)⁻¹) * χ v) := by
      intro χ
      calc _ = (n.totient : ℂ)⁻¹ ^ 2 *
            ((∑ u : (ZMod n)ˣ, (aCoefj n j t u : ℂ) * χ ((u : ZMod n)⁻¹)) *
            ∑ v : (ZMod n)ˣ, (aCoefj n j t v : ℂ) * χ v) := by ring
        _ = _ := by
          rw [Finset.sum_mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          ring
    have hswap : ∑ χ : DirichletCharacter ℂ n, ∑ u : (ZMod n)ˣ, ∑ v : (ZMod n)ˣ,
        (aCoefj n j t u : ℂ) * (aCoefj n j t v : ℂ) * (χ ((u : ZMod n)⁻¹) * χ v) =
        ∑ u : (ZMod n)ˣ, (aCoefj n j t u : ℂ) ^ 2 * n.totient := by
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

/-- `Σ_χ |â^{(j)}(χ)| ≤ (Σ_b a^{(j)}(b)²)^{1/2}`, by Cauchy–Schwarz and Plancherel. -/
theorem sum_norm_ahatj_le_sqrt :
    ∑ χ : DirichletCharacter ℂ n, ‖ahatj n j t χ‖ ≤
      Real.sqrt (∑ u : (ZMod n)ˣ, (aCoefj n j t u : ℝ) ^ 2) := by
  have hφ : (0 : ℝ) < n.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [Real.le_sqrt (by positivity) (by positivity)]
  calc (∑ χ : DirichletCharacter ℂ n, ‖ahatj n j t χ‖) ^ 2
      ≤ #(univ : Finset (DirichletCharacter ℂ n)) *
          ∑ χ : DirichletCharacter ℂ n, ‖ahatj n j t χ‖ ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ = ∑ u : (ZMod n)ˣ, (aCoefj n j t u : ℝ) ^ 2 := by
        rw [card_univ, card_characters, ahatj_plancherel, ← mul_assoc, mul_inv_cancel₀ hφ.ne',
          one_mul]

/-- `δ^{(j)}_t(n) = Σ_{q ∣ n} λ(n/q) ν^{(j)}_t(q)`, with `ν` in the hyperbola form `cnt`. -/
noncomputable def δnj : ℂ :=
  ∑ q ∈ n.divisors, if h : q = 0 then 0 else
    haveI : NeZero q := ⟨h⟩
    (liouv (n / q) : ℂ) * ((cnt (q := q) j (t : ZMod q) : ℂ) / (q.totient : ℂ))

/-- **`â^{(j)}(χ₀) = δ^{(j)}_t(n)`**: the mean of `a^{(j)}` over the units is `δ^{(j)}_t(n)`. -/
theorem ahatj_one : ahatj n j t 1 = δnj n j t := by
  unfold ahatj δnj aCoefj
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
  have e : ∑ u : (ZMod n)ˣ, (Nq q (t ^ 2 - 4 * (((u : ZMod n).val : ℕ) : ℤ) ^ j) : ℂ) =
      ((#{u : (ZMod n)ˣ | ZMod.unitsMap hqn u = 1} * cnt (q := q) j (t : ZMod q) : ℕ) : ℂ) := by
    rw [cnt, ← sum_unitsMap hqn (fun c => #{α : ZMod q | α * ((t : ZMod q) - α) = (c : ZMod q) ^ j})]
    push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Nq_eq_hc_j hqn]; rfl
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

/-- **Lemma 8 for odd `j`, second part**: `Σ_χ |â^{(j)}(χ)| ≪_{j,ε} n^{1/2+ε}`, uniformly in `t`. -/
theorem sum_norm_ahatj {j : ℕ} (hj : Odd j) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] (t : ℤ),
      ∑ χ : DirichletCharacter ℂ n, ‖ahatj n j t χ‖ ≤ C * (n : ℝ) ^ (1 / 2 + ε) := by
  obtain ⟨C, hC, hb⟩ := secondMomentj hj (2 * ε) (by positivity)
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, fun n _ t => ?_⟩
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine le_trans (sum_norm_ahatj_le_sqrt n j t) ?_
  calc Real.sqrt (∑ u : (ZMod n)ˣ, (aCoefj n j t u : ℝ) ^ 2)
      ≤ Real.sqrt (C * (n : ℝ) ^ (1 + 2 * ε)) := Real.sqrt_le_sqrt (hb n t)
    _ = Real.sqrt C * (n : ℝ) ^ (1 / 2 + ε) := by
        rw [Real.sqrt_mul hC.le]
        congr 1
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn]
        congr 1; ring

end OddMurmurations
