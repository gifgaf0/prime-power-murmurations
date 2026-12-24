import PrimeCubeMurmurations.Local
import PrimeCubeMurmurations.Divisor

/-!
# Lemma 8: the second moment

For `n ≥ 1`, `t ∈ ℤ` and a unit `b` mod `n` put `a(b) = a_{t² − 4b³}(n) = Σ_{q ∣ n} λ(n/q) N_q(t² − 4b³)`
(`aCoef`). The lemma says that, uniformly in `t`,
* `Σ_b a(b)² ≪_ε n^{1+ε}` (`secondMoment`), and
* writing `a = Σ_χ â(χ) χ` over the Dirichlet characters mod `n` (`ahat`, `ahat_inversion`),
  `â(χ₀) = δ_t(n)` (`ahat_one`) and `Σ_χ |â(χ)| ≪_ε n^{1/2+ε}` (`sum_norm_ahat`).

The proof of the moment bound is shorter than the one in the paper and avoids counting square
roots modulo prime powers. By Lemma 1, `N_q(t² − 4B) = #{α : α(t − α) = B}`, so
`Q(q) = Σ_{c unit} N_q(t² − 4c³)²` counts triples `(c, α, α')` with `α(t−α) = α'(t−α') = c³`.
Since `α(t−α) − α'(t−α') = (α − α')(t − α − α')`, the pairs `(α, α')` map, at most two to one,
into `{(d, s) : ds = 0}`, which has at most `τ(q) q` elements; and a unit has at most `3^{ω(q)}`
cube roots. So `Q(q) ≤ 2 · 3^{ω(q)} τ(q) q` (`Qloc_le`) for every `t`, and
`Σ_b a(b)² ≤ 2 · 3^{ω(n)} τ(n)³ n` (`secondMoment_explicit`); the divisor bound finishes.
-/

open Finset

namespace CubeMurmurations

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! ## Local counting -/

section Local

variable {q : ℕ} [NeZero q]

/-- `h_q(t, B) = #{α mod q : α(t − α) = B}`, equal to `N_q(t² − 4B)` by Lemma 1. -/
def hc (t B : ZMod q) : ℕ := #{α : ZMod q | α * (t - α) = B}

/-- The local moment `Q(q) = Σ_{c unit} N_q(t² − 4c³)²`, in the hyperbola form. -/
def Qloc (t : ZMod q) : ℕ := ∑ c : (ZMod q)ˣ, hc t ((c : ZMod q) ^ 3) ^ 2

lemma two_mul_eq_zero (y : ZMod q) (hy : 2 * y = 0) : y = 0 ∨ y = ((q / 2 : ℕ) : ZMod q) := by
  have h0 : ((2 * y.val : ℕ) : ZMod q) = 0 := by push_cast; rw [ZMod.natCast_zmod_val]; exact hy
  obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff _ _).mp h0
  have hlt := ZMod.val_lt y
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  rcases c with _ | _ | c
  · left; rw [← ZMod.val_eq_zero]; omega
  · right; rw [← ZMod.natCast_zmod_val y]; congr 1; omega
  · exfalso; nlinarith

/-- `2α = v` has at most two solutions mod `q`. -/
lemma card_two_mul_le (v : ZMod q) : #{α : ZMod q | 2 * α = v} ≤ 2 := by
  by_cases hex : ∃ x0 : ZMod q, 2 * x0 = v
  · obtain ⟨x0, hx0⟩ := hex
    calc #{α : ZMod q | 2 * α = v}
        ≤ #(({0, ((q / 2 : ℕ) : ZMod q)} : Finset (ZMod q)).image (· + x0)) := by
          apply Finset.card_le_card
          intro x hx
          simp only [mem_filter, mem_univ, true_and] at hx
          rw [mem_image]
          refine ⟨x - x0, ?_, by ring⟩
          have : 2 * (x - x0) = 0 := by rw [mul_sub, hx, hx0, sub_self]
          rcases two_mul_eq_zero _ this with h | h <;> simp [h]
      _ ≤ #({0, ((q / 2 : ℕ) : ZMod q)} : Finset (ZMod q)) := card_image_le
      _ ≤ 2 := card_le_two
  · push Not at hex
    rw [Finset.card_eq_zero.mpr]
    · omega
    · ext x; simp [hex x]

/-- `#{x mod q : k ∣ x} ≤ q/k` for `k ∣ q`. -/
lemma card_dvd_val_le (k : ℕ) (hk : k ∣ q) : #{x : ZMod q | k ∣ x.val} ≤ q / k := by
  have hq : q ≠ 0 := NeZero.ne q
  have hk0 : k ≠ 0 := by rintro rfl; exact hq (zero_dvd_iff.mp hk)
  calc #{x : ZMod q | k ∣ x.val} ≤ #(range (q / k)) := by
        refine Finset.card_le_card_of_injOn (fun x => x.val / k) ?_ ?_
        · intro x hx
          simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx
          simp only [coe_range, Set.mem_Iio]
          obtain ⟨a, ha⟩ := hx
          obtain ⟨b, hb⟩ := hk
          have hlt := ZMod.val_lt x
          rw [ha, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hk0), hb,
            Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hk0)]
          rw [ha, hb] at hlt
          exact Nat.lt_of_mul_lt_mul_left hlt
        · intro x hx y hy hxy
          simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx hy
          apply ZMod.val_injective
          simp only at hxy
          rw [← Nat.div_mul_cancel hx, ← Nat.div_mul_cancel hy, hxy]
    _ = q / k := card_range _

/-- **The pairs with product zero**: `#{(d, s) : ds = 0} ≤ τ(q) q`. -/
lemma card_mul_eq_zero_le : #{p : ZMod q × ZMod q | p.1 * p.2 = 0} ≤ #q.divisors * q := by
  have hq : q ≠ 0 := NeZero.ne q
  set A : ℕ → Finset (ZMod q) := fun k => {x : ZMod q | k ∣ x.val} with hA
  calc #{p : ZMod q × ZMod q | p.1 * p.2 = 0}
      ≤ #(q.divisors.biUnion (fun k => A k ×ˢ A (q / k))) := by
        apply Finset.card_le_card
        intro p hp
        simp only [mem_filter, mem_univ, true_and] at hp
        have hd : q ∣ p.1.val * p.2.val := by
          rw [← ZMod.natCast_eq_zero_iff]; push_cast
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; exact hp
        obtain ⟨k1, k2, h1, h2, h12⟩ := Nat.dvd_mul.mp hd
        rw [mem_biUnion]
        have hk1 : k1 ∈ q.divisors := Nat.mem_divisors.mpr ⟨⟨k2, h12.symm⟩, hq⟩
        refine ⟨k1, hk1, ?_⟩
        have hk10 : 0 < k1 := Nat.pos_of_mem_divisors hk1
        have hk2 : q / k1 = k2 := by rw [← h12, Nat.mul_div_cancel_left _ hk10]
        rw [mem_product, hk2]
        simp only [hA, mem_filter, mem_univ, true_and]
        exact ⟨h1, h2⟩
    _ ≤ ∑ k ∈ q.divisors, #(A k ×ˢ A (q / k)) := card_biUnion_le
    _ ≤ ∑ k ∈ q.divisors, q := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkq := Nat.dvd_of_mem_divisors hk
        have hk0 : 0 < k := Nat.pos_of_mem_divisors hk
        rw [card_product]
        calc #(A k) * #(A (q / k)) ≤ (q / k) * (q / (q / k)) :=
              Nat.mul_le_mul (card_dvd_val_le k hkq) (card_dvd_val_le _ (Nat.div_dvd_of_dvd hkq))
          _ = q := by rw [Nat.div_div_self hkq hq, Nat.div_mul_cancel hkq]
    _ = #q.divisors * q := by rw [sum_const, smul_eq_mul]

/-- **The pairs on a hyperbola level set**:
`#{(α, α') : α(t − α) = α'(t − α')} ≤ 2 τ(q) q`. -/
lemma card_pairs_le (t : ZMod q) :
    #{p : ZMod q × ZMod q | p.1 * (t - p.1) = p.2 * (t - p.2)} ≤ 2 * (#q.divisors * q) := by
  refine le_trans (card_le_mul_card_image_of_maps_to (f := fun p : ZMod q × ZMod q =>
      (p.1 - p.2, t - p.1 - p.2)) (t := {p : ZMod q × ZMod q | p.1 * p.2 = 0}) ?_ 2 ?_)
    (Nat.mul_le_mul_left 2 card_mul_eq_zero_le)
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    linear_combination hp
  · intro b _
    calc #{p ∈ ({p : ZMod q × ZMod q | p.1 * (t - p.1) = p.2 * (t - p.2)} : Finset _) |
          (p.1 - p.2, t - p.1 - p.2) = b}
        ≤ #{α : ZMod q | 2 * α = b.1 + t - b.2} := by
          refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
          · intro p hp
            simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hp ⊢
            rw [← hp.2]; ring
          · intro p hp p' hp' h
            simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hp hp'
            have e1 := congrArg Prod.fst hp.2
            have e2 := congrArg Prod.fst hp'.2
            simp only at e1 e2 h
            refine Prod.ext h ?_
            linear_combination h - e1 + e2
      _ ≤ 2 := card_two_mul_le _

end Local

/-! ## Cube roots of unity: at most `3^{ω(q)}` -/

lemma card_cube_one_primePow (p k : ℕ) (hp : p.Prime) (hk : 0 < k) [NeZero (p ^ k)] :
    #{x : (ZMod (p ^ k))ˣ | x ^ 3 = 1} ≤ 3 := by
  by_cases hp2 : p = 2
  · subst hp2
    have hcard : Fintype.card (ZMod (2 ^ k))ˣ = 2 ^ (k - 1) := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow Nat.prime_two hk]; simp
    have hall : ∀ x : (ZMod (2 ^ k))ˣ, x ^ 3 = 1 → x = 1 := by
      intro x hx
      have h2 : x ^ (2 ^ (k - 1)) = 1 := by rw [← hcard]; exact pow_card_eq_one
      have hg : x ^ Nat.gcd 3 (2 ^ (k - 1)) = 1 := pow_gcd_eq_one.mpr ⟨hx, h2⟩
      have hcop : Nat.gcd 3 (2 ^ (k - 1)) = 1 :=
        Nat.Coprime.pow_right _ (by norm_num : Nat.Coprime 3 2)
      rwa [hcop, pow_one] at hg
    calc #{x : (ZMod (2 ^ k))ˣ | x ^ 3 = 1} ≤ #({1} : Finset (ZMod (2 ^ k))ˣ) := by
          apply Finset.card_le_card
          intro x hx
          simp only [mem_filter, mem_univ, true_and] at hx
          simp [hall x hx]
      _ ≤ 3 := by simp
  · haveI := ZMod.isCyclic_units_of_prime_pow p hp hp2 k
    exact IsCyclic.card_pow_eq_one_le (by norm_num)

/-- `#{x ∈ (ZMod q)ˣ : x³ = 1} ≤ 3^{ω(q)}`. -/
theorem card_cube_one_le (q : ℕ) [NeZero q] :
    #{x : (ZMod q)ˣ | x ^ 3 = 1} ≤ 3 ^ #q.primeFactors := by
  suffices h : ∀ n : ℕ, n ≠ 0 → Nat.card {x : (ZMod n)ˣ // x ^ 3 = 1} ≤ 3 ^ #n.primeFactors by
    have := h q (NeZero.ne q)
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro hn
    haveI : NeZero (p ^ k) := ⟨hn⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.primeFactors_prime_pow hk.ne' hp,
      card_singleton, pow_one]
    exact card_cube_one_primePow p k hp hk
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
    have e1 : Nat.card {x : (ZMod (a * b))ˣ // x ^ 3 = 1} =
        Nat.card {y : (ZMod a)ˣ × (ZMod b)ˣ // y.1 ^ 3 = 1 ∧ y.2 ^ 3 = 1} := by
      refine Nat.card_congr (e.toEquiv.subtypeEquiv fun x => ?_)
      rw [← Prod.mk.injEq, ← Prod.pow_mk, Prod.mk.eta, ← Prod.one_eq_mk, MulEquiv.toEquiv_eq_coe,
        MulEquiv.coe_toEquiv, ← map_pow, MulEquiv.map_eq_one_iff]
    have e2 : Nat.card {y : (ZMod a)ˣ × (ZMod b)ˣ // y.1 ^ 3 = 1 ∧ y.2 ^ 3 = 1} =
        Nat.card {g : (ZMod a)ˣ // g ^ 3 = 1} * Nat.card {g : (ZMod b)ˣ // g ^ 3 = 1} := by
      rw [← Nat.card_prod]
      exact Nat.card_congr (Equiv.subtypeProdEquivProd (p := fun g : (ZMod a)ˣ => g ^ 3 = 1)
        (q := fun g : (ZMod b)ˣ => g ^ 3 = 1))
    rw [e1, e2, Nat.Coprime.primeFactors_mul hab, card_union_of_disjoint hab.disjoint_primeFactors, pow_add]
    exact Nat.mul_le_mul (iha ha0) (ihb hb0)

/-- A value has at most `3^{ω(q)}` unit cube roots. -/
lemma card_cube_roots_le (q : ℕ) [NeZero q] (B : ZMod q) :
    #{c : (ZMod q)ˣ | (c : ZMod q) ^ 3 = B} ≤ 3 ^ #q.primeFactors := by
  by_cases hex : ∃ c0 : (ZMod q)ˣ, (c0 : ZMod q) ^ 3 = B
  · obtain ⟨c0, hc0⟩ := hex
    refine le_trans ?_ (card_cube_one_le q)
    refine Finset.card_le_card_of_injOn (fun c => c * c0⁻¹) ?_ ?_
    · intro c hc
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hc ⊢
      have : c ^ 3 = c0 ^ 3 := Units.ext (by push_cast; rw [hc, hc0])
      rw [mul_pow, this, inv_pow, mul_inv_cancel]
    · intro c _ c' _ h
      simpa using h
  · push Not at hex
    rw [Finset.card_eq_zero.mpr]
    · exact Nat.zero_le _
    · ext c; simp [hex c]

/-- **The local moment bound**, uniform in `t`: `Q(q) ≤ 3^{ω(q)} · 2 τ(q) q`. -/
theorem Qloc_le (q : ℕ) [NeZero q] (t : ZMod q) :
    Qloc t ≤ 3 ^ #q.primeFactors * (2 * (#q.divisors * q)) := by
  set S : Finset (ZMod q × ZMod q) := {p | p.1 * (t - p.1) = p.2 * (t - p.2)}
  set T : Finset ((ZMod q)ˣ × (ZMod q × ZMod q)) :=
    {x | x.2.1 * (t - x.2.1) = (x.1 : ZMod q) ^ 3 ∧ x.2.2 * (t - x.2.2) = (x.1 : ZMod q) ^ 3}
  have hQ : Qloc t = #T := by
    have h1 : Qloc t = ∑ c : (ZMod q)ˣ, #{p : ZMod q × ZMod q |
        p.1 * (t - p.1) = (c : ZMod q) ^ 3 ∧ p.2 * (t - p.2) = (c : ZMod q) ^ 3} := by
      unfold Qloc hc
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [sq, ← card_product]
      congr 1
      ext p
      simp [mem_product]
    rw [h1, Finset.card_filter, Fintype.sum_prod_type]
    simp_rw [Finset.card_filter]
  rw [hQ]
  calc #T ≤ 3 ^ #q.primeFactors * #S := by
        refine card_le_mul_card_image_of_maps_to (f := Prod.snd) ?_ _ ?_
        · intro x hx
          simp only [T, S, mem_filter, mem_univ, true_and] at hx ⊢
          rw [hx.1, hx.2]
        · intro p _
          calc #{x ∈ T | x.2 = p} ≤ #{c : (ZMod q)ˣ | (c : ZMod q) ^ 3 = p.1 * (t - p.1)} := by
                refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
                · intro x hx
                  simp only [T, coe_filter, mem_filter, mem_univ, true_and,
                    Set.mem_setOf_eq] at hx ⊢
                  rw [← hx.2, hx.1.1]
                · intro x hx x' hx' h
                  simp only [T, coe_filter, mem_filter, mem_univ, true_and,
                    Set.mem_setOf_eq] at hx hx'
                  exact Prod.ext h (hx.2.trans hx'.2.symm)
            _ ≤ 3 ^ #q.primeFactors := card_cube_roots_le q _
    _ ≤ 3 ^ #q.primeFactors * (2 * (#q.divisors * q)) :=
        Nat.mul_le_mul_left _ (card_pairs_le t)

/-! ## Reduction from level `n` to level `q ∣ n` -/

section Reduction

variable {n q : ℕ} [NeZero n] [NeZero q] (hqn : q ∣ n)

lemma fiber_card_eq (c : (ZMod q)ˣ) :
    #{u : (ZMod n)ˣ | ZMod.unitsMap hqn u = c} = #{u : (ZMod n)ˣ | ZMod.unitsMap hqn u = 1} :=
  MonoidHom.card_fiber_eq_of_mem_range _ (ZMod.unitsMap_surjective hqn c)
    (ZMod.unitsMap_surjective hqn 1)

lemma sum_unitsMap (F : (ZMod q)ˣ → ℕ) :
    ∑ u : (ZMod n)ˣ, F (ZMod.unitsMap hqn u) =
      #{u : (ZMod n)ˣ | ZMod.unitsMap hqn u = 1} * ∑ c : (ZMod q)ˣ, F c := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := ZMod.unitsMap hqn) (t := univ)
    (fun _ _ => mem_univ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_congr rfl (fun u hu => by rw [(mem_filter.mp hu).2]), sum_const, smul_eq_mul,
    fiber_card_eq hqn c]

lemma kernel_mul_totient :
    #{u : (ZMod n)ˣ | ZMod.unitsMap hqn u = 1} * q.totient = n.totient := by
  have := sum_unitsMap hqn (fun _ => 1)
  simp only [sum_const, card_univ, smul_eq_mul, mul_one, ZMod.card_units_eq_totient] at this
  rw [← this]

lemma kernel_le : #{u : (ZMod n)ˣ | ZMod.unitsMap hqn u = 1} ≤ n / q := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  calc #{u : (ZMod n)ˣ | ZMod.unitsMap hqn u = 1} ≤ #(range (n / q)) := by
        refine Finset.card_le_card_of_injOn (fun u => (u : ZMod n).val / q) ?_ ?_
        · intro u _
          simp only [coe_range, Set.mem_Iio]
          rw [Nat.div_lt_iff_lt_mul hq0, Nat.div_mul_cancel hqn]
          exact ZMod.val_lt _
        · intro u hu u' hu' h
          simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hu hu' h
          have hmod : ∀ v : (ZMod n)ˣ, ZMod.unitsMap hqn v = 1 → (v : ZMod n).val % q = 1 % q := by
            intro v hv
            have := congrArg Units.val hv
            rw [ZMod.unitsMap_val, ZMod.cast_eq_val, Units.val_one] at this
            rw [← ZMod.natCast_eq_natCast_iff', this, Nat.cast_one]
          apply Units.ext
          apply ZMod.val_injective
          rw [← Nat.div_add_mod ((u : ZMod n).val) q, ← Nat.div_add_mod ((u' : ZMod n).val) q, h,
            hmod u hu, hmod u' hu']
    _ = n / q := card_range _

end Reduction

/-! ## The second moment at level `n` -/

/-- The Liouville function `λ(m) = (−1)^{Ω(m)}`. -/
def liouv (m : ℕ) : ℤ := (-1) ^ ArithmeticFunction.cardFactors m

lemma liouv_sq (m : ℕ) : liouv m ^ 2 = 1 := by
  unfold liouv; rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

/-- `a(b) = a_{t² − 4b³}(n) = Σ_{q ∣ n} λ(n/q) N_q(t² − 4b³)`, `b` lifted to `0 ≤ b < n`. -/
def aCoef (n : ℕ) (t : ℤ) (b : ZMod n) : ℤ :=
  ∑ q ∈ n.divisors, liouv (n / q) * (Nq q (t ^ 2 - 4 * ((b.val : ℕ) : ℤ) ^ 3) : ℤ)

lemma Nq_eq_hc {n q : ℕ} [NeZero n] [NeZero q] (hqn : q ∣ n) (t : ℤ) (u : (ZMod n)ˣ) :
    Nq q (t ^ 2 - 4 * (((u : ZMod n).val : ℕ) : ℤ) ^ 3) =
      hc (t : ZMod q) ((ZMod.unitsMap hqn u : ZMod q) ^ 3) := by
  rw [hyperbola, hc, ZMod.unitsMap_val, ZMod.cast_eq_val]
  push_cast
  rfl

/-- **Lemma 8, explicit form**: uniformly in `t`, `Σ_b a(b)² ≤ 2 · 3^{ω(n)} τ(n)³ n`. -/
theorem secondMoment_explicit (n : ℕ) [NeZero n] (t : ℤ) :
    ∑ u : (ZMod n)ˣ, aCoef n t u ^ 2 ≤
      2 * 3 ^ #n.primeFactors * (#n.divisors : ℤ) ^ 3 * n := by
  have hn0 : n ≠ 0 := NeZero.ne n
  -- Cauchy–Schwarz over the divisors
  have hCS : ∀ u : (ZMod n)ˣ, aCoef n t u ^ 2 ≤ (#n.divisors : ℤ) *
      ∑ q ∈ n.divisors, (Nq q (t ^ 2 - 4 * (((u : ZMod n).val : ℕ) : ℤ) ^ 3) : ℤ) ^ 2 := by
    intro u
    refine le_trans (sq_sum_le_card_mul_sum_sq) (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [mul_pow, liouv_sq, one_mul]
  -- each divisor
  have hq : ∀ q ∈ n.divisors, ∑ u : (ZMod n)ˣ,
      (Nq q (t ^ 2 - 4 * (((u : ZMod n).val : ℕ) : ℤ) ^ 3) : ℤ) ^ 2 ≤
        2 * 3 ^ #n.primeFactors * #n.divisors * n := by
    intro q hqd
    have hqn := Nat.dvd_of_mem_divisors hqd
    haveI : NeZero q := ⟨(Nat.pos_of_mem_divisors hqd).ne'⟩
    have e : ∑ u : (ZMod n)ˣ, (Nq q (t ^ 2 - 4 * (((u : ZMod n).val : ℕ) : ℤ) ^ 3) : ℤ) ^ 2 =
        ((#{u : (ZMod n)ˣ | ZMod.unitsMap hqn u = 1} * Qloc (t : ZMod q) : ℕ) : ℤ) := by
      rw [Qloc, ← sum_unitsMap hqn (fun c => hc (t : ZMod q) ((c : ZMod q) ^ 3) ^ 2)]
      push_cast
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Nq_eq_hc hqn]
    rw [e]
    have h1 := kernel_le hqn
    have h2 := Qloc_le q (t : ZMod q)
    have h3 : #q.primeFactors ≤ #n.primeFactors :=
      Finset.card_le_card (Nat.primeFactors_mono hqn hn0)
    have h4 : #q.divisors ≤ #n.divisors := Finset.card_le_card (Nat.divisors_subset_of_dvd hn0 hqn)
    have h5 : n / q * q = n := Nat.div_mul_cancel hqn
    have key : #{u : (ZMod n)ˣ | ZMod.unitsMap hqn u = 1} * Qloc (t : ZMod q) ≤
        2 * 3 ^ #n.primeFactors * #n.divisors * n :=
      calc _ ≤ (n / q) * (3 ^ #q.primeFactors * (2 * (#q.divisors * q))) := Nat.mul_le_mul h1 h2
        _ = 2 * 3 ^ #q.primeFactors * #q.divisors * (n / q * q) := by ring
        _ ≤ 2 * 3 ^ #n.primeFactors * #n.divisors * n := by
            rw [h5]
            gcongr
    exact_mod_cast key
  calc ∑ u : (ZMod n)ˣ, aCoef n t u ^ 2
      ≤ ∑ u : (ZMod n)ˣ, (#n.divisors : ℤ) *
          ∑ q ∈ n.divisors, (Nq q (t ^ 2 - 4 * (((u : ZMod n).val : ℕ) : ℤ) ^ 3) : ℤ) ^ 2 :=
        Finset.sum_le_sum fun u _ => hCS u
    _ = (#n.divisors : ℤ) * ∑ q ∈ n.divisors, ∑ u : (ZMod n)ˣ,
          (Nq q (t ^ 2 - 4 * (((u : ZMod n).val : ℕ) : ℤ) ^ 3) : ℤ) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (#n.divisors : ℤ) * ∑ _q ∈ n.divisors, (2 * 3 ^ #n.primeFactors * #n.divisors * n : ℤ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q hqd => by exact_mod_cast hq q hqd)
          (by positivity)
    _ = 2 * 3 ^ #n.primeFactors * (#n.divisors : ℤ) ^ 3 * n := by
        rw [sum_const, nsmul_eq_mul]; ring

/-- **Lemma 8** (the second moment): for every `ε > 0` there is `C` such that
`Σ_b a(b)² ≤ C n^{1+ε}` for every `n ≥ 1` and every `t ∈ ℤ`. -/
theorem secondMoment (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] (t : ℤ),
      (∑ u : (ZMod n)ˣ, aCoef n t u ^ 2 : ℝ) ≤ C * (n : ℝ) ^ (1 + ε) := by
  obtain ⟨C, hC, hb⟩ := factorization_prod_le (fun k => 3 * ((k : ℝ) + 1) ^ 3)
    (fun k => by positivity) 3 (by norm_num) 3 (fun k => le_rfl) ε hε
  refine ⟨2 * C, by positivity, fun n _ t => ?_⟩
  have hn0 : n ≠ 0 := NeZero.ne n
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hexp := secondMoment_explicit n t
  have hg : (3 : ℝ) ^ #n.primeFactors * (#n.divisors : ℝ) ^ 3 ≤ C * (n : ℝ) ^ ε := by
    have := hb n hn0
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow] at this
    rw [Nat.card_divisors hn0]
    push_cast
    exact this
  calc (∑ u : (ZMod n)ˣ, aCoef n t u ^ 2 : ℝ)
      ≤ 2 * 3 ^ #n.primeFactors * (#n.divisors : ℝ) ^ 3 * n := by exact_mod_cast hexp
    _ = 2 * ((3 : ℝ) ^ #n.primeFactors * (#n.divisors : ℝ) ^ 3) * n := by ring
    _ ≤ 2 * (C * (n : ℝ) ^ ε) * n := by gcongr
    _ = 2 * C * (n : ℝ) ^ (1 + ε) := by
        rw [Real.rpow_add hnpos, Real.rpow_one]; ring

/-! ## The character expansion -/

section Characters

variable (n : ℕ) [NeZero n] (t : ℤ)

/-- `â(χ) = φ(n)⁻¹ Σ_b a(b) χ(b)⁻¹`-weighted: `φ(n)⁻¹ Σ_b a(b) χ(b⁻¹)`. -/
noncomputable def ahat (χ : DirichletCharacter ℂ n) : ℂ :=
  (n.totient : ℂ)⁻¹ * ∑ u : (ZMod n)ˣ, (aCoef n t u : ℂ) * χ ((u : ZMod n)⁻¹)

lemma totient_ne_zero : (n.totient : ℂ) ≠ 0 := by
  exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))).ne'

lemma sum_char_units (u v : (ZMod n)ˣ) :
    ∑ χ : DirichletCharacter ℂ n, χ ((u : ZMod n)⁻¹) * χ v = if u = v then (n.totient : ℂ) else 0 := by
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit]
  simp only [Units.val_inj]

/-- **Fourier inversion**: `a(b) = Σ_χ â(χ) χ(b)` for every unit `b`. -/
theorem ahat_inversion (v : (ZMod n)ˣ) :
    (aCoef n t v : ℂ) = ∑ χ : DirichletCharacter ℂ n, ahat n t χ * χ v := by
  unfold ahat
  simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_char_units]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, if_true]
  field_simp [totient_ne_zero n]

lemma conj_char_inv (χ : DirichletCharacter ℂ n) (u : (ZMod n)ˣ) :
    (starRingEnd ℂ) (χ ((u : ZMod n)⁻¹)) = χ u := by
  rw [ZMod.inv_coe_unit]
  have h1 : (starRingEnd ℂ) (χ ((u⁻¹ : (ZMod n)ˣ) : ZMod n)) * χ ((u⁻¹ : (ZMod n)ˣ) : ZMod n) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, DirichletCharacter.unit_norm_eq_one]
    simp
  have h2 : χ (u : ZMod n) * χ ((u⁻¹ : (ZMod n)ˣ) : ZMod n) = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have hne : χ ((u⁻¹ : (ZMod n)ˣ) : ZMod n) ≠ 0 := by
    intro h; rw [h, mul_zero] at h2; exact zero_ne_one h2
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

/-- **Plancherel**: `Σ_χ |â(χ)|² = φ(n)⁻¹ Σ_b a(b)²`. -/
theorem ahat_plancherel :
    ∑ χ : DirichletCharacter ℂ n, ‖ahat n t χ‖ ^ 2 =
      (n.totient : ℝ)⁻¹ * ∑ u : (ZMod n)ˣ, (aCoef n t u : ℝ) ^ 2 := by
  have hφ := totient_ne_zero n
  have key : ∑ χ : DirichletCharacter ℂ n, ahat n t χ * (starRingEnd ℂ) (ahat n t χ) =
      (n.totient : ℂ)⁻¹ * ∑ u : (ZMod n)ˣ, (aCoef n t u : ℂ) ^ 2 := by
    have hc : ∀ χ : DirichletCharacter ℂ n, (starRingEnd ℂ) (ahat n t χ) =
        (n.totient : ℂ)⁻¹ * ∑ v : (ZMod n)ˣ, (aCoef n t v : ℂ) * χ v := by
      intro χ
      unfold ahat
      rw [map_mul, map_inv₀, map_natCast, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [map_mul, map_intCast, conj_char_inv]
    simp_rw [hc]
    unfold ahat
    have hprod : ∀ χ : DirichletCharacter ℂ n,
        (n.totient : ℂ)⁻¹ * (∑ u : (ZMod n)ˣ, (aCoef n t u : ℂ) * χ ((u : ZMod n)⁻¹)) *
          ((n.totient : ℂ)⁻¹ * ∑ v : (ZMod n)ˣ, (aCoef n t v : ℂ) * χ v) =
        (n.totient : ℂ)⁻¹ ^ 2 * ∑ u : (ZMod n)ˣ, ∑ v : (ZMod n)ˣ,
          (aCoef n t u : ℂ) * (aCoef n t v : ℂ) * (χ ((u : ZMod n)⁻¹) * χ v) := by
      intro χ
      calc _ = (n.totient : ℂ)⁻¹ ^ 2 * ((∑ u : (ZMod n)ˣ, (aCoef n t u : ℂ) * χ ((u : ZMod n)⁻¹)) *
            ∑ v : (ZMod n)ˣ, (aCoef n t v : ℂ) * χ v) := by ring
        _ = _ := by
          rw [Finset.sum_mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          ring
    have hswap : ∑ χ : DirichletCharacter ℂ n, ∑ u : (ZMod n)ˣ, ∑ v : (ZMod n)ˣ,
        (aCoef n t u : ℂ) * (aCoef n t v : ℂ) * (χ ((u : ZMod n)⁻¹) * χ v) =
        ∑ u : (ZMod n)ˣ, (aCoef n t u : ℂ) ^ 2 * n.totient := by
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

lemma card_characters : (Fintype.card (DirichletCharacter ℂ n) : ℝ) = n.totient := by
  rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]

/-- `Σ_χ |â(χ)| ≤ (Σ_b a(b)²)^{1/2}`, by Cauchy–Schwarz and Plancherel. -/
theorem sum_norm_ahat_le_sqrt :
    ∑ χ : DirichletCharacter ℂ n, ‖ahat n t χ‖ ≤
      Real.sqrt (∑ u : (ZMod n)ˣ, (aCoef n t u : ℝ) ^ 2) := by
  have hφ : (0 : ℝ) < n.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [Real.le_sqrt (by positivity) (by positivity)]
  calc (∑ χ : DirichletCharacter ℂ n, ‖ahat n t χ‖) ^ 2
      ≤ #(univ : Finset (DirichletCharacter ℂ n)) * ∑ χ : DirichletCharacter ℂ n, ‖ahat n t χ‖ ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ = ∑ u : (ZMod n)ˣ, (aCoef n t u : ℝ) ^ 2 := by
        rw [card_univ, card_characters, ahat_plancherel, ← mul_assoc, mul_inv_cancel₀ hφ.ne',
          one_mul]

/-- **Lemma 8, second part**: `Σ_χ |â(χ)| ≪_ε n^{1/2+ε}`, uniformly in `t`. -/
theorem sum_norm_ahat (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] (t : ℤ),
      ∑ χ : DirichletCharacter ℂ n, ‖ahat n t χ‖ ≤ C * (n : ℝ) ^ (1 / 2 + ε) := by
  obtain ⟨C, hC, hb⟩ := secondMoment (2 * ε) (by positivity)
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, fun n _ t => ?_⟩
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine le_trans (sum_norm_ahat_le_sqrt n t) ?_
  calc Real.sqrt (∑ u : (ZMod n)ˣ, (aCoef n t u : ℝ) ^ 2)
      ≤ Real.sqrt (C * (n : ℝ) ^ (1 + 2 * ε)) := Real.sqrt_le_sqrt (hb n t)
    _ = Real.sqrt C * (n : ℝ) ^ (1 / 2 + ε) := by
        rw [Real.sqrt_mul hC.le]
        congr 1
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn]
        congr 1; ring

/-- `δ_t(n) = Σ_{q ∣ n} λ(n/q) ν_t(q)` with `ν_t(q) = φ(q)⁻¹ Σ_{c unit} N_q(t² − 4c³)` (for `j = 3`,
in the hyperbola form `cnt` of `Local.lean`). -/
noncomputable def δn : ℂ :=
  ∑ q ∈ n.divisors, if h : q = 0 then 0 else
    haveI : NeZero q := ⟨h⟩
    (liouv (n / q) : ℂ) * ((cnt (q := q) 3 (t : ZMod q) : ℂ) / (q.totient : ℂ))

/-- **`â(χ₀) = δ_t(n)`**: the mean of `a` over the units is `δ_t(n)`. -/
theorem ahat_one : ahat n t 1 = δn n t := by
  unfold ahat δn aCoef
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
  have e : ∑ u : (ZMod n)ˣ, (Nq q (t ^ 2 - 4 * (((u : ZMod n).val : ℕ) : ℤ) ^ 3) : ℂ) =
      ((#{u : (ZMod n)ˣ | ZMod.unitsMap hqn u = 1} * cnt (q := q) 3 (t : ZMod q) : ℕ) : ℂ) := by
    rw [cnt, ← sum_unitsMap hqn (fun c => #{α : ZMod q | α * ((t : ZMod q) - α) = (c : ZMod q) ^ 3})]
    push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Nq_eq_hc hqn]; rfl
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

end CubeMurmurations
