import PrimeCubeMurmurations.WeightSum
import PrimeCubeMurmurations.AveragedSeries

/-!
# Proposition 7 (per-prime identity), from the trace formula

The statistic is built from abstract data:
* `Tr k n = Σ_{f ∈ H_k} λ_f(n)` (normalized traces of Hecke operators on `S_k(SL₂(ℤ))`),
* `Hc n = H(n)` (Hurwitz class numbers), `Lv Δ = L(1, Δ)` (Zagier's `L`-value),
* `dimS k = dim S_k(SL₂(ℤ))`,
subject to the hypotheses
* `TraceFormulaP3`: Lemma 6 (the Eichler–Selberg trace formula at `n = p³`),
* `ClassNumberFormula`: `H(|Δ|) = π⁻¹ √|Δ| L(1, Δ)` ([Sq, Lemma 3(2)]),
* `LvPolyBound`: `|L(1, Δ)| ≤ C |Δ|` (true in the much stronger form `≪ |Δ|^ε`),
* `DimFormula`: `dim S_k = ⌊k/12⌋ − [k ≡ 2 (mod 12)]` for even `k ≥ 4`.
None of these is an axiom: each is a `Prop` passed as an argument.

With `h(k) = H₀((k − K)/σ)`, `D_K = Σ_k h(k) dim S_k` and
`V₃(p) = √N Σ_k h(k) i^k Tr_k(p³) / D_K`, `√N = (K − 1)/4π`:
* `DK_asymp`: `D_K = σ Ĥ₀(0)(K − 7)/24 + O(K σ^{1−k})` for every `k ≥ 2`;
* `prop7`: `V₃(p) = (2ζ(2) Ĥ₀(0))⁻¹ ((K−1)/(K−7)) Σ_t L(1, t²−4p³) cos((K−1)φ_t) Ĥ₀(σφ_t) + O_A(K^{−A})`
  uniformly in primes `p` with `p^{3/2} ≤ c K`.
-/

open scoped ContDiff
open Finset MeasureTheory

namespace CubeMurmurations

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! ## The data and the hypotheses -/

/-- The integers `t` with `t² < 4p³`. -/
def tset (p : ℕ) : Finset ℤ :=
  (Finset.Icc (-(2 * (p : ℤ) ^ 2)) (2 * (p : ℤ) ^ 2)).filter (fun t => t ^ 2 < 4 * (p : ℤ) ^ 3)

/-- `p^{3/2}`. -/
noncomputable def P32 (p : ℕ) : ℝ := Real.sqrt ((p : ℝ) ^ 3)

/-- **Hypothesis**: Lemma 6, the trace formula for `T_{p³}`. -/
def TraceFormulaP3 (Tr : ℕ → ℕ → ℝ) (Hc : ℕ → ℝ) : Prop :=
  ∀ k p : ℕ, Even k → 4 ≤ k → p.Prime →
    Tr k (p ^ 3) = -(1 / (2 * P32 p)) * ∑ t ∈ tset p, Hc ((4 * (p : ℤ) ^ 3 - t ^ 2).toNat) *
        (Polynomial.Chebyshev.U ℝ ((k : ℤ) - 2)).eval ((t : ℝ) / (2 * P32 p)) -
      (p : ℝ) ^ (-(3 * ((k : ℝ) - 1) / 2)) - (p : ℝ) ^ (-(((k : ℝ) - 1) / 2))

/-- **Hypothesis**: the class-number formula `H(|Δ|) = π⁻¹ √|Δ| L(1, Δ)`. -/
def ClassNumberFormula (Hc : ℕ → ℝ) (Lv : ℤ → ℝ) : Prop :=
  ∀ Δ : ℤ, Δ < 0 → (Δ % 4 = 0 ∨ Δ % 4 = 1) →
    Hc ((-Δ).toNat) = Real.sqrt (-(Δ : ℝ)) / Real.pi * Lv Δ

/-- **Hypothesis**: a polynomial bound for `L(1, Δ)`. -/
def LvPolyBound (Lv : ℤ → ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ Δ : ℤ, Δ < 0 → |Lv Δ| ≤ C * |(Δ : ℝ)|

/-- **Hypothesis**: the dimension formula for `S_k(SL₂(ℤ))`, `k ≥ 4` even. -/
def DimFormula (dimS : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, Even k → 4 ≤ k → dimS k = ((k / 12 : ℕ) : ℝ) - (if k % 12 = 2 then 1 else 0)

/-! ## The statistic -/

section Statistic

variable (H0 : ℝ → ℝ) (K : ℕ) (σ : ℝ)

/-- The weight at `k = 2j`. -/
noncomputable def wt (j : ℤ) : ℝ := H0 ((2 * (j : ℝ) - K) / σ)

/-- `D_K = Σ_{k even} h(k) dim S_k`. -/
noncomputable def DK (dimS : ℕ → ℝ) : ℝ := ∑' j : ℤ, wt H0 K σ j * dimS (2 * j).toNat

/-- `Σ_{k even} h(k) i^k Tr_k(p³)`. -/
noncomputable def Num (Tr : ℕ → ℕ → ℝ) (p : ℕ) : ℝ :=
  ∑' j : ℤ, wt H0 K σ j * (-1 : ℝ) ^ j * Tr (2 * j).toNat (p ^ 3)

/-- `V₃(p) = √N Σ_k h(k) i^k Tr_k(p³)/D_K` with `√N = (K − 1)/4π`. -/
noncomputable def V3 (dimS : ℕ → ℝ) (Tr : ℕ → ℕ → ℝ) (p : ℕ) : ℝ :=
  ((K : ℝ) - 1) / (4 * Real.pi) * Num H0 K σ Tr p / DK H0 K σ dimS

/-- `φ_t = arcsin(t/2p^{3/2})`. -/
noncomputable def phit (p : ℕ) (t : ℤ) : ℝ := Real.arcsin ((t : ℝ) / (2 * P32 p))

/-- `Σ_{|t| < 2p^{3/2}} L(1, t² − 4p³) cos((K − 1)φ_t) Ĥ₀(σφ_t)`. -/
noncomputable def Ssum (Lv : ℤ → ℝ) (p : ℕ) : ℝ :=
  ∑ t ∈ tset p, Lv (t ^ 2 - 4 * (p : ℤ) ^ 3) * Real.cos (((K : ℝ) - 1) * phit p t) *
    Hr H0 (σ * phit p t)

end Statistic

/-! ## The dimension formula on residue classes -/

/-- `ρ(2s) = dim S_{12m+2s} − ((12m+2s−1)/12 − 1/2)`. -/
noncomputable def rho6 (s : ℕ) : ℝ := (7 - 2 * (s : ℝ)) / 12 - (if s = 1 then 1 else 0)

lemma sum_rho6 : ∑ s ∈ range 6, rho6 s = 0 := by
  simp [rho6, Finset.sum_range_succ]; norm_num

lemma sum_abs_rho6 : ∑ s ∈ range 6, |rho6 s| ≤ 2 := by
  simp [rho6, Finset.sum_range_succ]; norm_num [abs_of_pos, abs_of_neg]

lemma dim_eq (dimS : ℕ → ℝ) (hdim : DimFormula dimS) (m : ℕ) (hm : 2 ≤ m) :
    dimS (2 * m) = ((2 * m : ℕ) - 1 : ℝ) / 12 - 1 / 2 + rho6 (m % 6) := by
  rw [hdim (2 * m) (even_two_mul m) (by omega)]
  have h1 : 2 * m / 12 = m / 6 := by omega
  have h2 : (2 * m % 12 = 2) ↔ (m % 6 = 1) := by omega
  have hm6 := Nat.div_add_mod m 6
  have hs : m % 6 < 6 := Nat.mod_lt _ (by norm_num)
  rw [h1]
  unfold rho6
  have hcast : ((2 * m : ℕ) : ℝ) = 12 * ((m / 6 : ℕ) : ℝ) + 2 * ((m % 6 : ℕ) : ℝ) := by
    have e : (m : ℝ) = 6 * ((m / 6 : ℕ) : ℝ) + ((m % 6 : ℕ) : ℝ) := by exact_mod_cast hm6.symm
    push_cast; linarith
  rw [hcast]
  by_cases h : m % 6 = 1
  · rw [if_pos (h2.mpr h), if_pos h, h]; push_cast; ring
  · rw [if_neg (fun h' => h (h2.mp h')), if_neg h]; ring

/-! ## `D_K` -/

section DKsec

variable {H0 : ℝ → ℝ} (hG : IsBump H0) (heven : ∀ v, H0 (-v) = H0 v)
  (K : ℕ) (σ : ℝ) (hσ1 : 1 ≤ σ) (hσK : σ ≤ K / 2) (hK : 8 ≤ K)
include hG hσ1 hσK hK

lemma wt_support (j : ℤ) (hj : wt H0 K σ j ≠ 0) : 2 ≤ j ∧ j ≤ K := by
  have h := hG.2 _ hj
  have hσ0 : 0 < σ := by linarith
  rw [abs_le, le_div_iff₀ hσ0, div_le_iff₀ hσ0] at h
  have hK8 : (8 : ℝ) ≤ K := by exact_mod_cast hK
  constructor
  · have : (4 : ℝ) ≤ 2 * j := by linarith
    have : (2 : ℝ) ≤ j := by linarith
    exact_mod_cast this
  · have : (2 * (j : ℝ)) ≤ 2 * K := by linarith
    have : (j : ℝ) ≤ K := by linarith
    exact_mod_cast this

lemma summable_wt_mul (F : ℤ → ℝ) : Summable (fun j : ℤ => wt H0 K σ j * F j) :=
  summable_of_ne_finset_zero (s := Finset.Icc 2 (K : ℤ)) (fun j hj => by
    by_contra h
    have h' : wt H0 K σ j ≠ 0 := fun h0 => h (by rw [h0, zero_mul])
    exact hj (Finset.mem_Icc.mpr (wt_support hG K σ hσ1 hσK hK j h')))

variable (k : ℕ) (hk : 2 ≤ k)
include hk heven

/-- **`D_K`** ([Sq, Lemma 2] at prime cubes): `D_K = σ Ĥ₀(0)(K − 7)/24 + O(K σ^{1−k})`. -/
theorem DK_asymp (dimS : ℕ → ℝ) (hdim : DimFormula dimS) :
    |DK H0 K σ dimS - σ * ((K : ℝ) - 7) / 24 * ∫ v, H0 v| ≤
      σ / 12 * (6 * (σ / 2) * SG (isBump_mul_id hG) k * 4 ^ k / σ ^ k) +
        (K : ℝ) / 12 * (6 * (σ / 2) * SG hG k * 4 ^ k / σ ^ k) +
        2 * (6 * (σ / 12) * SG hG k * 24 ^ k / σ ^ k) := by
  have hσ0 : 0 < σ := by linarith
  set G1 : ℝ → ℝ := fun v => v * H0 v
  have hG1 : IsBump G1 := isBump_mul_id hG
  have hodd : ∀ v, G1 (-v) = -G1 v := fun v => by simp only [G1, heven]; ring
  have hI1 : ∫ v, G1 v = 0 := by
    have := Gh_zero_of_odd hG1 hodd
    rw [Gh_zero_eq hG1] at this
    exact_mod_cast this
  -- the three pieces
  set ρ : ℤ → ℝ := fun j => rho6 ((j : ZMod 6).val)
  have hsplit : ∀ j : ℤ, wt H0 K σ j * dimS (2 * j).toNat =
      σ / 12 * G1 ((2 * (j : ℝ) - K) / σ) + ((K : ℝ) - 7) / 12 * wt H0 K σ j +
        wt H0 K σ j * ρ j := by
    intro j
    by_cases h0 : wt H0 K σ j = 0
    · have : G1 ((2 * (j : ℝ) - K) / σ) = 0 := by simp only [G1]; rw [show H0 _ = wt H0 K σ j from rfl, h0, mul_zero]
      rw [h0, this]; ring
    obtain ⟨hj2, -⟩ := wt_support hG K σ hσ1 hσK hK j h0
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = m := ⟨j.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    have hm : 2 ≤ m := by exact_mod_cast hj2
    rw [show (2 * (m : ℤ)).toNat = 2 * m by omega, dim_eq dimS hdim m hm]
    have hρm : ρ (m : ℤ) = rho6 (m % 6) := by
      simp only [ρ]; rw [Int.cast_natCast, ZMod.val_natCast]
    rw [hρm]
    simp only [G1, wt, Int.cast_natCast]
    field_simp
    push_cast
    ring
  have hs1 : Summable (fun j : ℤ => σ / 12 * G1 ((2 * (j : ℝ) - K) / σ)) := by
    refine (summable_wt_mul hG K σ hσ1 hσK hK (fun j => σ / 12 * ((2 * (j : ℝ) - K) / σ))).congr
      (fun j => ?_)
    simp only [wt, G1]; ring
  have hs2 : Summable (fun j : ℤ => ((K : ℝ) - 7) / 12 * wt H0 K σ j) :=
    (summable_wt_mul hG K σ hσ1 hσK hK (fun _ => ((K : ℝ) - 7) / 12)).congr (fun j => by ring)
  have hs3 : Summable (fun j : ℤ => wt H0 K σ j * ρ j) := summable_wt_mul hG K σ hσ1 hσK hK ρ
  have hDK : DK H0 K σ dimS = ∑' j : ℤ, σ / 12 * G1 ((2 * (j : ℝ) - K) / σ) +
      ∑' j : ℤ, ((K : ℝ) - 7) / 12 * wt H0 K σ j + ∑' j : ℤ, wt H0 K σ j * ρ j := by
    rw [DK, tsum_congr hsplit, (hs1.add hs2).tsum_add hs3, hs1.tsum_add hs2]
  -- piece 1: the odd moment
  obtain ⟨-, h1⟩ := sum_AP_zero hG1 (K : ℤ) σ hσ0 k hk 2 (by norm_num) 0
  have e1 : ∀ n : ℤ, G1 (((2 : ℕ) * (n : ℝ) + ((0 : ℤ) : ℝ) - ((K : ℤ) : ℝ)) / σ) =
      G1 ((2 * (n : ℝ) - K) / σ) := fun n => by congr 1; push_cast; ring
  simp_rw [e1, hI1, mul_zero, sub_zero] at h1
  -- piece 2: the mass
  obtain ⟨-, h2⟩ := sum_AP_zero hG (K : ℤ) σ hσ0 k hk 2 (by norm_num) 0
  have e2 : ∀ n : ℤ, H0 (((2 : ℕ) * (n : ℝ) + ((0 : ℤ) : ℝ) - ((K : ℤ) : ℝ)) / σ) =
      wt H0 K σ n := fun n => by simp only [wt]; congr 1; push_cast; ring
  simp_rw [e2] at h2
  -- piece 3: the residue classes
  have hres : ∀ r : ZMod 6, |∑' m : ℤ, wt H0 K σ ((r.val : ℤ) + 6 * m) - σ / 12 * ∫ v, H0 v| ≤
      6 * (σ / 12) * SG hG k * 24 ^ k / σ ^ k := by
    intro r
    obtain ⟨-, h3⟩ := sum_AP_zero hG (K : ℤ) σ hσ0 k hk 12 (by norm_num) (2 * r.val)
    have e3 : ∀ m : ℤ, H0 (((12 : ℕ) * (m : ℝ) + ((2 * (r.val : ℤ) : ℤ) : ℝ) - ((K : ℤ) : ℝ)) / σ) =
        wt H0 K σ ((r.val : ℤ) + 6 * m) := fun m => by simp only [wt]; congr 1; push_cast; ring
    simp_rw [e3] at h3
    simpa [show (2 * (12 : ℝ)) = 24 by norm_num] using h3
  have hρsum : ∑' j : ℤ, wt H0 K σ j * ρ j =
      ∑ r : ZMod 6, rho6 r.val * ∑' m : ℤ, wt H0 K σ ((r.val : ℤ) + 6 * m) := by
    rw [← (resEquiv 6).tsum_eq]
    have hsp : Summable (fun p : ZMod 6 × ℤ => wt H0 K σ (resEquiv 6 p) * ρ (resEquiv 6 p)) :=
      (resEquiv 6).summable_iff.mpr hs3
    rw [hsp.tsum_prod, tsum_fintype]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← tsum_mul_left]
    congr 1; funext m
    simp only [resEquiv, Equiv.coe_fn_mk, ρ]
    have : (((r.val : ℤ) + (6 : ℕ) * m : ℤ) : ZMod 6) = r := by
      have h6 : (6 : ZMod 6) = 0 := by decide
      push_cast; rw [h6, zero_mul, add_zero, ZMod.natCast_zmod_val]
    rw [this]; push_cast; ring
  have hρ0 : ∑ r : ZMod 6, rho6 r.val = 0 := by
    have := (Fin.sum_univ_eq_sum_range (fun s => rho6 s) 6).trans sum_rho6
    exact this
  have hρabs : ∑ r : ZMod 6, |rho6 r.val| ≤ 2 := by
    have := sum_abs_rho6
    rwa [← Fin.sum_univ_eq_sum_range (fun s => |rho6 s|) 6] at this
  have h3 : |∑' j : ℤ, wt H0 K σ j * ρ j| ≤ 2 * (6 * (σ / 12) * SG hG k * 24 ^ k / σ ^ k) := by
    rw [hρsum]
    have : ∑ r : ZMod 6, rho6 r.val * ∑' m : ℤ, wt H0 K σ ((r.val : ℤ) + 6 * m) =
        ∑ r : ZMod 6, rho6 r.val * (∑' m : ℤ, wt H0 K σ ((r.val : ℤ) + 6 * m) -
          σ / 12 * ∫ v, H0 v) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hρ0, zero_mul, sub_zero]
    rw [this]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ r : ZMod 6, |rho6 r.val * (∑' m : ℤ, wt H0 K σ ((r.val : ℤ) + 6 * m) -
          σ / 12 * ∫ v, H0 v)|
        ≤ ∑ r : ZMod 6, |rho6 r.val| * (6 * (σ / 12) * SG hG k * 24 ^ k / σ ^ k) :=
          Finset.sum_le_sum fun r _ => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hres r) (abs_nonneg _)
      _ = (∑ r : ZMod 6, |rho6 r.val|) * (6 * (σ / 12) * SG hG k * 24 ^ k / σ ^ k) := by
          rw [Finset.sum_mul]
      _ ≤ 2 * (6 * (σ / 12) * SG hG k * 24 ^ k / σ ^ k) := by
          apply mul_le_mul_of_nonneg_right hρabs
          have := SG_nonneg hG k; positivity
  -- assemble
  rw [hDK, tsum_mul_left, tsum_mul_left]
  have hK7 : |(K : ℝ) - 7| ≤ K := by
    have : (8 : ℝ) ≤ K := by exact_mod_cast hK
    rw [abs_of_nonneg (by linarith)]; linarith
  have key : σ / 12 * ∑' j : ℤ, G1 ((2 * (j : ℝ) - K) / σ) +
      ((K : ℝ) - 7) / 12 * ∑' j : ℤ, wt H0 K σ j + ∑' j : ℤ, wt H0 K σ j * ρ j -
        σ * ((K : ℝ) - 7) / 24 * ∫ v, H0 v =
      σ / 12 * ∑' j : ℤ, G1 ((2 * (j : ℝ) - K) / σ) +
        ((K : ℝ) - 7) / 12 * (∑' j : ℤ, wt H0 K σ j - σ / 2 * ∫ v, H0 v) +
        ∑' j : ℤ, wt H0 K σ j * ρ j := by ring
  rw [key]
  have hS1 := SG_nonneg hG1 k
  have hS := SG_nonneg hG k
  have h2' : |∑' j : ℤ, wt H0 K σ j - σ / 2 * ∫ v, H0 v| ≤
      6 * (σ / 2) * SG hG k * 4 ^ k / σ ^ k := by
    simpa [show (2 * (2 : ℝ)) = 4 by norm_num] using h2
  have h1' : |∑' j : ℤ, G1 ((2 * (j : ℝ) - K) / σ)| ≤
      6 * (σ / 2) * SG hG1 k * 4 ^ k / σ ^ k := by
    simpa [show (2 * (2 : ℝ)) = 4 by norm_num] using h1
  have hA : |σ / 12 * ∑' j : ℤ, G1 ((2 * (j : ℝ) - K) / σ)| ≤
      σ / 12 * (6 * (σ / 2) * SG hG1 k * 4 ^ k / σ ^ k) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < σ / 12)]
    exact mul_le_mul_of_nonneg_left h1' (by positivity)
  have hB : |((K : ℝ) - 7) / 12 * (∑' j : ℤ, wt H0 K σ j - σ / 2 * ∫ v, H0 v)| ≤
      (K : ℝ) / 12 * (6 * (σ / 2) * SG hG k * 4 ^ k / σ ^ k) := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
    exact mul_le_mul (div_le_div_of_nonneg_right hK7 (by norm_num)) h2' (abs_nonneg _)
      (by positivity)
  linarith [abs_add_three (σ / 12 * ∑' j : ℤ, G1 ((2 * (j : ℝ) - K) / σ))
    (((K : ℝ) - 7) / 12 * (∑' j : ℤ, wt H0 K σ j - σ / 2 * ∫ v, H0 v))
    (∑' j : ℤ, wt H0 K σ j * ρ j)]

end DKsec

/-! ## The numerator -/

/-- `(−1)^j U_{2j−2}(sin φ) cos φ = −cos((2j − 1)φ)`. -/
lemma chebyshev_U_identity (j : ℤ) (φ : ℝ) :
    (-1 : ℝ) ^ j * ((Polynomial.Chebyshev.U ℝ (2 * j - 2)).eval (Real.sin φ) * Real.cos φ) =
      -Real.cos ((2 * j - 1) * φ) := by
  have h := Polynomial.Chebyshev.U_real_cos (Real.pi / 2 - φ) (2 * j - 2)
  rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub] at h
  rw [h]
  have e : ((((2 * j - 2 : ℤ) : ℝ) + 1) * (Real.pi / 2 - φ)) =
      (j : ℝ) * Real.pi - ((2 * j - 1) * φ + Real.pi / 2) := by push_cast; ring
  rw [e, Real.sin_sub, Real.sin_int_mul_pi, Real.cos_int_mul_pi, Real.sin_add_pi_div_two]
  have h1 : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul]; norm_num
  linear_combination (-(Real.cos ((2 * j - 1) * φ))) * h1

lemma tset_mem {p : ℕ} {t : ℤ} (ht : t ∈ tset p) : t ^ 2 < 4 * (p : ℤ) ^ 3 := by
  simp only [tset, Finset.mem_filter] at ht; exact ht.2

lemma P32_sq (p : ℕ) : P32 p ^ 2 = (p : ℝ) ^ 3 := Real.sq_sqrt (by positivity)

lemma abs_y_lt {p : ℕ} (hp : p.Prime) {t : ℤ} (ht : t ∈ tset p) : |(t : ℝ) / (2 * P32 p)| < 1 := by
  have hP : 0 < P32 p := Real.sqrt_pos.mpr (by have := hp.pos; positivity)
  have h2P : 0 < 2 * P32 p := by linarith
  rw [abs_div, abs_of_pos h2P, div_lt_one h2P]
  have h := tset_mem ht
  have h' : (t : ℝ) ^ 2 < (2 * P32 p) ^ 2 := by
    rw [mul_pow, P32_sq]; exact_mod_cast (by linarith : t ^ 2 < 4 * (p : ℤ) ^ 3)
  exact abs_lt_of_sq_lt_sq h' h2P.le

lemma summable_abs_wt_mul {H0 : ℝ → ℝ} (hG : IsBump H0) (K : ℕ) (σ : ℝ) (hσ1 : 1 ≤ σ)
    (hσK : σ ≤ K / 2) (hK : 8 ≤ K) (F : ℤ → ℝ) :
    Summable (fun j : ℤ => |wt H0 K σ j| * F j) :=
  (summable_wt_mul hG K σ hσ1 hσK hK (fun j => SignType.sign (wt H0 K σ j) * F j)).congr
    (fun j => by rw [← mul_assoc, mul_comm (wt H0 K σ j), sign_mul_self])

lemma delta_mod4 (p : ℕ) (t : ℤ) :
    (t ^ 2 - 4 * (p : ℤ) ^ 3) % 4 = 0 ∨ (t ^ 2 - 4 * (p : ℤ) ^ 3) % 4 = 1 := by
  rcases Int.even_or_odd t with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left
    rw [show (m + m) ^ 2 - 4 * (p : ℤ) ^ 3 = 0 + 4 * (m ^ 2 - (p : ℤ) ^ 3) by ring,
      Int.add_mul_emod_self_left]; rfl
  · right
    rw [show (2 * m + 1) ^ 2 - 4 * (p : ℤ) ^ 3 = 1 + 4 * (m ^ 2 + m - (p : ℤ) ^ 3) by ring,
      Int.add_mul_emod_self_left]; rfl



section NumSec

variable {H0 : ℝ → ℝ} (hG : IsBump H0) (heven : ∀ v, H0 (-v) = H0 v)
  (K : ℕ) (σ : ℝ) (hσ1 : 1 ≤ σ) (hσK : σ ≤ K / 2) (hK : 8 ≤ K) (k : ℕ) (hk : 2 ≤ k)
include hG heven hσ1 hσK hK hk

/-- **The numerator**: `Num = Σ_t L(1, t² − 4p³) W_t/π − X`, so
`|Num − (σ/2π) S| ≤ π⁻¹ (Σ_t |L|) E_w + |X|` with the weight-sum error `E_w`. -/
theorem num_approx (Tr : ℕ → ℕ → ℝ) (Hc : ℕ → ℝ) (Lv : ℤ → ℝ)
    (hTF : TraceFormulaP3 Tr Hc) (hCN : ClassNumberFormula Hc Lv) (p : ℕ) (hp : p.Prime) :
    |Num H0 K σ Tr p - σ / (2 * Real.pi) * Ssum H0 K σ Lv p| ≤
      (∑ t ∈ tset p, |Lv (t ^ 2 - 4 * (p : ℤ) ^ 3)|) / Real.pi *
          (6 * (σ / 2) * SG hG k * 4 ^ k / σ ^ k) +
        ∑' j : ℤ, |wt H0 K σ j| * (2 * (2 : ℝ) ^ (-(((2 * j : ℝ)) - 1) / 2)) := by
  have hσ0 : 0 < σ := by linarith
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  set P := P32 p with hPdef
  have hP : 0 < P := Real.sqrt_pos.mpr (by positivity)
  -- per `t` data
  set y : ℤ → ℝ := fun t => (t : ℝ) / (2 * P)
  have hy : ∀ t ∈ tset p, |y t| < 1 := fun t ht => abs_y_lt hp ht
  have hsin : ∀ t ∈ tset p, Real.sin (phit p t) = y t := fun t ht => by
    have := hy t ht
    rw [abs_lt] at this
    exact Real.sin_arcsin (by linarith) (by linarith)
  have hcos : ∀ t ∈ tset p, Real.cos (phit p t) = Real.sqrt (1 - y t ^ 2) := fun t _ =>
    Real.cos_arcsin _
  have hcos0 : ∀ t ∈ tset p, 0 < Real.cos (phit p t) := fun t ht => by
    rw [hcos t ht]
    have := hy t ht
    exact Real.sqrt_pos.mpr (by nlinarith [abs_lt.mp this, sq_abs (y t)])
  have hHc : ∀ t ∈ tset p, Hc ((4 * (p : ℤ) ^ 3 - t ^ 2).toNat) =
      2 * P * Real.cos (phit p t) / Real.pi * Lv (t ^ 2 - 4 * (p : ℤ) ^ 3) := by
    intro t ht
    have hΔ : t ^ 2 - 4 * (p : ℤ) ^ 3 < 0 := by have := tset_mem ht; linarith
    have := hCN _ hΔ (delta_mod4 p t)
    rw [show -(t ^ 2 - 4 * (p : ℤ) ^ 3) = 4 * (p : ℤ) ^ 3 - t ^ 2 by ring] at this
    rw [this, hcos t ht]
    congr 2
    have e : -(((t ^ 2 - 4 * (p : ℤ) ^ 3 : ℤ)) : ℝ) = (2 * P) ^ 2 * (1 - y t ^ 2) := by
      simp only [y]
      rw [div_pow, mul_pow, P32_sq]
      push_cast
      field_simp
      ring
    rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  -- the weight sums
  set W : ℤ → ℝ := fun t => ∑' j : ℤ, wt H0 K σ j * Real.cos ((2 * j - 1) * phit p t)
  have hW : ∀ t ∈ tset p, |W t - σ / 2 * Real.cos (((K : ℝ) - 1) * phit p t) * Hr H0 (σ * phit p t)| ≤
      6 * (σ / 2) * SG hG k * 4 ^ k / σ ^ k := by
    intro t ht
    have hφ : |phit p t| ≤ Real.pi / 2 := abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _,
      Real.arcsin_le_pi_div_two _⟩
    have := (weight_sum_cos hG (K : ℤ) σ hσ0 k hk heven (phit p t) hφ).2
    simpa only [Int.cast_natCast, W, wt] using this
  -- the `U`-sums
  have hU : ∀ t ∈ tset p, ∑' j : ℤ, wt H0 K σ j * (-1 : ℝ) ^ j *
      (Polynomial.Chebyshev.U ℝ (2 * j - 2)).eval (y t) = -W t / Real.cos (phit p t) := by
    intro t ht
    have hc := (hcos0 t ht).ne'
    have hj : ∀ j : ℤ, wt H0 K σ j * (-1 : ℝ) ^ j * (Polynomial.Chebyshev.U ℝ (2 * j - 2)).eval (y t) =
        (wt H0 K σ j * Real.cos ((2 * j - 1) * phit p t)) * (-1 / Real.cos (phit p t)) := by
      intro j
      have := chebyshev_U_identity j (phit p t)
      rw [hsin t ht] at this
      field_simp
      linear_combination (wt H0 K σ j) * this
    rw [tsum_congr hj, tsum_mul_right]
    simp only [W]
    ring
  -- the trace formula, term by term
  set X : ℤ → ℝ := fun j => wt H0 K σ j * (-1 : ℝ) ^ j *
    ((p : ℝ) ^ (-(3 * ((2 * j : ℝ) - 1) / 2)) + (p : ℝ) ^ (-(((2 * j : ℝ) - 1) / 2)))
  have hterm : ∀ j : ℤ, wt H0 K σ j * (-1 : ℝ) ^ j * Tr (2 * j).toNat (p ^ 3) =
      ∑ t ∈ tset p, (-(1 / (2 * P)) * Hc ((4 * (p : ℤ) ^ 3 - t ^ 2).toNat)) *
        (wt H0 K σ j * (-1 : ℝ) ^ j * (Polynomial.Chebyshev.U ℝ (2 * j - 2)).eval (y t)) - X j := by
    intro j
    by_cases h0 : wt H0 K σ j = 0
    · simp [X, h0]
    obtain ⟨hj2, -⟩ := wt_support hG K σ hσ1 hσK hK j h0
    have hk2 : ((2 * j).toNat : ℤ) = 2 * j := Int.toNat_of_nonneg (by omega)
    have hev : Even (2 * j).toNat := ⟨j.toNat, by omega⟩
    rw [hTF _ p hev (by omega) hp, ← hPdef]
    have hkR : (((2 * j).toNat : ℕ) : ℝ) = 2 * j := by exact_mod_cast hk2
    have hkZ : (((2 * j).toNat : ℕ) : ℤ) - 2 = 2 * j - 2 := by rw [hk2]
    rw [hkR, hkZ]
    simp only [X, y]
    have e : ∑ t ∈ tset p, (-(1 / (2 * P)) * Hc ((4 * (p : ℤ) ^ 3 - t ^ 2).toNat)) *
        (wt H0 K σ j * (-1 : ℝ) ^ j * (Polynomial.Chebyshev.U ℝ (2 * j - 2)).eval ((t : ℝ) / (2 * P))) =
        wt H0 K σ j * (-1 : ℝ) ^ j * (-(1 / (2 * P)) * ∑ t ∈ tset p,
          Hc ((4 * (p : ℤ) ^ 3 - t ^ 2).toNat) *
            (Polynomial.Chebyshev.U ℝ (2 * j - 2)).eval ((t : ℝ) / (2 * P))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [e]; ring
  have hsT : ∀ t ∈ tset p, Summable (fun j : ℤ => (-(1 / (2 * P)) * Hc ((4 * (p : ℤ) ^ 3 - t ^ 2).toNat)) *
      (wt H0 K σ j * (-1 : ℝ) ^ j * (Polynomial.Chebyshev.U ℝ (2 * j - 2)).eval (y t))) := fun t _ =>
    (summable_wt_mul hG K σ hσ1 hσK hK (fun j => (-(1 / (2 * P)) *
      Hc ((4 * (p : ℤ) ^ 3 - t ^ 2).toNat)) *
        ((-1 : ℝ) ^ j * (Polynomial.Chebyshev.U ℝ (2 * j - 2)).eval (y t)))).congr
      (fun j => by ring)
  have hsX : Summable X := (summable_wt_mul hG K σ hσ1 hσK hK (fun j => (-1 : ℝ) ^ j *
    ((p : ℝ) ^ (-(3 * ((2 * j : ℝ) - 1) / 2)) + (p : ℝ) ^ (-(((2 * j : ℝ) - 1) / 2))))).congr
    (fun j => by simp only [X]; ring)
  have hNum : Num H0 K σ Tr p = ∑ t ∈ tset p, Lv (t ^ 2 - 4 * (p : ℤ) ^ 3) * W t / Real.pi -
      ∑' j, X j := by
    rw [Num, tsum_congr hterm, (summable_sum hsT).tsum_sub hsX, Summable.tsum_finsetSum hsT]
    congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [tsum_mul_left, hU t ht, hHc t ht]
    have hc := (hcos0 t ht).ne'
    field_simp
  rw [hNum]
  have hsplit : ∑ t ∈ tset p, Lv (t ^ 2 - 4 * (p : ℤ) ^ 3) * W t / Real.pi - ∑' j, X j -
      σ / (2 * Real.pi) * Ssum H0 K σ Lv p =
      ∑ t ∈ tset p, Lv (t ^ 2 - 4 * (p : ℤ) ^ 3) / Real.pi *
        (W t - σ / 2 * Real.cos (((K : ℝ) - 1) * phit p t) * Hr H0 (σ * phit p t)) - ∑' j, X j := by
    rw [Ssum, Finset.mul_sum, sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    field_simp
  rw [hsplit]
  have hA : |∑ t ∈ tset p, Lv (t ^ 2 - 4 * (p : ℤ) ^ 3) / Real.pi *
      (W t - σ / 2 * Real.cos (((K : ℝ) - 1) * phit p t) * Hr H0 (σ * phit p t))| ≤
      (∑ t ∈ tset p, |Lv (t ^ 2 - 4 * (p : ℤ) ^ 3)|) / Real.pi *
        (6 * (σ / 2) * SG hG k * 4 ^ k / σ ^ k) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_le_sum fun t ht => ?_
    rw [abs_mul, abs_div, abs_of_pos Real.pi_pos]
    exact mul_le_mul_of_nonneg_left (hW t ht) (by positivity)
  have hB : |∑' j, X j| ≤ ∑' j : ℤ, |wt H0 K σ j| * (2 * (2 : ℝ) ^ (-(((2 * j : ℝ)) - 1) / 2)) := by
    have hbd : ∀ j : ℤ, |X j| ≤ |wt H0 K σ j| * (2 * (2 : ℝ) ^ (-(((2 * j : ℝ)) - 1) / 2)) := by
      intro j
      by_cases h0 : wt H0 K σ j = 0
      · simp [X, h0]
      obtain ⟨hj2, -⟩ := wt_support hG K σ hσ1 hσK hK j h0
      have hx : 0 ≤ ((2 * j : ℝ) - 1) / 2 := by
        have : (2 : ℝ) ≤ j := by exact_mod_cast hj2
        linarith
      simp only [X]
      rw [abs_mul, abs_mul, abs_neg_one_zpow, mul_one]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have h1 : (p : ℝ) ^ (-(3 * ((2 * j : ℝ) - 1) / 2)) ≤ (p : ℝ) ^ (-(((2 * j : ℝ) - 1) / 2)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h2 : (p : ℝ) ^ (-(((2 * j : ℝ) - 1) / 2)) ≤ (2 : ℝ) ^ (-(((2 * j : ℝ)) - 1) / 2) := by
        rw [show -(((2 * j : ℝ)) - 1) / 2 = -(((2 * j : ℝ) - 1) / 2) by ring]
        exact Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
      have h0' : 0 ≤ (p : ℝ) ^ (-(3 * ((2 * j : ℝ) - 1) / 2)) := by positivity
      rw [abs_of_nonneg (by positivity)]
      linarith
    calc |∑' j, X j| ≤ ∑' j, |X j| := by
          have := norm_tsum_le_tsum_norm (f := X) (by simpa [Real.norm_eq_abs] using hsX.abs)
          simpa [Real.norm_eq_abs] using this
      _ ≤ _ := hsX.abs.tsum_le_tsum hbd (summable_abs_wt_mul hG K σ hσ1 hσK hK _)
  calc |∑ t ∈ tset p, Lv (t ^ 2 - 4 * (p : ℤ) ^ 3) / Real.pi *
        (W t - σ / 2 * Real.cos (((K : ℝ) - 1) * phit p t) * Hr H0 (σ * phit p t)) - ∑' j, X j|
      ≤ |∑ t ∈ tset p, Lv (t ^ 2 - 4 * (p : ℤ) ^ 3) / Real.pi *
        (W t - σ / 2 * Real.cos (((K : ℝ) - 1) * phit p t) * Hr H0 (σ * phit p t))| +
          |∑' j, X j| := abs_sub _ _
    _ ≤ _ := add_le_add hA hB

end NumSec

/-! ## Proposition 7, explicit form -/

lemma abs_Hr_le {H0 : ℝ → ℝ} (hG : IsBump H0) (heven : ∀ v, H0 (-v) = H0 v) (η : ℝ) :
    |Hr H0 η| ≤ ∫ v, |H0 v| := by
  have h := Gh_eq_Hr hG heven η
  have h2 : ‖Gh H0 η‖ ≤ ∫ v, ‖(H0 v : ℂ) * Complex.exp (↑(η * v) * Complex.I)‖ :=
    norm_integral_le_integral_norm _
  rw [h, Complex.norm_real, Real.norm_eq_abs] at h2
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs] at h2
  exact h2

/-- The target of Proposition 7: `(2ζ(2) Ĥ₀(0))⁻¹ ((K−1)/(K−7)) S`, with `2ζ(2) = π²/3`. -/
noncomputable def target7 (H0 : ℝ → ℝ) (K : ℕ) (σ : ℝ) (Lv : ℤ → ℝ) (p : ℕ) : ℝ :=
  3 / (Real.pi ^ 2 * ∫ v, H0 v) * (((K : ℝ) - 1) / ((K : ℝ) - 7)) * Ssum H0 K σ Lv p

section P7

variable {H0 : ℝ → ℝ} (hG : IsBump H0) (heven : ∀ v, H0 (-v) = H0 v) (hI0 : ∫ v, H0 v ≠ 0)
  (K : ℕ) (σ : ℝ) (hσ1 : 1 ≤ σ) (hσK : σ ≤ K / 2) (hK : 14 ≤ K) (k : ℕ) (hk : 2 ≤ k)
include hG heven hI0 hσ1 hσK hK hk

/-- **Proposition 7, explicit form.** With `E_D` the error of `DK_asymp`, `E_N` that of `num_approx`
and `D_m = σ(K−7)Ĥ₀(0)/24`, if `E_D ≤ |D_m|/2` then
`|V₃(p) − target| ≤ ((K−1)/4π) (2E_N/|D_m| + 2 (σ/2π)(Σ_t |L|)(∫|H₀|) E_D/|D_m|²)`. -/
theorem prop7_explicit (dimS : ℕ → ℝ) (hdim : DimFormula dimS) (Tr : ℕ → ℕ → ℝ) (Hc : ℕ → ℝ)
    (Lv : ℤ → ℝ) (hTF : TraceFormulaP3 Tr Hc) (hCN : ClassNumberFormula Hc Lv)
    (p : ℕ) (hp : p.Prime)
    (hgap : σ / 12 * (6 * (σ / 2) * SG (isBump_mul_id hG) k * 4 ^ k / σ ^ k) +
        (K : ℝ) / 12 * (6 * (σ / 2) * SG hG k * 4 ^ k / σ ^ k) +
        2 * (6 * (σ / 12) * SG hG k * 24 ^ k / σ ^ k) ≤
      |σ * ((K : ℝ) - 7) / 24 * ∫ v, H0 v| / 2) :
    |V3 H0 K σ dimS Tr p - target7 H0 K σ Lv p| ≤
      ((K : ℝ) - 1) / (4 * Real.pi) *
        (2 * ((∑ t ∈ tset p, |Lv (t ^ 2 - 4 * (p : ℤ) ^ 3)|) / Real.pi *
              (6 * (σ / 2) * SG hG k * 4 ^ k / σ ^ k) +
            ∑' j : ℤ, |wt H0 K σ j| * (2 * (2 : ℝ) ^ (-(((2 * j : ℝ)) - 1) / 2))) /
            |σ * ((K : ℝ) - 7) / 24 * ∫ v, H0 v| +
          2 * (σ / (2 * Real.pi) * (∑ t ∈ tset p, |Lv (t ^ 2 - 4 * (p : ℤ) ^ 3)|) * ∫ v, |H0 v|) *
            (σ / 12 * (6 * (σ / 2) * SG (isBump_mul_id hG) k * 4 ^ k / σ ^ k) +
              (K : ℝ) / 12 * (6 * (σ / 2) * SG hG k * 4 ^ k / σ ^ k) +
              2 * (6 * (σ / 12) * SG hG k * 24 ^ k / σ ^ k)) /
            |σ * ((K : ℝ) - 7) / 24 * ∫ v, H0 v| ^ 2) := by
  have hK8 : 8 ≤ K := by omega
  have hσ0 : 0 < σ := by linarith
  have hKR : (14 : ℝ) ≤ K := by exact_mod_cast hK
  set Dm := σ * ((K : ℝ) - 7) / 24 * ∫ v, H0 v with hDm
  set ED := σ / 12 * (6 * (σ / 2) * SG (isBump_mul_id hG) k * 4 ^ k / σ ^ k) +
        (K : ℝ) / 12 * (6 * (σ / 2) * SG hG k * 4 ^ k / σ ^ k) +
        2 * (6 * (σ / 12) * SG hG k * 24 ^ k / σ ^ k) with hED
  set EN := (∑ t ∈ tset p, |Lv (t ^ 2 - 4 * (p : ℤ) ^ 3)|) / Real.pi *
              (6 * (σ / 2) * SG hG k * 4 ^ k / σ ^ k) +
            ∑' j : ℤ, |wt H0 K σ j| * (2 * (2 : ℝ) ^ (-(((2 * j : ℝ)) - 1) / 2)) with hEN
  set Ls := ∑ t ∈ tset p, |Lv (t ^ 2 - 4 * (p : ℤ) ^ 3)|
  set DKv := DK H0 K σ dimS
  set Nv := Num H0 K σ Tr p
  set Mn := σ / (2 * Real.pi) * Ssum H0 K σ Lv p
  have hDm0 : Dm ≠ 0 := by
    simp only [hDm]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero hσ0.ne' (by linarith)) (by norm_num)) hI0
  have hDmpos : 0 < |Dm| := abs_pos.mpr hDm0
  have hDK := DK_asymp hG heven K σ hσ1 hσK hK8 k hk dimS hdim
  have hDKdiff : |DKv - Dm| ≤ ED := hDK
  have hDKlow : |Dm| / 2 ≤ |DKv| := by
    have := abs_sub_abs_le_abs_sub Dm DKv
    rw [abs_sub_comm] at this
    linarith
  have hDK0 : DKv ≠ 0 := fun h => by rw [h, abs_zero] at hDKlow; linarith
  have hN := num_approx hG heven K σ hσ1 hσK hK8 k hk Tr Hc Lv hTF hCN p hp
  have hNv : |Nv - Mn| ≤ EN := hN
  have hMn : |Mn| ≤ σ / (2 * Real.pi) * Ls * ∫ v, |H0 v| := by
    simp only [Mn]
    rw [abs_mul, abs_of_pos (by positivity), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold Ssum
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [abs_mul, abs_mul]
    have h1 := Real.abs_cos_le_one (((K : ℝ) - 1) * phit p t)
    have h2 := abs_Hr_le hG heven (σ * phit p t)
    have h3 : 0 ≤ ∫ v, |H0 v| := integral_nonneg (fun _ => abs_nonneg _)
    calc |Lv (t ^ 2 - 4 * (p : ℤ) ^ 3)| * |Real.cos (((K : ℝ) - 1) * phit p t)| *
          |Hr H0 (σ * phit p t)| ≤ |Lv (t ^ 2 - 4 * (p : ℤ) ^ 3)| * 1 * ∫ v, |H0 v| := by
          gcongr
      _ = _ := by ring
  -- the target in terms of `Mn` and `Dm`
  have htarget : target7 H0 K σ Lv p = ((K : ℝ) - 1) / (4 * Real.pi) * (Mn / Dm) := by
    simp only [target7, Mn, hDm]
    have hK7 : (K : ℝ) - 7 ≠ 0 := by linarith
    field_simp
    ring
  have hV : V3 H0 K σ dimS Tr p = ((K : ℝ) - 1) / (4 * Real.pi) * (Nv / DKv) := by
    simp only [V3, Nv, DKv]; ring
  rw [hV, htarget, ← mul_sub]
  have hc0 : 0 ≤ ((K : ℝ) - 1) / (4 * Real.pi) := by
    apply div_nonneg (by linarith) (by positivity)
  rw [abs_mul, abs_of_nonneg hc0]
  apply mul_le_mul_of_nonneg_left _ hc0
  have hsplit : Nv / DKv - Mn / Dm = (Nv - Mn) / DKv + Mn * (Dm - DKv) / (DKv * Dm) := by
    field_simp; ring
  rw [hsplit]
  have hEN0 : 0 ≤ EN := le_trans (abs_nonneg _) hNv
  have hED0 : 0 ≤ ED := le_trans (abs_nonneg _) hDKdiff
  have t1 : |(Nv - Mn) / DKv| ≤ 2 * EN / |Dm| := by
    rw [abs_div, div_le_div_iff₀ (abs_pos.mpr hDK0) hDmpos]
    nlinarith [abs_nonneg (Nv - Mn)]
  have t2 : |Mn * (Dm - DKv) / (DKv * Dm)| ≤
      2 * (σ / (2 * Real.pi) * Ls * ∫ v, |H0 v|) * ED / |Dm| ^ 2 := by
    rw [abs_div, abs_mul Mn, abs_mul DKv, abs_sub_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have hM0 : 0 ≤ σ / (2 * Real.pi) * Ls * ∫ v, |H0 v| := le_trans (abs_nonneg _) hMn
    have a1 : |Mn| * |DKv - Dm| ≤ (σ / (2 * Real.pi) * Ls * ∫ v, |H0 v|) * ED :=
      mul_le_mul hMn hDKdiff (abs_nonneg _) hM0
    have a2 : |Dm| ^ 2 ≤ 2 * (|DKv| * |Dm|) := by nlinarith
    calc |Mn| * |DKv - Dm| * |Dm| ^ 2 ≤ (σ / (2 * Real.pi) * Ls * ∫ v, |H0 v|) * ED * |Dm| ^ 2 :=
          mul_le_mul_of_nonneg_right a1 (by positivity)
      _ ≤ (σ / (2 * Real.pi) * Ls * ∫ v, |H0 v|) * ED * (2 * (|DKv| * |Dm|)) :=
          mul_le_mul_of_nonneg_left a2 (by positivity)
      _ = _ := by ring
  calc |(Nv - Mn) / DKv + Mn * (Dm - DKv) / (DKv * Dm)|
      ≤ |(Nv - Mn) / DKv| + |Mn * (Dm - DKv) / (DKv * Dm)| := abs_add_le _ _
    _ ≤ _ := add_le_add t1 t2

end P7

/-! ## Proposition 7, asymptotic form -/

lemma card_tset_le (p : ℕ) (hp : p.Prime) : (#(tset p) : ℝ) ≤ 4 * P32 p + 1 := by
  have hP : 0 < P32 p := Real.sqrt_pos.mpr (by have := hp.pos; positivity)
  set n := ⌊2 * P32 p⌋₊
  have hsub : tset p ⊆ Finset.Icc (-(n : ℤ)) n := by
    intro t ht
    have h := abs_y_lt hp ht
    have h2P : 0 < 2 * P32 p := by linarith
    rw [abs_div, abs_of_pos h2P, div_lt_one h2P] at h
    have h2 : |t| ≤ (n : ℤ) := by
      have : ((|t| : ℤ) : ℝ) ≤ 2 * P32 p := by push_cast; linarith
      have := Nat.le_floor (show (((|t|).toNat : ℕ) : ℝ) ≤ 2 * P32 p by
        rw [show (((|t|).toNat : ℕ) : ℝ) = ((|t| : ℤ) : ℝ) by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg (abs_nonneg t)]]; exact this)
      have e : ((|t|).toNat : ℤ) = |t| := Int.toNat_of_nonneg (abs_nonneg t)
      omega
    rw [Finset.mem_Icc]; constructor <;> [linarith [neg_abs_le t]; linarith [le_abs_self t]]
  calc (#(tset p) : ℝ) ≤ #(Finset.Icc (-(n : ℤ)) n) := by exact_mod_cast Finset.card_le_card hsub
    _ = 2 * n + 1 := by
        rw [Int.card_Icc]; push_cast
        rw [show ((n : ℤ) + 1 - -(n : ℤ)) = 2 * n + 1 by ring]
        norm_cast
    _ ≤ 4 * P32 p + 1 := by
        have := Nat.floor_le (show 0 ≤ 2 * P32 p by positivity)
        linarith

lemma Ls_le (Lv : ℤ → ℝ) (CL : ℝ) (hCL0 : 0 ≤ CL) (hCL : ∀ Δ : ℤ, Δ < 0 → |Lv Δ| ≤ CL * |(Δ : ℝ)|)
    (p : ℕ) (hp : p.Prime) :
    ∑ t ∈ tset p, |Lv (t ^ 2 - 4 * (p : ℤ) ^ 3)| ≤ CL * (4 * P32 p ^ 2) * (4 * P32 p + 1) := by
  calc ∑ t ∈ tset p, |Lv (t ^ 2 - 4 * (p : ℤ) ^ 3)| ≤ ∑ _t ∈ tset p, CL * (4 * P32 p ^ 2) := by
        refine Finset.sum_le_sum fun t ht => ?_
        have hΔ : t ^ 2 - 4 * (p : ℤ) ^ 3 < 0 := by have := tset_mem ht; linarith
        refine (hCL _ hΔ).trans (mul_le_mul_of_nonneg_left ?_ hCL0)
        rw [P32_sq, abs_of_neg (by exact_mod_cast hΔ)]
        push_cast
        nlinarith [sq_nonneg (t : ℝ)]
    _ = #(tset p) * (CL * (4 * P32 p ^ 2)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (4 * P32 p + 1) * (CL * (4 * P32 p ^ 2)) :=
        mul_le_mul_of_nonneg_right (card_tset_le p hp) (by positivity)
    _ = _ := by ring

lemma Xterm_le {H0 : ℝ → ℝ} (hG : IsBump H0) (K : ℕ) (σ : ℝ) (hσ1 : 1 ≤ σ) (hσK : σ ≤ K / 2)
    (hK : 8 ≤ K) (M0 : ℝ) (hM0 : ∀ v, |H0 v| ≤ M0) :
    ∑' j : ℤ, |wt H0 K σ j| * (2 * (2 : ℝ) ^ (-(((2 * j : ℝ)) - 1) / 2)) ≤
      ((K : ℝ) + 1) * (M0 * (2 * (2 : ℝ) ^ (-((K : ℝ) - 2) / 4))) := by
  have hσ0 : 0 < σ := by linarith
  have hM00 : 0 ≤ M0 := le_trans (abs_nonneg _) (hM0 0)
  rw [tsum_eq_sum (s := Finset.Icc 2 (K : ℤ)) (fun j hj => by
    by_contra h
    have h' : wt H0 K σ j ≠ 0 := fun h0 => h (by rw [h0, abs_zero, zero_mul])
    exact hj (Finset.mem_Icc.mpr (wt_support hG K σ hσ1 hσK hK j h')))]
  have hterm : ∀ j ∈ Finset.Icc 2 (K : ℤ), |wt H0 K σ j| * (2 * (2 : ℝ) ^ (-(((2 * j : ℝ)) - 1) / 2)) ≤
      M0 * (2 * (2 : ℝ) ^ (-((K : ℝ) - 2) / 4)) := by
    intro j _
    by_cases h0 : wt H0 K σ j = 0
    · rw [h0, abs_zero, zero_mul]; positivity
    have h := hG.2 _ h0
    rw [abs_le, le_div_iff₀ hσ0] at h
    have hj : ((K : ℝ) - 2) / 4 ≤ ((2 * j : ℝ) - 1) / 2 := by linarith [h.1]
    apply mul_le_mul (hM0 _) _ (by positivity) hM00
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  calc ∑ j ∈ Finset.Icc 2 (K : ℤ), |wt H0 K σ j| * (2 * (2 : ℝ) ^ (-(((2 * j : ℝ)) - 1) / 2))
      ≤ ∑ _j ∈ Finset.Icc 2 (K : ℤ), M0 * (2 * (2 : ℝ) ^ (-((K : ℝ) - 2) / 4)) :=
        Finset.sum_le_sum hterm
    _ = #(Finset.Icc 2 (K : ℤ)) * (M0 * (2 * (2 : ℝ) ^ (-((K : ℝ) - 2) / 4))) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ((K : ℝ) + 1) * (M0 * (2 * (2 : ℝ) ^ (-((K : ℝ) - 2) / 4))) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [Int.card_Icc]
        have : ((K : ℤ) + 1 - 2).toNat ≤ K + 1 := by omega
        exact_mod_cast this

lemma two_rpow_neg_le (K : ℝ) (hK : 1 ≤ K) (m : ℕ) :
    (2 : ℝ) ^ (-(K - 2) / 4) ≤ 2 * (m.factorial * (4 / Real.log 2) ^ m) / K ^ m := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK0 : 0 < K := by linarith
  have e : (2 : ℝ) ^ (-(K - 2) / 4) = Real.exp (Real.log 2 / 2) * Real.exp (-(K * Real.log 2 / 4)) := by
    rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_add]; congr 1; ring
  have h1 : Real.exp (Real.log 2 / 2) ≤ 2 := by
    calc Real.exp (Real.log 2 / 2) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = 2 := Real.exp_log (by norm_num)
  have h2 := exp_neg_le_pow (K * Real.log 2 / 4) (by positivity) m
  rw [e]
  calc Real.exp (Real.log 2 / 2) * Real.exp (-(K * Real.log 2 / 4))
      ≤ 2 * ((m.factorial : ℝ) / (K * Real.log 2 / 4) ^ m) :=
        mul_le_mul h1 h2 (by positivity) (by norm_num)
    _ = 2 * (m.factorial * (4 / Real.log 2) ^ m) / K ^ m := by
        rw [div_pow, div_pow, mul_pow]; field_simp

set_option maxHeartbeats 4000000 in
/-- **Proposition 7** (per-prime identity), from the trace formula and the class-number formula:
for `0 < θ < 1`, `σ = K^θ` and every `A`, uniformly in primes `p` with `p^{3/2} ≤ c K`,
`V₃(p) = (2ζ(2)Ĥ₀(0))⁻¹ ((K−1)/(K−7)) Σ_t L(1, t²−4p³) cos((K−1)φ_t) Ĥ₀(σφ_t) + O_A(K^{−A})`. -/
theorem prop7 {H0 : ℝ → ℝ} (hG : IsBump H0) (heven : ∀ v, H0 (-v) = H0 v) (hI0 : ∫ v, H0 v ≠ 0)
    (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (c : ℝ) (hc : 0 < c)
    (dimS : ℕ → ℝ) (hdim : DimFormula dimS) (Tr : ℕ → ℕ → ℝ) (Hc : ℕ → ℝ) (Lv : ℤ → ℝ)
    (hTF : TraceFormulaP3 Tr Hc) (hCN : ClassNumberFormula Hc Lv) (hLv : LvPolyBound Lv)
    (A : ℕ) :
    ∃ C K₀ : ℝ, ∀ K : ℕ, K₀ ≤ K → ∀ p : ℕ, p.Prime → P32 p ≤ c * K →
      |V3 H0 K ((K : ℝ) ^ θ) dimS Tr p - target7 H0 K ((K : ℝ) ^ θ) Lv p| ≤ C / (K : ℝ) ^ A := by
  obtain ⟨CL, hCL0, hCL⟩ := hLv
  have hG1 := isBump_mul_id hG
  set M0 : ℝ := SchwartzMap.seminorm ℝ 0 0 (GS hG)
  have hM0 : ∀ v, |H0 v| ≤ M0 := fun v => by
    have := SchwartzMap.norm_le_seminorm ℝ (GS hG) v
    rwa [GS_apply, Complex.norm_real, Real.norm_eq_abs] at this
  have hM00 : 0 ≤ M0 := le_trans (abs_nonneg _) (hM0 0)
  set k : ℕ := ⌈((A : ℝ) + 6) / θ⌉₊ + 2
  have hk2 : 2 ≤ k := by omega
  have hθk : (A : ℝ) + 6 ≤ θ * k := by
    have h := Nat.le_ceil (((A : ℝ) + 6) / θ)
    have : ((A : ℝ) + 6) / θ ≤ k := by simp only [k]; push_cast; linarith
    rw [div_le_iff₀ hθ0] at this; linarith
  set S := SG hG k
  set S1 := SG hG1 k
  have hS := SG_nonneg hG k
  have hS1 := SG_nonneg hG1 k
  set cD : ℝ := S1 * 4 ^ k + S * 4 ^ k + S * 24 ^ k
  have hcD : 0 ≤ cD := by positivity
  set IH : ℝ := ∫ v, |H0 v|
  have hIH : 0 ≤ IH := integral_nonneg (fun _ => abs_nonneg _)
  set Ia : ℝ := |∫ v, H0 v|
  have hIa : 0 < Ia := abs_pos.mpr hI0
  set cL : ℝ := CL * 4 * c ^ 2 * (4 * c + 1)
  have hcL : 0 ≤ cL := by positivity
  set m : ℕ := A + 1
  set cX : ℝ := 8 * M0 * (m.factorial * (4 / Real.log 2) ^ m)
  have hcX : 0 ≤ cX := by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  refine ⟨96 / Ia * (2 * cL * S * 4 ^ k + cX) + 4608 * cL * IH * cD / Ia ^ 2,
    max (max 14 ((2 : ℝ) ^ (1 / (1 - θ)))) (96 * cD / Ia + 1), ?_⟩
  intro K hK p hp hPc
  have hK14 : (14 : ℝ) ≤ K := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hK)
  have hK2 : (2 : ℝ) ^ (1 / (1 - θ)) ≤ K := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hK)
  have hKD : 96 * cD / Ia + 1 ≤ K := le_trans (le_max_right _ _) hK
  have hK14n : 14 ≤ K := by exact_mod_cast hK14
  have hK1 : (1 : ℝ) ≤ K := by linarith
  have hK0 : (0 : ℝ) < K := by linarith
  set σ : ℝ := (K : ℝ) ^ θ
  have hσ1 : 1 ≤ σ := Real.one_le_rpow hK1 hθ0.le
  have hσ0 : 0 < σ := by linarith
  have hσK : σ ≤ K / 2 := by
    have h1 : (2 : ℝ) ≤ (K : ℝ) ^ (1 - θ) := by
      have := Real.rpow_le_rpow (by positivity) hK2 (by linarith : 0 ≤ 1 - θ)
      rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel (by linarith), Real.rpow_one] at this
    have h2 : σ * (K : ℝ) ^ (1 - θ) = K := by
      simp only [σ]; rw [← Real.rpow_add hK0]; simp
    have : 0 < (K : ℝ) ^ (1 - θ) := by positivity
    nlinarith
  have hσKle : σ ≤ K := by linarith
  -- `σ^k ≥ K^{A+6}`
  have hσk : (K : ℝ) ^ (A + 6) ≤ σ ^ k := by
    have e1 : σ ^ k = (K : ℝ) ^ (θ * k) := by
      simp only [σ]; rw [← Real.rpow_natCast ((K : ℝ) ^ θ) k, ← Real.rpow_mul hK0.le]
    have e2 : (K : ℝ) ^ (A + 6) = (K : ℝ) ^ (((A + 6 : ℕ) : ℝ)) := (Real.rpow_natCast _ _).symm
    rw [e1, e2]
    apply Real.rpow_le_rpow_of_exponent_le hK1
    push_cast; linarith
  have hσk0 : 0 < σ ^ k := by positivity
  -- the error of `D_K`
  set ED := σ / 12 * (6 * (σ / 2) * S1 * 4 ^ k / σ ^ k) +
        (K : ℝ) / 12 * (6 * (σ / 2) * S * 4 ^ k / σ ^ k) +
        2 * (6 * (σ / 12) * S * 24 ^ k / σ ^ k)
  have hED : ED ≤ cD * K ^ 2 / σ ^ k := by
    simp only [ED, cD]
    have e : (σ / 12 * (6 * (σ / 2) * S1 * 4 ^ k / σ ^ k) + (K : ℝ) / 12 * (6 * (σ / 2) * S * 4 ^ k / σ ^ k) +
        2 * (6 * (σ / 12) * S * 24 ^ k / σ ^ k)) =
        (σ ^ 2 / 4 * S1 * 4 ^ k + K * σ / 4 * S * 4 ^ k + σ * S * 24 ^ k) / σ ^ k := by
      field_simp; ring
    rw [e, div_le_div_iff_of_pos_right hσk0]
    have a1 : σ ^ 2 / 4 ≤ (K : ℝ) ^ 2 := by nlinarith
    have a2 : (K : ℝ) * σ / 4 ≤ (K : ℝ) ^ 2 := by nlinarith
    have a3 : σ ≤ (K : ℝ) ^ 2 := by nlinarith
    have b1 : 0 ≤ S1 * 4 ^ k := by positivity
    have b2 : 0 ≤ S * 4 ^ k := by positivity
    have b3 : 0 ≤ S * 24 ^ k := by positivity
    nlinarith [mul_le_mul_of_nonneg_right a1 b1, mul_le_mul_of_nonneg_right a2 b2,
      mul_le_mul_of_nonneg_right a3 b3]
  set Dm := σ * ((K : ℝ) - 7) / 24 * ∫ v, H0 v
  have hDm : σ * K * Ia / 48 ≤ |Dm| := by
    have eD : |Dm| = ((K : ℝ) - 7) / 24 * (σ * Ia) := by
      simp only [Dm, Ia]
      rw [abs_mul, abs_div, abs_mul, abs_of_pos hσ0, abs_of_pos (by linarith : (0 : ℝ) < K - 7),
        abs_of_pos (by norm_num : (0 : ℝ) < 24)]; ring
    have h0 : 0 ≤ σ * Ia := by positivity
    have hK7 : (K : ℝ) / 48 ≤ ((K : ℝ) - 7) / 24 := by linarith
    rw [eD]
    calc σ * K * Ia / 48 = (K : ℝ) / 48 * (σ * Ia) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hK7 h0
  -- the gap condition
  have hgap : ED ≤ |Dm| / 2 := by
    refine hED.trans ?_
    have hKA : (K : ℝ) ^ 2 * K ≤ (K : ℝ) ^ (A + 6) := by
      rw [← pow_succ]; exact pow_le_pow_right₀ hK1 (by omega)
    have h96 : 96 * cD ≤ Ia * K := by
      have := hKD; rw [div_add_one hIa.ne', div_le_iff₀ hIa] at this; nlinarith
    rw [div_le_iff₀ hσk0]
    calc cD * K ^ 2 ≤ (Ia * K / 96) * K ^ 2 := by nlinarith
      _ = Ia / 96 * ((K : ℝ) ^ 2 * K) := by ring
      _ ≤ Ia / 96 * σ ^ k := by
          apply mul_le_mul_of_nonneg_left (hKA.trans hσk) (by positivity)
      _ ≤ σ * K * Ia / 48 / 2 * σ ^ k := by
          apply mul_le_mul_of_nonneg_right _ hσk0.le
          have : Ia ≤ σ * K * Ia := by nlinarith [mul_le_mul hσ1 hK1 zero_le_one hσ0.le]
          linarith
      _ ≤ |Dm| / 2 * σ ^ k := by
          apply mul_le_mul_of_nonneg_right _ hσk0.le; linarith
  -- apply the explicit form
  have hP := prop7_explicit hG heven hI0 K σ hσ1 hσK hK14n k hk2 dimS hdim Tr Hc Lv hTF hCN p hp hgap
  refine hP.trans ?_
  -- bound the pieces
  set Ls := ∑ t ∈ tset p, |Lv (t ^ 2 - 4 * (p : ℤ) ^ 3)|
  have hP0 : 0 ≤ P32 p := Real.sqrt_nonneg _
  have hLs : Ls ≤ cL * K ^ 3 := by
    refine (Ls_le Lv CL hCL0 hCL p hp).trans ?_
    simp only [cL]
    have h1 : P32 p ^ 2 ≤ c ^ 2 * K ^ 2 := by nlinarith
    have h2 : 4 * P32 p + 1 ≤ (4 * c + 1) * K := by nlinarith
    calc CL * (4 * P32 p ^ 2) * (4 * P32 p + 1) ≤ CL * (4 * (c ^ 2 * K ^ 2)) * ((4 * c + 1) * K) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hCL0) h2 (by positivity)
            (by positivity)
      _ = _ := by ring
  have hLs0 : 0 ≤ Ls := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hX := Xterm_le hG K σ hσ1 hσK (by omega) M0 hM0
  have hXb : ((K : ℝ) + 1) * (M0 * (2 * (2 : ℝ) ^ (-((K : ℝ) - 2) / 4))) ≤ cX / K ^ A := by
    have h2 := two_rpow_neg_le K hK1 m
    simp only [cX, m]
    rw [le_div_iff₀ (by positivity)]
    have hKm : (K : ℝ) ^ (A + 1) = K ^ A * K := pow_succ _ _
    have hpos : 0 < (K : ℝ) ^ (A + 1) := by positivity
    rw [le_div_iff₀ hpos] at h2
    have hc0 : 0 ≤ ((A + 1).factorial : ℝ) * (4 / Real.log 2) ^ (A + 1) := by
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
    calc ((K : ℝ) + 1) * (M0 * (2 * (2 : ℝ) ^ (-((K : ℝ) - 2) / 4))) * K ^ A
        ≤ (2 * K) * (M0 * (2 * (2 : ℝ) ^ (-((K : ℝ) - 2) / 4))) * K ^ A := by
          gcongr; linarith
      _ = 4 * M0 * ((2 : ℝ) ^ (-((K : ℝ) - 2) / 4) * K ^ (A + 1)) := by rw [hKm]; ring
      _ ≤ 4 * M0 * (2 * (((A + 1).factorial : ℝ) * (4 / Real.log 2) ^ (A + 1))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  -- `K⁴/σ^k ≤ K^{−A}`
  have hK4 : (K : ℝ) ^ 4 / σ ^ k ≤ 1 / (K : ℝ) ^ A := by
    rw [div_le_div_iff₀ hσk0 (by positivity), one_mul]
    calc (K : ℝ) ^ 4 * K ^ A = K ^ (A + 4) := by rw [← pow_add]; ring_nf
      _ ≤ K ^ (A + 6) := pow_le_pow_right₀ hK1 (by omega)
      _ ≤ σ ^ k := hσk
  -- the final estimate
  set EN := Ls / Real.pi * (6 * (σ / 2) * S * 4 ^ k / σ ^ k) +
    ∑' j : ℤ, |wt H0 K σ j| * (2 * (2 : ℝ) ^ (-(((2 * j : ℝ)) - 1) / 2))
  have hEN : EN ≤ 2 * cL * S * 4 ^ k * (K ^ 4 / σ ^ k) + cX / K ^ A := by
    simp only [EN]
    apply add_le_add _ (hX.trans hXb)
    have e : Ls / Real.pi * (6 * (σ / 2) * S * 4 ^ k / σ ^ k) = (3 / Real.pi) * σ * Ls * S * 4 ^ k / σ ^ k := by
      ring
    rw [e]
    have h3 : 3 / Real.pi ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    have : (3 / Real.pi) * σ * Ls * S * 4 ^ k ≤ 2 * cL * S * 4 ^ k * K ^ 4 := by
      have hσL : σ * Ls ≤ K * (cL * K ^ 3) := mul_le_mul hσKle hLs hLs0 hK0.le
      have hS4 : 0 ≤ S * 4 ^ k := by positivity
      have hσL0 : 0 ≤ σ * Ls := by positivity
      calc (3 / Real.pi) * σ * Ls * S * 4 ^ k = (3 / Real.pi) * (σ * Ls) * (S * 4 ^ k) := by ring
        _ ≤ 2 * (K * (cL * K ^ 3)) * (S * 4 ^ k) :=
            mul_le_mul_of_nonneg_right (mul_le_mul h3 hσL hσL0 (by norm_num)) hS4
        _ = 2 * cL * S * 4 ^ k * K ^ 4 := by ring
    calc (3 / Real.pi) * σ * Ls * S * 4 ^ k / σ ^ k ≤ 2 * cL * S * 4 ^ k * K ^ 4 / σ ^ k :=
          div_le_div_of_nonneg_right this hσk0.le
      _ = _ := by ring
  have hEN0 : 0 ≤ EN := by simp only [EN]; positivity
  have hDmpos : 0 < |Dm| := lt_of_lt_of_le (by positivity) hDm
  have hED0 : 0 ≤ ED := by simp only [ED]; positivity
  have hc4 : ((K : ℝ) - 1) / (4 * Real.pi) ≤ K := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hc40 : 0 ≤ ((K : ℝ) - 1) / (4 * Real.pi) := div_nonneg (by linarith) (by positivity)
  have t1 : 2 * EN / |Dm| ≤ 96 * EN / (K * Ia) := by
    rw [div_le_div_iff₀ hDmpos (by positivity)]
    have hKI : (0 : ℝ) ≤ K * Ia := by positivity
    have hm := mul_le_mul_of_nonneg_right hσ1 hKI
    have : σ * K * Ia / 48 * 96 ≥ 2 * (K * Ia) := by nlinarith
    nlinarith
  have t2 : 2 * (σ / (2 * Real.pi) * Ls * IH) * ED / |Dm| ^ 2 ≤
      4608 * Ls * IH * ED / (K ^ 2 * Ia ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hD2 : (σ * K * Ia / 48) ^ 2 ≤ |Dm| ^ 2 := pow_le_pow_left₀ (by positivity) hDm 2
    have hpi2 : σ / (2 * Real.pi) ≤ σ := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hσσ : σ ≤ σ ^ 2 := by nlinarith
    have h0 : 0 ≤ Ls * IH * ED := by positivity
    calc 2 * (σ / (2 * Real.pi) * Ls * IH) * ED * (K ^ 2 * Ia ^ 2)
        ≤ 2 * (σ * Ls * IH) * ED * (K ^ 2 * Ia ^ 2) := by gcongr
      _ = 2 * σ * (Ls * IH * ED) * (K ^ 2 * Ia ^ 2) := by ring
      _ ≤ 2 * σ ^ 2 * (Ls * IH * ED) * (K ^ 2 * Ia ^ 2) := by gcongr
      _ = 4608 * (Ls * IH * ED) * ((σ * K * Ia / 48) ^ 2) := by ring
      _ ≤ 4608 * (Ls * IH * ED) * |Dm| ^ 2 := by gcongr
      _ = _ := by ring
  have hfinal1 : (K : ℝ) * (96 * EN / (K * Ia)) ≤ 96 / Ia * (2 * cL * S * 4 ^ k / K ^ A + cX / K ^ A) := by
    rw [show (K : ℝ) * (96 * EN / (K * Ia)) = 96 / Ia * EN by field_simp]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine hEN.trans (add_le_add ?_ le_rfl)
    calc 2 * cL * S * 4 ^ k * (K ^ 4 / σ ^ k) ≤ 2 * cL * S * 4 ^ k * (1 / K ^ A) :=
          mul_le_mul_of_nonneg_left hK4 (by positivity)
      _ = _ := by ring
  have hfinal2 : (K : ℝ) * (4608 * Ls * IH * ED / (K ^ 2 * Ia ^ 2)) ≤
      4608 * cL * IH * cD / Ia ^ 2 / K ^ A := by
    have hLE : Ls * ED ≤ cL * K ^ 3 * (cD * K ^ 2 / σ ^ k) := mul_le_mul hLs hED hED0 (by positivity)
    have e1 : (K : ℝ) * (4608 * Ls * IH * ED / (K ^ 2 * Ia ^ 2)) =
        4608 * IH / Ia ^ 2 * (Ls * ED) / K := by field_simp
    rw [e1]
    calc 4608 * IH / Ia ^ 2 * (Ls * ED) / K ≤ 4608 * IH / Ia ^ 2 * (cL * K ^ 3 * (cD * K ^ 2 / σ ^ k)) / K := by
          gcongr
      _ = 4608 * cL * IH * cD / Ia ^ 2 * (K ^ 4 / σ ^ k) := by field_simp
      _ ≤ 4608 * cL * IH * cD / Ia ^ 2 * (1 / K ^ A) := mul_le_mul_of_nonneg_left hK4 (by positivity)
      _ = _ := by ring
  calc ((K : ℝ) - 1) / (4 * Real.pi) * (2 * EN / |Dm| + 2 * (σ / (2 * Real.pi) * Ls * IH) * ED / |Dm| ^ 2)
      ≤ K * (96 * EN / (K * Ia) + 4608 * Ls * IH * ED / (K ^ 2 * Ia ^ 2)) := by
        apply mul_le_mul hc4 (add_le_add t1 t2) (by positivity) hK0.le
    _ = K * (96 * EN / (K * Ia)) + K * (4608 * Ls * IH * ED / (K ^ 2 * Ia ^ 2)) := by ring
    _ ≤ 96 / Ia * (2 * cL * S * 4 ^ k / K ^ A + cX / K ^ A) + 4608 * cL * IH * cD / Ia ^ 2 / K ^ A :=
        add_le_add hfinal1 hfinal2
    _ = _ := by ring

end CubeMurmurations
