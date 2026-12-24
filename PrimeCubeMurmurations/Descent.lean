import PrimeCubeMurmurations.Multiplicative
import Mathlib.GroupTheory.Index

/-!
# Lemma 2: descent between levels, and the level recursion

For a prime `p` and `i ≥ 0`, multiplication by `p` gives an injective additive map
`mulP : ZMod pⁱ → ZMod pⁱ⁺¹`, `v ↦ p v̂`, whose image is the set of non-units. A character `ψ`
of `ZMod pⁱ⁺¹` induces `indChar ψ = ψ ∘ mulP` on `ZMod pⁱ` (primitive if `ψ` is).

* `Fc_mulP`: the Fourier coefficient at a non-unit frequency descends,
  `Σ_b S_ψ(pv, pv b^j; pⁱ⁺¹) = κ² Σ_b S_{ψ'}(v, v b^j; pⁱ)`, with `κ = #ker(units pⁱ⁺¹ → units pⁱ)`.
* `cnt_rec`: the level recursion
  `pⁱ⁺¹ cnt_{i+1}(t) = R_{pⁱ⁺¹}(t) + κ² pⁱ cnt_i(t mod pⁱ)`,
  which with `κ φ(pⁱ) = φ(pⁱ⁺¹)` is Lemma 2 in the form `ν_{i+1} = c_i ν_i + R_{i+1}/pⁱ⁺¹`.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace CubeMurmurations

variable {R : Type*} [CommRing R] (p : ℕ) [hp : Fact p.Prime] (i : ℕ)

instance neZero_prime_pow (n : ℕ) : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩

/-- Reduction `ZMod pⁱ⁺¹ → ZMod pⁱ`. -/
abbrev castDown : ZMod (p ^ (i + 1)) →+* ZMod (p ^ i) :=
  ZMod.castHom (pow_dvd_pow p (Nat.le_succ i)) _

/-- Multiplication by `p`, `ZMod pⁱ → ZMod pⁱ⁺¹`. -/
def mulP : ZMod (p ^ i) →+ ZMod (p ^ (i + 1)) :=
  ZMod.lift (p ^ i) ⟨(p : ZMod (p ^ (i + 1))) • (Int.castAddHom (ZMod (p ^ (i + 1)))), by
    simp only [AddMonoidHom.smul_apply, Int.coe_castAddHom, smul_eq_mul]
    push_cast
    rw [← pow_succ', ← Nat.cast_pow, ZMod.natCast_self]⟩

lemma mulP_intCast (k : ℤ) : mulP p i (k : ZMod (p ^ i)) = p * k := by
  simp [mulP, ZMod.lift_coe]

lemma mulP_cast (x : ZMod (p ^ (i + 1))) : mulP p i (castDown p i x) = p * x := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast, mulP_intCast]

lemma mulP_mul (v : ZMod (p ^ i)) (x : ZMod (p ^ (i + 1))) :
    mulP p i v * x = mulP p i (v * castDown p i x) := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective v
  have hv : ((k : ZMod (p ^ i))) = castDown p i (k : ZMod (p ^ (i + 1))) := by
    rw [map_intCast]
  rw [hv, ← map_mul, mulP_cast, mulP_cast]
  ring

lemma mulP_injective : Function.Injective (mulP p i) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective v
  rw [mulP_intCast] at hv
  have h1 : (((p * k : ℤ)) : ZMod (p ^ (i + 1))) = 0 := by push_cast; exact hv
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at h1 ⊢
  rw [pow_succ'] at h1
  exact (mul_dvd_mul_iff_left (by exact_mod_cast hp.out.ne_zero)).mp h1

lemma mulP_not_isUnit (v : ZMod (p ^ i)) : ¬ IsUnit (mulP p i v) := by
  have : Fact (1 < p ^ (i + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero i) hp.out.one_lt⟩
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective v
  rw [mulP_intCast]
  intro h
  have hp' : IsUnit ((p : ZMod (p ^ (i + 1)))) := isUnit_of_mul_isUnit_left h
  have h0 : ((p : ZMod (p ^ (i + 1)))) ^ (i + 1) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  exact not_isUnit_zero (h0 ▸ hp'.pow (i + 1))

/-- The character induced on the lower level. -/
def indChar (ψ : AddChar (ZMod (p ^ (i + 1))) R) : AddChar (ZMod (p ^ i)) R :=
  ψ.compAddMonoidHom (mulP p i)

lemma indChar_apply (ψ : AddChar (ZMod (p ^ (i + 1))) R) (v : ZMod (p ^ i)) :
    indChar p i ψ v = ψ (mulP p i v) := rfl

lemma indChar_isPrimitive (ψ : AddChar (ZMod (p ^ (i + 1))) R) (hψ : ψ.IsPrimitive) :
    (indChar p i ψ).IsPrimitive := by
  intro a ha h
  apply hψ (a := mulP p i a)
  · intro h0
    exact ha (mulP_injective p i (h0.trans (map_zero _).symm))
  · ext x
    have := congrArg (fun χ : AddChar (ZMod (p ^ i)) R => χ (castDown p i x)) h
    simp only [AddChar.mulShift_apply, AddChar.one_apply, indChar_apply] at this ⊢
    rw [mulP_mul]
    exact this

/-- Sums over a finite group pulled back along a surjective homomorphism. -/
lemma sum_comp_surj {G H M : Type*} [Group G] [Fintype G] [Group H] [Fintype H] [DecidableEq H]
    [AddCommMonoid M] (π : G →* H) (hπ : Function.Surjective π) (g : H → M) :
    ∑ x : G, g (π x) = #{x : G | π x = 1} • ∑ h : H, g h := by
  rw [← Finset.sum_fiberwise univ π (fun x => g (π x)), Finset.smul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => g h) (fun x hx => by rw [(mem_filter.mp hx).2]),
    sum_const, MonoidHom.card_fiber_eq_of_mem_range π (hπ h) (hπ 1)]

/-- The reduction of units. -/
abbrev πU : (ZMod (p ^ (i + 1)))ˣ →* (ZMod (p ^ i))ˣ :=
  ZMod.unitsMap (pow_dvd_pow p (Nat.le_succ i))

lemma πU_surj : Function.Surjective (πU p i) := ZMod.unitsMap_surjective _

lemma πU_val (x : (ZMod (p ^ (i + 1)))ˣ) : ((πU p i x : (ZMod (p ^ i))ˣ) : ZMod (p ^ i)) =
    castDown p i x := rfl

/-- `κ`, the size of each fibre of the reduction of units. -/
def κ : ℕ := #{x : (ZMod (p ^ (i + 1)))ˣ | πU p i x = 1}

lemma κ_mul_totient : κ p i * Nat.totient (p ^ i) = Nat.totient (p ^ (i + 1)) := by
  have h := sum_comp_surj (πU p i) (πU_surj p i) (fun _ => (1 : ℕ))
  simp only [sum_const, card_univ, smul_eq_mul, mul_one] at h
  rw [ZMod.card_units_eq_totient, ZMod.card_units_eq_totient] at h
  rw [κ, h]

/-- The Fourier coefficient `Σ_b S_ψ(u, u b^j; q)` of the local count. -/
def Fc {q : ℕ} [NeZero q] (ψ : AddChar (ZMod q) R) (j : ℕ) (u : ZMod q) : R :=
  ∑ b : (ZMod q)ˣ, kloost ψ u (u * (b : ZMod q) ^ j)

/-- **Descent** of the Fourier coefficient at a non-unit frequency. -/
theorem Fc_mulP (ψ : AddChar (ZMod (p ^ (i + 1))) R) (j : ℕ) (v : ZMod (p ^ i)) :
    Fc ψ j (mulP p i v) = (κ p i * κ p i : ℕ) • Fc (indChar p i ψ) j v := by
  classical
  have key : ∀ b α : (ZMod (p ^ (i + 1)))ˣ,
      ψ (mulP p i v * α + mulP p i v * (b : ZMod (p ^ (i + 1))) ^ j *
        ((α⁻¹ : (ZMod (p ^ (i + 1)))ˣ) : ZMod (p ^ (i + 1)))) =
      indChar p i ψ (v * (πU p i α : ZMod (p ^ i)) + v * (πU p i b : ZMod (p ^ i)) ^ j *
        (((πU p i α)⁻¹ : (ZMod (p ^ i))ˣ) : ZMod (p ^ i))) := by
    intro b α
    rw [indChar_apply, mul_assoc (mulP p i v), mulP_mul, mulP_mul, ← map_add]
    congr 2
    simp only [πU_val, map_mul, map_pow, ← map_inv]
    ring
  unfold Fc kloost
  simp_rw [key]
  set G : (ZMod (p ^ i))ˣ → (ZMod (p ^ i))ˣ → R := fun γ β =>
    indChar p i ψ (v * (γ : ZMod (p ^ i)) + v * (β : ZMod (p ^ i)) ^ j *
      ((γ⁻¹ : (ZMod (p ^ i))ˣ) : ZMod (p ^ i))) with hG
  change ∑ b : (ZMod (p ^ (i + 1)))ˣ, ∑ α : (ZMod (p ^ (i + 1)))ˣ, G (πU p i α) (πU p i b) =
    (κ p i * κ p i : ℕ) • ∑ b : (ZMod (p ^ i))ˣ, ∑ x : (ZMod (p ^ i))ˣ, G x b
  have inner : ∀ β : (ZMod (p ^ i))ˣ, ∑ α : (ZMod (p ^ (i + 1)))ˣ, G (πU p i α) β =
      κ p i • ∑ γ : (ZMod (p ^ i))ˣ, G γ β :=
    fun β => sum_comp_surj (πU p i) (πU_surj p i) (fun γ => G γ β)
  simp_rw [inner]
  rw [sum_comp_surj (πU p i) (πU_surj p i) (fun β => κ p i • ∑ γ : (ZMod (p ^ i))ˣ, G γ β),
    ← Finset.smul_sum, smul_smul]
  rfl

/-- Every element of `ZMod pⁱ⁺¹` is a unit or of the form `p v̂`, uniquely. -/
lemma sum_split {M : Type*} [AddCommMonoid M] (f : ZMod (p ^ (i + 1)) → M) :
    ∑ u : ZMod (p ^ (i + 1)), f u =
      ∑ x : (ZMod (p ^ (i + 1)))ˣ, f x + ∑ v : ZMod (p ^ i), f (mulP p i v) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not univ IsUnit]
  congr 1
  · rw [← sum_dite_isUnit (fun x : (ZMod (p ^ (i + 1)))ˣ => f x), Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : IsUnit u
    · rw [if_pos h, dif_pos h, h.unit_spec]
    · rw [if_neg h, dif_neg h]
  · have himg : (univ : Finset (ZMod (p ^ i))).image (mulP p i) = univ.filter (¬ IsUnit ·) := by
      apply Finset.eq_of_subset_of_card_le
      · intro u hu
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hu
        simpa using mulP_not_isUnit p i v
      · rw [Finset.card_image_of_injective _ (mulP_injective p i), card_univ, ZMod.card]
        have hc := Finset.card_filter_add_card_filter_not (s := (univ : Finset
          (ZMod (p ^ (i + 1))))) IsUnit
        have hu : #(univ.filter (IsUnit : ZMod (p ^ (i + 1)) → Prop)) = Nat.totient (p ^ (i + 1)) := by
          have := sum_dite_isUnit (M := ZMod (p ^ (i + 1))) (fun _ => (1 : ℕ))
          simp only [sum_const, card_univ, smul_eq_mul, mul_one] at this
          rw [Finset.card_filter, ← ZMod.card_units_eq_totient, ← this]
          refine Finset.sum_congr rfl fun u _ => ?_
          split_ifs <;> rfl
        rw [card_univ, ZMod.card, hu, Nat.totient_prime_pow_succ hp.out] at hc
        have hpos : p ^ i * (p - 1) + p ^ i = p ^ (i + 1) := by
          have := hp.out.one_lt
          rw [pow_succ]
          zify [this.le]
          ring
        omega
    rw [← himg, Finset.sum_image (fun a _ b _ h => mulP_injective p i h)]

variable [IsDomain R]

/-- **The level recursion** (Lemma 2):
`pⁱ⁺¹ cnt_{i+1}(t) = R_{pⁱ⁺¹}(t) + κ² pⁱ cnt_i(t mod pⁱ)`, for a primitive `ψ`. -/
theorem cnt_rec (ψ : AddChar (ZMod (p ^ (i + 1))) R) (hψ : ψ.IsPrimitive) (j : ℕ)
    (t : ZMod (p ^ (i + 1))) :
    ((p ^ (i + 1) : ℕ) : R) * cnt j t =
      Rsum ψ j t + ((κ p i * κ p i : ℕ) : R) *
        (((p ^ i : ℕ) : R) * cnt j (castDown p i t)) := by
  rw [count_inversion ψ hψ j t, sum_split p i, count_inversion (indChar p i ψ)
    (indChar_isPrimitive p i ψ hψ) j (castDown p i t)]
  congr 1
  · unfold Rsum
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← fourier_count_unit ψ j u, fourier_count, mul_comm]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have h := Fc_mulP p i ψ j v
    unfold Fc at h
    rw [h, mulP_mul, ← indChar_apply, nsmul_eq_mul]
    ring

end CubeMurmurations
