import AbcLFunctions.DivisorMajorant
import AbcLFunctions.DoubleDirichlet
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.RingHoms

/-! Integral models and local reduction criteria for the Frey curves. -/

namespace AbcLFunctions

open WeierstrassCurve
open scoped BigOperators

/-- The Frey twist presented as an integral Weierstrass equation. -/
def freyTwistIntegralModel (t : AbcTriple) (d : ℤ) : WeierstrassCurve ℤ :=
  ⟨0, d * ((t.b : ℤ) - t.a), 0, -(d ^ 2 * ((t.a : ℤ) * t.b)), 0⟩

theorem freyTwistIntegralModel_baseChange (t : AbcTriple) (d : ℤ) (hd : d ≠ 0) :
    (freyTwistIntegralModel t d).baseChange ℚ = (twistAt (freyCurve t) d).val := by
  rw [twistAt_of_ne_zero _ hd]
  change (freyTwistIntegralModel t d).baseChange ℚ = twistModel (freyModel t.a t.b) d
  ext <;> simp [baseChange, freyTwistIntegralModel, twistModel, freyModel, b₂, b₄, b₆]; ring

theorem freyTwistIntegralModel_c₄ (t : AbcTriple) (d : ℤ) :
    (freyTwistIntegralModel t d).c₄ =
      16 * d ^ 2 * ((t.a : ℤ) ^ 2 + (t.a : ℤ) * t.b + (t.b : ℤ) ^ 2) := by
  simp [freyTwistIntegralModel, c₄, b₂, b₄]
  ring

theorem freyTwistIntegralModel_Δ (t : AbcTriple) (d : ℤ) :
    (freyTwistIntegralModel t d).Δ =
      16 * d ^ 6 * ((t.a : ℤ) * t.b * t.c) ^ 2 := by
  rw [← t.add_eq]
  push_cast
  simp [freyTwistIntegralModel, Δ, b₂, b₄, b₆, b₈]
  ring

private lemma int_mul_den_pow (q : ℚ) {D : ℕ} (hD : q.den ∣ D) (e : ℕ) :
    ∃ z : ℤ, (z : ℚ) = (D : ℚ) ^ (e + 1) * q := by
  obtain ⟨k, rfl⟩ := hD
  have hq : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  refine ⟨((q.den * k : ℕ) : ℤ) ^ e * k * q.num, ?_⟩
  push_cast
  calc
    _ = ((q.den : ℚ) * k) ^ (e + 1) * ((q.num : ℚ) / q.den) := by
      rw [pow_succ']
      field_simp
    _ = _ := by rw [Rat.num_div_den]

/-- Clearing the five denominators gives a global integral equation for a rational model. -/
theorem exists_integral_rational_model (W : WeierstrassCurve ℚ) :
    ∃ V : WeierstrassCurve ℤ, ∃ C : VariableChange ℚ, C • W = V.baseChange ℚ := by
  let D := W.a₁.den * W.a₂.den * W.a₃.den * W.a₄.den * W.a₆.den
  have hD : (D : ℚ) ≠ 0 := by
    exact_mod_cast (show D ≠ 0 from by
      unfold D
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (Rat.den_ne_zero _) (Rat.den_ne_zero _)) (Rat.den_ne_zero _))
        (Rat.den_ne_zero _)) (Rat.den_ne_zero _))
  let C : VariableChange ℚ := ⟨(Units.mk0 (D : ℚ) hD)⁻¹, 0, 0, 0⟩
  have hd₁ : W.a₁.den ∣ D := ⟨W.a₂.den * W.a₃.den * W.a₄.den * W.a₆.den, by unfold D; ring⟩
  have hd₂ : W.a₂.den ∣ D := ⟨W.a₁.den * W.a₃.den * W.a₄.den * W.a₆.den, by unfold D; ring⟩
  have hd₃ : W.a₃.den ∣ D := ⟨W.a₁.den * W.a₂.den * W.a₄.den * W.a₆.den, by unfold D; ring⟩
  have hd₄ : W.a₄.den ∣ D := ⟨W.a₁.den * W.a₂.den * W.a₃.den * W.a₆.den, by unfold D; ring⟩
  have hd₆ : W.a₆.den ∣ D := ⟨W.a₁.den * W.a₂.den * W.a₃.den * W.a₄.den, by unfold D; ring⟩
  obtain ⟨a₁, ha₁⟩ := int_mul_den_pow W.a₁ hd₁ 0
  obtain ⟨a₂, ha₂⟩ := int_mul_den_pow W.a₂ hd₂ 1
  obtain ⟨a₃, ha₃⟩ := int_mul_den_pow W.a₃ hd₃ 2
  obtain ⟨a₄, ha₄⟩ := int_mul_den_pow W.a₄ hd₄ 3
  obtain ⟨a₆, ha₆⟩ := int_mul_den_pow W.a₆ hd₆ 5
  refine ⟨⟨a₁, a₂, a₃, a₄, a₆⟩, C, ?_⟩
  ext <;> simp [baseChange, variableChange_def, C, ha₁, ha₂, ha₃, ha₄, ha₆]

/-- The absolute discriminants of integral equations related by rational variable changes. -/
def integralDiscriminants (E : RationalCurve) : Set ℕ :=
  {n | ∃ V : WeierstrassCurve ℤ, ∃ C : VariableChange ℚ,
    C • E.val = V.baseChange ℚ ∧ V.Δ.natAbs = n}

theorem integralDiscriminants_nonempty (E : RationalCurve) :
    (integralDiscriminants E).Nonempty := by
  obtain ⟨V, C, h⟩ := exists_integral_rational_model E.val
  exact ⟨V.Δ.natAbs, V, C, h, rfl⟩

/-- The least absolute discriminant among globally integral equations. -/
noncomputable def leastIntegralDiscriminant (E : RationalCurve) : ℕ :=
  sInf (integralDiscriminants E)

theorem leastIntegralDiscriminant_mem (E : RationalCurve) :
    leastIntegralDiscriminant E ∈ integralDiscriminants E :=
  Nat.sInf_mem (integralDiscriminants_nonempty E)

theorem leastIntegralDiscriminant_pos (E : RationalCurve) :
    0 < leastIntegralDiscriminant E := by
  obtain ⟨V, C, hC, hV⟩ := leastIntegralDiscriminant_mem E
  rw [← hV, Int.natAbs_pos]
  have h : (V.baseChange ℚ).Δ ≠ 0 := by
    rw [← hC, variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero 12 (Units.ne_zero C.u⁻¹)) E.property.isUnit.ne_zero
  intro h0
  exact h (by simp [baseChange, map_Δ, h0])

theorem leastIntegralDiscriminant_le (E : RationalCurve) (V : WeierstrassCurve ℤ)
    (C : VariableChange ℚ) (hC : C • E.val = V.baseChange ℚ) :
    leastIntegralDiscriminant E ≤ V.Δ.natAbs :=
  Nat.sInf_le ⟨V, C, hC, rfl⟩

/-- Minimal-discriminant comparison using the actual integral Frey twist equation. -/
theorem leastIntegralDiscriminant_freyTwist_le (t : AbcTriple) (d : ℤ) (hd : d ≠ 0) :
    (leastIntegralDiscriminant (twistAt (freyCurve t) d) : ℝ) ≤
      |((twistAt (freyCurve t) d).val.Δ : ℝ)| := by
  have h0 := leastIntegralDiscriminant_le (twistAt (freyCurve t) d)
    (freyTwistIntegralModel t d) 1 (by rw [one_smul, freyTwistIntegralModel_baseChange t d hd])
  rw [← freyTwistIntegralModel_baseChange t d hd, baseChange, map_Δ]
  have hc : ((algebraMap ℤ ℚ) (freyTwistIntegralModel t d).Δ : ℝ) =
      ((freyTwistIntegralModel t d).Δ : ℝ) := rfl
  rw [hc, ← Int.cast_abs, ← Nat.cast_natAbs]
  exact_mod_cast h0

/-- The displayed Frey twist has absolute discriminant at most `16 (|d|c)^6`. -/
theorem freyTwist_discriminant_le (t : AbcTriple) (d : ℤ) (hd : d ≠ 0) :
    |((twistAt (freyCurve t) d).val.Δ : ℝ)| ≤
      16 * ((d.natAbs : ℝ) * (t.c : ℝ)) ^ (6 : ℕ) := by
  rw [twistAt_of_ne_zero _ hd]
  have hΔ := congrArg (fun x : ℚ => (x : ℝ)) (freyTwist_discriminant t d hd)
  push_cast at hΔ
  rw [hΔ]
  have habs : (d.natAbs : ℝ) = |(d : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hd6 : (d : ℝ) ^ (6 : ℕ) = (d.natAbs : ℝ) ^ (6 : ℕ) := by
    rw [habs]
    simp only [show (6 : ℕ) = 2 * 3 by decide, pow_mul, sq_abs]
  rw [hd6, abs_of_nonneg (by positivity)]
  have hadd := t.add_eq
  have ha : (t.a : ℝ) ≤ t.c := by exact_mod_cast (show t.a ≤ t.c by omega)
  have hb : (t.b : ℝ) ≤ t.c := by exact_mod_cast (show t.b ≤ t.c by omega)
  calc
    16 * (d.natAbs : ℝ) ^ (6 : ℕ) * ((t.a : ℝ) * (t.b : ℝ) * (t.c : ℝ)) ^ (2 : ℕ) ≤
        16 * (d.natAbs : ℝ) ^ (6 : ℕ) * ((t.c : ℝ) * (t.c : ℝ) * (t.c : ℝ)) ^ (2 : ℕ) := by
          gcongr
    _ = _ := by ring

theorem leastIntegralDiscriminant_freyTwist_uniform (t : AbcTriple) (d : ℤ) (hd : d ≠ 0) :
    (leastIntegralDiscriminant (twistAt (freyCurve t) d) : ℝ) ≤
      16 * ((d.natAbs : ℝ) * (t.c : ℝ)) ^ (6 : ℕ) :=
  (leastIntegralDiscriminant_freyTwist_le t d hd).trans (freyTwist_discriminant_le t d hd)

section Local

open IsDedekindDomain.HeightOneSpectrum

variable (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

local notation "v" => valuation K (IsDiscreteValuationRing.maximalIdeal R)

/-- An integral model with unit discriminant is already minimal. -/
theorem isMinimal_of_unit_discriminant (W : WeierstrassCurve K) [IsIntegral R W]
    (hΔ : v W.Δ = 1) : IsMinimal R W := by
  constructor
  refine ⟨by simpa, ?_⟩
  intro C hC _
  have hvC : v (C • W).Δ ≤ 1 := by
    obtain ⟨a, ha⟩ := Δ_integral_of_isIntegral R (C • W)
    rw [← ha]
    exact valuation_le_one _ _
  apply Subtype.coe_le_coe.mp
  simp only [valuation_Δ_aux_eq_of_isIntegral, one_smul, hΔ]
  exact hvC

/-- An integral model with unit fourth invariant is already minimal. -/
theorem isMinimal_of_unit_c₄ (W : WeierstrassCurve K) [IsIntegral R W]
    (hc : v W.c₄ = 1) : IsMinimal R W := by
  constructor
  refine ⟨by simpa, ?_⟩
  intro C hC _
  have hvC : v (C • W).c₄ ≤ 1 := by
    rw [← integralModel_c₄_eq R (C • W)]
    exact valuation_le_one _ _
  rw [variableChange_c₄, map_mul, map_pow, hc, mul_one] at hvC
  have hu : v (↑(C.u⁻¹) : K) ≤ 1 := by
    by_contra! hh
    exact (not_lt_of_ge hvC) (one_lt_pow₀ (n := 4) hh (by decide))
  apply Subtype.coe_le_coe.mp
  simp only [valuation_Δ_aux_eq_of_isIntegral, one_smul, variableChange_Δ, map_mul, map_pow]
  exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hu)

end Local

section OddPrimes

open IsDedekindDomain.HeightOneSpectrum

variable {p : ℕ} [Fact p.Prime]

private theorem zmod_two_ne_zero (h₂ : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hp : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  exact h₂ (((Nat.dvd_prime Nat.prime_two).mp hp).resolve_left (Fact.out : p.Prime).ne_one)

private theorem zmod_sixteen_ne_zero (h₂ : p ≠ 2) : (16 : ZMod p) ≠ 0 := by
  rw [show (16 : ZMod p) = 2 ^ 4 by norm_num]
  exact pow_ne_zero _ (zmod_two_ne_zero h₂)

private theorem prime_ne_zero_other {a b : ℕ} (hab : a.Coprime b) (ha : p ∣ a) :
    (b : ZMod p) ≠ 0 := by
  intro h
  have hb := (ZMod.natCast_eq_zero_iff b p).mp h
  exact (Fact.out : p.Prime).not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd ha hb)

/-- At an odd prime unramified in the twist, the Frey discriminant vanishes precisely at
the primes dividing `abc`. -/
theorem freyTwist_Δ_zmod_eq_zero (t : AbcTriple) (d : ℤ) (h₂ : p ≠ 2)
    (hd : (d : ZMod p) ≠ 0) :
    ((freyTwistIntegralModel t d).Δ : ZMod p) = 0 ↔ p ∣ t.a * t.b * t.c := by
  rw [freyTwistIntegralModel_Δ]
  push_cast
  simp only [mul_eq_zero, pow_eq_zero_iff', zmod_sixteen_ne_zero h₂, hd, false_or,
    ZMod.natCast_eq_zero_iff, Nat.Prime.dvd_mul (Fact.out : p.Prime)]
  tauto

/-- At a prime dividing `abc`, the untwisted Frey fourth invariant is a unit
after reduction at that prime, provided it is odd. -/
theorem freyTwist_c₄_zmod_ne_zero (t : AbcTriple) (d : ℤ) (h₂ : p ≠ 2)
    (hd : (d : ZMod p) ≠ 0) (habc : p ∣ t.a * t.b * t.c) :
    ((freyTwistIntegralModel t d).c₄ : ZMod p) ≠ 0 := by
  rw [freyTwistIntegralModel_c₄]
  push_cast
  apply mul_ne_zero (mul_ne_zero (zmod_sixteen_ne_zero h₂) (pow_ne_zero _ hd))
  rcases (Fact.out : p.Prime).dvd_mul.mp habc with hab | hc
  · rcases (Fact.out : p.Prime).dvd_mul.mp hab with ha | hb
    · rw [(ZMod.natCast_eq_zero_iff _ _).mpr ha]
      simpa using pow_ne_zero 2 (prime_ne_zero_other t.coprime_ab ha)
    · rw [(ZMod.natCast_eq_zero_iff _ _).mpr hb]
      simpa using pow_ne_zero 2 (prime_ne_zero_other t.coprime_ab.symm hb)
  · have hs : (t.a : ZMod p) + t.b = 0 := by
      rw [← Nat.cast_add, t.add_eq]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hc
    have hb : (t.b : ZMod p) = -(t.a : ZMod p) := eq_neg_of_add_eq_zero_right hs
    rw [hb]
    convert pow_ne_zero 2 (prime_ne_zero_other t.coprime_ac.symm hc) using 1
    ring

private lemma padic_val_eq_one_iff (x : ℤ) :
    valuation ℚ_[p] (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (x : ℚ_[p]) = 1 ↔
      (x : ZMod p) ≠ 0 := by
  change valuation ℚ_[p] (IsDiscreteValuationRing.maximalIdeal ℤ_[p])
    (algebraMap ℤ_[p] ℚ_[p] (x : ℤ_[p])) = 1 ↔ _
  rw [valuation_eq_one_iff_notMem]
  change (x : ℤ_[p]) ∉ IsLocalRing.maximalIdeal ℤ_[p] ↔ _
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_intCast]

private lemma padic_val_lt_one_iff (x : ℤ) :
    valuation ℚ_[p] (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (x : ℚ_[p]) < 1 ↔
      (x : ZMod p) = 0 := by
  change valuation ℚ_[p] (IsDiscreteValuationRing.maximalIdeal ℤ_[p])
    (algebraMap ℤ_[p] ℚ_[p] (x : ℤ_[p])) < 1 ↔ _
  rw [valuation_lt_one_iff_mem]
  change (x : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] ↔ _
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_intCast]

private instance freyTwist_padic_integral (t : AbcTriple) (d : ℤ) :
    IsIntegral ℤ_[p] ((freyTwistIntegralModel t d).baseChange ℚ_[p]) := by
  refine ⟨(freyTwistIntegralModel t d).baseChange ℤ_[p], ?_⟩
  ext
  all_goals simp [baseChange]

/-- Outside the primes dividing `2dabc`, the integral Frey twist has good reduction. -/
theorem freyTwist_hasGoodReduction (t : AbcTriple) (d : ℤ) (h₂ : p ≠ 2)
    (hd : (d : ZMod p) ≠ 0) (habc : ¬p ∣ t.a * t.b * t.c) :
    HasGoodReduction ℤ_[p] ((freyTwistIntegralModel t d).baseChange ℚ_[p]) := by
  have hΔ : valuation ℚ_[p] (IsDiscreteValuationRing.maximalIdeal ℤ_[p])
      ((freyTwistIntegralModel t d).baseChange ℚ_[p]).Δ = 1 := by
    rw [baseChange, map_Δ]
    exact (padic_val_eq_one_iff _).mpr ((freyTwist_Δ_zmod_eq_zero t d h₂ hd).not.2 habc)
  exact
    { toIsMinimal := isMinimal_of_unit_discriminant ℤ_[p] ℚ_[p] _ hΔ
      goodReduction := hΔ }

/-- The integral Frey twist has multiplicative reduction at odd primes dividing `abc`
which are unramified in the twist. -/
theorem freyTwist_hasMultiplicativeReduction (t : AbcTriple) (d : ℤ) (h₂ : p ≠ 2)
    (hd : (d : ZMod p) ≠ 0) (habc : p ∣ t.a * t.b * t.c) :
    HasMultiplicativeReduction ℤ_[p] ((freyTwistIntegralModel t d).baseChange ℚ_[p]) := by
  have hΔ : valuation ℚ_[p] (IsDiscreteValuationRing.maximalIdeal ℤ_[p])
      ((freyTwistIntegralModel t d).baseChange ℚ_[p]).Δ < 1 := by
    rw [baseChange, map_Δ]
    exact (padic_val_lt_one_iff _).mpr ((freyTwist_Δ_zmod_eq_zero t d h₂ hd).2 habc)
  have hc : valuation ℚ_[p] (IsDiscreteValuationRing.maximalIdeal ℤ_[p])
      ((freyTwistIntegralModel t d).baseChange ℚ_[p]).c₄ = 1 := by
    rw [baseChange, map_c₄]
    exact (padic_val_eq_one_iff _).mpr (freyTwist_c₄_zmod_ne_zero t d h₂ hd habc)
  exact
    { toIsMinimal := isMinimal_of_unit_c₄ ℤ_[p] ℚ_[p] _ hc
      badReduction := hΔ
      multiplicativeReduction := hc }

end OddPrimes

/-- A local Tamagawa bound by four times the discriminant exponent yields the
subpolynomial global estimate needed in §4.1. -/
theorem tamagawaProduct_le_of_local_bounds {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (c : ℕ → ℕ), n ≠ 0 →
      (∀ p ∈ n.primeFactors, c p ≤ 4 * n.factorization p) →
      (↑(∏ p ∈ n.primeFactors, c p) : ℝ) ≤ C * (n : ℝ) ^ δ := by
  obtain ⟨C, hC, H⟩ := cardDivisors_le_rpow (δ := δ / 2) (by positivity)
  refine ⟨C ^ 2, by positivity, fun n c hn hc => ?_⟩
  calc
    _ = ∏ p ∈ n.primeFactors, (c p : ℝ) := by simp only [Nat.cast_prod]
    _ ≤ ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) ^ 2 := by
      apply Finset.prod_le_prod₀ (fun p _ => Nat.cast_nonneg (c p))
      intro p hp
      have h : (c p : ℝ) ≤ 4 * n.factorization p := by exact_mod_cast hc p hp
      nlinarith [sq_nonneg ((n.factorization p : ℝ) - 1)]
    _ = (n.divisors.card : ℝ) ^ 2 := by
      rw [Nat.card_divisors hn, Nat.cast_prod, Finset.prod_pow]
      simp only [Nat.cast_add, Nat.cast_one]
    _ ≤ (C * (n : ℝ) ^ (δ / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) (H n) 2
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
      congr 2
      ring

end AbcLFunctions
