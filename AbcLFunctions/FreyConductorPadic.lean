import AbcLFunctions.FreyConductorExact
import CanonicalReductionBridge
import Mathlib.NumberTheory.Padics.Hensel

/-! The algorithmic conductor at two for twists by two-adic squares. -/

namespace AbcLFunctions

open WeierstrassCurve Polynomial

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The congruence class `1 mod 8` consists of squares in `ℚ₂`. -/
theorem padicTwo_isSquare_intCast_of_eight_dvd_sub_one {d : ℤ} (hd : (8 : ℤ) ∣ d - 1) :
    IsSquare (d : ℚ_[2]) := by
  obtain ⟨k, hk⟩ := hd
  let F : ℤ_[2][X] := X ^ 2 + X - C (2 * (k : ℤ_[2]))
  have hF : F.aeval (0 : ℤ_[2]) = -(2 * (k : ℤ_[2])) := by simp [F]
  have hF' : F.derivative.aeval (0 : ℤ_[2]) = 1 := by simp [F]
  have h2 : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := PadicInt.norm_p (p := 2)
  have hnorm : ‖F.aeval (0 : ℤ_[2])‖ < ‖F.derivative.aeval (0 : ℤ_[2])‖ ^ 2 := by
    rw [hF, hF', norm_neg, norm_one, one_pow, norm_mul, h2]
    have h := PadicInt.norm_le_one (k : ℤ_[2])
    norm_num at *
    linarith
  obtain ⟨z, hz, -⟩ := hensels_lemma hnorm
  have hroot : z ^ 2 + z = 2 * (k : ℤ_[2]) := by
    simpa [F, sub_eq_zero] using hz
  have hrootQ : (z : ℚ_[2]) ^ 2 + z = 2 * (k : ℚ_[2]) :=
    congrArg (fun x : ℤ_[2] => (x : ℚ_[2])) hroot
  have hkQ : (d : ℚ_[2]) - 1 = 8 * (k : ℚ_[2]) := by exact_mod_cast hk
  refine ⟨2 * (z : ℚ_[2]) + 1, ?_⟩
  linear_combination hkQ - 4 * hrootQ

/-- Twists whose parameters differ by a local square have equal local Ogg exponents. -/
theorem freyTwist_ogg_eq_of_ratio_isSquare_completion (t : AbcTriple) {d d' : ℤ}
    (hd : d ≠ 0) (hd' : d' ≠ 0) (v : RationalEulerPlace)
    (hsq : IsSquare ((d : v.adicCompletion ℚ) / (d' : v.adicCompletion ℚ))) :
    curveOggExponent (twistAt (freyCurve t) d) (rationalPlacePrime v) (rationalPlacePrime_prime v) =
      curveOggExponent (twistAt (freyCurve t) d') (rationalPlacePrime v) (rationalPlacePrime_prime v) := by
  let K := v.adicCompletion ℚ
  let R := v.adicCompletionIntegers ℚ
  let _ : Algebra ℚ K := IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion
    (NumberField.RingOfIntegers ℚ) ℚ v
  let E := twistAt (freyCurve t) d'
  let Ed := twistAt (freyCurve t) d
  let _ : E.val.IsElliptic := E.property
  let _ : Ed.val.IsElliptic := Ed.property
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  let _ : Finite (IsLocalRing.ResidueField R) :=
    Nat.finite_of_card_ne_zero ((rationalPlace_residue_card v).symm ▸
      (rationalPlacePrime_prime v).ne_zero)
  obtain ⟨u, hu⟩ := hsq
  have hdK : (d : K) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hd'K : (d' : K) ≠ 0 := Int.cast_ne_zero.mpr hd'
  have hu₀ : u ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hu
    exact (div_ne_zero hdK hd'K) hu
  let C : VariableChange K := ⟨Units.mk0 u hu₀, 0, 0, 0⟩
  have hC : C • Ed.val.baseChange K = E.val.baseChange K := by
    have hdmodel := congrArg (fun W : WeierstrassCurve ℚ => W.baseChange K)
      (freyTwistIntegralModel_baseChange t d hd)
    have hd'model := congrArg (fun W : WeierstrassCurve ℚ => W.baseChange K)
      (freyTwistIntegralModel_baseChange t d' hd')
    change C • (twistAt (freyCurve t) d).val.baseChange K =
      (twistAt (freyCurve t) d').val.baseChange K
    rw [← hdmodel, ← hd'model]
    have hu₂ : (d : K) = u ^ 2 * (d' : K) := by
      simpa only [pow_two] using (div_eq_iff hd'K).mp hu
    ext <;> simp [baseChange, WeierstrassCurve.map_map, freyTwistIntegralModel, C,
      variableChange_def, hu₂] <;>
      field_simp [hu₀]
  have hloc : (Ed.val.baseChange K).algorithmicOggExponent R =
      (E.val.baseChange K).algorithmicOggExponent R := by
    have h := algorithmicOggExponent_smul (R := R) C (Ed.val.baseChange K)
    have hC' : ∀ (U W : WeierstrassCurve K) [U.IsElliptic] [W.IsElliptic], U = W →
        U.algorithmicOggExponent R = W.algorithmicOggExponent R := by
      intro U W _ _ hUW
      subst W
      rfl
    exact h.symm.trans (hC' _ _ hC)
  exact (rationalPlace_algorithmicOggExponent_eq Ed v).symm.trans
    (hloc.trans (rationalPlace_algorithmicOggExponent_eq E v))

/-- A square twisting parameter in the adic completion at a prime preserves the local Ogg
exponent. -/
theorem freyTwist_ogg_eq_of_isSquare_completion (t : AbcTriple) {d : ℤ} (hd : d ≠ 0)
    (v : RationalEulerPlace) (hsq : IsSquare (d : v.adicCompletion ℚ)) :
    curveOggExponent (twistAt (freyCurve t) d) (rationalPlacePrime v) (rationalPlacePrime_prime v) =
      curveOggExponent (freyCurve t) (rationalPlacePrime v) (rationalPlacePrime_prime v) := by
  simpa only [freyTwist_one] using
    freyTwist_ogg_eq_of_ratio_isSquare_completion t hd (d' := 1) (by decide) v
      (by simpa only [Int.cast_one, div_one] using hsq)

private theorem eight_dvd_mul_sub_one_of_same_unit_class {d d' : ℤ}
    (hmod : d ≡ d' [ZMOD 8]) (hodd : ¬ (2 : ℤ) ∣ d') : (8 : ℤ) ∣ d * d' - 1 := by
  have hsq : (1 : ℤ) ≡ d' * d' [ZMOD 8] := by
    change 1 % 8 = (d' * d') % 8
    rw [Int.mul_emod]
    have hlo : 0 ≤ d' % 8 := Int.emod_nonneg _ (by decide)
    have hhi : d' % 8 < 8 := Int.emod_lt_of_pos _ (by decide)
    have hone : d' % 8 = 1 ∨ d' % 8 = 3 ∨ d' % 8 = 5 ∨ d' % 8 = 7 := by omega
    rcases hone with h | h | h | h <;> norm_num [h]
  exact (hsq.trans (hmod.mul_right d').symm).dvd

/-- Odd twisting parameters in the same residue class modulo eight give equal Tate conductor
exponents at two. -/
theorem freyTwist_ogg_at_two_eq_of_modEq (t : AbcTriple) {d d' : ℤ}
    (hd : d ≠ 0) (hd' : d' ≠ 0) (hmod : d ≡ d' [ZMOD 8]) (hodd : ¬(2 : ℤ) ∣ d') :
    curveOggExponent (twistAt (freyCurve t) d) 2 Nat.prime_two =
      curveOggExponent (twistAt (freyCurve t) d') 2 Nat.prime_two := by
  obtain ⟨v, hv⟩ := rationalPlacePrime_cover 2 Nat.prime_two
  let _ : Fact (rationalPlacePrime v).Prime := ⟨rationalPlacePrime_prime v⟩
  have hs (p : ℕ) [Fact p.Prime] (hp : p = 2) : IsSquare ((d * d' : ℤ) : ℚ_[p]) := by
    subst p
    exact padicTwo_isSquare_intCast_of_eight_dvd_sub_one
      (eight_dvd_mul_sub_one_of_same_unit_class hmod hodd)
  let e := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).symm.toRingEquiv
  have hprod : IsSquare ((d : v.adicCompletion ℚ) * (d' : v.adicCompletion ℚ)) := by
    simpa only [map_intCast, Int.cast_mul, map_mul] using IsSquare.map e (hs _ hv)
  have hratio : IsSquare ((d : v.adicCompletion ℚ) / (d' : v.adicCompletion ℚ)) := by
    obtain ⟨u, hu⟩ := hprod
    let _ : CharZero (v.adicCompletion ℚ) := charZero_of_injective_algebraMap
      (algebraMap ℚ (v.adicCompletion ℚ)).injective
    refine ⟨u / (d' : v.adicCompletion ℚ), ?_⟩
    have hd₀ : (d' : v.adicCompletion ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd'
    rw [div_mul_div_comm, ← hu]
    field_simp [hd₀]
  have h := freyTwist_ogg_eq_of_ratio_isSquare_completion t hd hd' v hratio
  simpa only [hv] using h

/-- For odd squarefree parameters in the same class modulo eight, the quotient of the
algorithmic conductor by the parameter squared depends only on which odd bad primes ramify. -/
theorem freyTwist_algorithmicConductor_mul_sq_eq_of_modEq (t : AbcTriple) {d d' : ℤ}
    (hd : SquarefreeTwist d) (hd' : SquarefreeTwist d') (hmod : d ≡ d' [ZMOD 8])
    (hodd : ¬(2 : ℤ) ∣ d')
    (hbad : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ t.a * t.b * t.c →
      (p ∣ d.natAbs ↔ p ∣ d'.natAbs)) :
    curveAlgorithmicConductor (twistAt (freyCurve t) d) * d'.natAbs ^ 2 =
      curveAlgorithmicConductor (twistAt (freyCurve t) d') * d.natAbs ^ 2 := by
  let N := curveAlgorithmicConductor (twistAt (freyCurve t) d)
  let N' := curveAlgorithmicConductor (twistAt (freyCurve t) d')
  have hN : N ≠ 0 := curveAlgorithmicConductor_ne_zero _
  have hN' : N' ≠ 0 := curveAlgorithmicConductor_ne_zero _
  have hnormd : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd.1
  have hnormd' : d'.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd'.1
  have hodd₀ : ¬ (2 : ℤ) ∣ d := by
    have h := hmod.dvd
    omega
  change N * d'.natAbs ^ 2 = N' * d.natAbs ^ 2
  apply Nat.factorization_inj (mul_ne_zero hN (pow_ne_zero 2 hnormd'))
    (mul_ne_zero hN' (pow_ne_zero 2 hnormd))
  ext p
  rw [Nat.factorization_mul hN (pow_ne_zero 2 hnormd'),
    Nat.factorization_mul hN' (pow_ne_zero 2 hnormd), Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply]
  by_cases hp : p.Prime
  · by_cases hp2 : p = 2
    · subst p
      rw [Nat.factorization_eq_zero_of_not_dvd (mt Int.natCast_dvd.mpr hodd),
        Nat.factorization_eq_zero_of_not_dvd (mt Int.natCast_dvd.mpr hodd₀)]
      simp only [smul_eq_mul, mul_zero, add_zero, N, N', curveAlgorithmicConductor_factorization _ hp]
      exact freyTwist_ogg_at_two_eq_of_modEq t hd.1 hd'.1 hmod hodd
    · change (curveAlgorithmicConductor (twistAt (freyCurve t) d)).factorization p + _ =
        (curveAlgorithmicConductor (twistAt (freyCurve t) d')).factorization p + _
      rw [freyTwist_algorithmicConductor_factorization_odd_general t hd.1 hd.2 hp hp2,
        freyTwist_algorithmicConductor_factorization_odd_general t hd'.1 hd'.2 hp hp2]
      have hcond : (p ∣ t.a * t.b * t.c ∧ ¬ p ∣ d.natAbs) ↔
          (p ∣ t.a * t.b * t.c ∧ ¬ p ∣ d'.natAbs) :=
        ⟨fun h => ⟨h.1, mt (hbad p hp hp2 h.1).mpr h.2⟩,
          fun h => ⟨h.1, mt (hbad p hp hp2 h.1).mp h.2⟩⟩
      rw [if_congr hcond rfl rfl]
      simp only [smul_eq_mul]
      ac_rfl
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Compatible twisting parameters share a positive integral conductor factor after removing
the square of each parameter. -/
theorem freyTwist_exists_common_algorithmicConductor_factor_of_modEq (t : AbcTriple) {d d' : ℤ}
    (hd : SquarefreeTwist d) (hd' : SquarefreeTwist d') (hmod : d ≡ d' [ZMOD 8])
    (hodd : ¬(2 : ℤ) ∣ d')
    (hbad : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ t.a * t.b * t.c →
      (p ∣ d.natAbs ↔ p ∣ d'.natAbs)) :
    ∃ Q : ℕ, 0 < Q ∧
      curveAlgorithmicConductor (twistAt (freyCurve t) d) = Q * d.natAbs ^ 2 ∧
      curveAlgorithmicConductor (twistAt (freyCurve t) d') = Q * d'.natAbs ^ 2 := by
  obtain ⟨Q, hQ⟩ := natAbs_sq_dvd_freyTwist_algorithmicConductor t hd'
  have hpos : 0 < Q := by
    apply Nat.pos_of_ne_zero
    intro h
    exact curveAlgorithmicConductor_ne_zero (twistAt (freyCurve t) d')
      (by rw [hQ, h, mul_zero])
  refine ⟨Q, hpos, ?_, by rw [hQ, mul_comm]⟩
  have h := freyTwist_algorithmicConductor_mul_sq_eq_of_modEq t hd hd' hmod hodd hbad
  rw [hQ] at h
  apply Nat.eq_of_mul_eq_mul_left (pow_pos (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hd'.1)) 2)
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h

/-- A coprime squarefree Frey twist in the class `1 mod 8` multiplies the algorithmic conductor
by the square of the twisting parameter. -/
theorem freyTwist_algorithmicConductor_eq_of_eight_dvd_sub_one (t : AbcTriple) {d : ℤ}
    (hd : TwistAdmissible (curveAlgorithmicConductor (freyCurve t)) d) (h8 : (8 : ℤ) ∣ d - 1) :
    curveAlgorithmicConductor (twistAt (freyCurve t) d) =
      curveAlgorithmicConductor (freyCurve t) * d.natAbs ^ 2 := by
  apply freyTwist_algorithmicConductor_eq_of_factorization_two t hd
  obtain ⟨v, hv⟩ := rationalPlacePrime_cover 2 Nat.prime_two
  let _ : Fact (rationalPlacePrime v).Prime := ⟨rationalPlacePrime_prime v⟩
  have hs (p : ℕ) [Fact p.Prime] (hp : p = 2) : IsSquare (d : ℚ_[p]) := by
    subst p
    exact padicTwo_isSquare_intCast_of_eight_dvd_sub_one h8
  let e := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).symm.toRingEquiv
  have hs' : IsSquare (d : v.adicCompletion ℚ) := by
    simpa only [map_intCast] using IsSquare.map e (hs _ hv)
  have h := freyTwist_ogg_eq_of_isSquare_completion t hd.1 v hs'
  have he := (curveAlgorithmicConductor_factorization (twistAt (freyCurve t) d)
    (rationalPlacePrime_prime v)).trans
    (h.trans (curveAlgorithmicConductor_factorization (freyCurve t) (rationalPlacePrime_prime v)).symm)
  simpa only [hv] using he

end AbcLFunctions
