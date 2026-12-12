import AbcLFunctions.EllipticSectorProjection
import AbcLFunctions.FreyConductorPadic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic

/-! The omitted Euler polynomials depend only on the local unit square class. -/

namespace AbcLFunctions

open WeierstrassCurve Polynomial IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

noncomputable section

theorem localPolynomial_smul_of_elliptic
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.IsElliptic] (C : VariableChange K) :
    (C • W).localPolynomial R = W.localPolynomial R := by
  obtain ⟨D, hD⟩ := exists_smul_minimal_eq_minimal R C W
  have hback : D⁻¹ • (C • W).minimal R = W.minimal R := by rw [← hD, inv_smul_smul]
  obtain ⟨D₀, hD₀⟩ := W.exists_smul_eq_minimal R
  let _ : (W.minimal R).IsElliptic := hD₀ ▸ inferInstance
  let _ : ((C • W).minimal R).IsElliptic := hD ▸ inferInstance
  have hgood := hasGoodReduction_minimal_smul_iff R C W
  have hsplit : ((C • W).minimal R).HasSplitMultiplicativeReduction R ↔
      (W.minimal R).HasSplitMultiplicativeReduction R :=
    ⟨HasSplitMultiplicativeReduction.of_isMinimal_smul R D⁻¹ hback,
      HasSplitMultiplicativeReduction.of_isMinimal_smul R D hD⟩
  have hmul : ((C • W).minimal R).HasMultiplicativeReduction R ↔
      (W.minimal R).HasMultiplicativeReduction R := by
    rw [hasMultiplicativeReduction_iff, hasMultiplicativeReduction_iff]
    have hmin : IsMinimal R (W.minimal R) := inferInstance
    have hmin' : IsMinimal R ((C • W).minimal R) := inferInstance
    simp only [valuation_Δ_minimal_smul, valuation_c₄_minimal_smul, hmin, hmin', true_and]
  obtain ⟨U, hU⟩ := exists_smul_reduction_eq_of_isMinimal_smul R D hD
  have hcount : Nat.card (((C • W).minimal R).reduction R).toAffine.Point =
      Nat.card ((W.minimal R).reduction R).toAffine.Point := by
    rw [← hU]
    exact Nat.card_congr (Affine.Point.equivVariableChange ((W.minimal R).reduction R) U)
  unfold localPolynomial
  rw [hgood, hsplit, hmul, hcount]

/-- Twist parameters whose ratio is a square in the completion give isomorphic local equations. -/
theorem twistAt_exists_local_variableChange (E : RationalCurve) {d d' : ℤ}
    (hd : d ≠ 0) (hd' : d' ≠ 0) (v : RationalEulerPlace)
    (hsq : IsSquare ((d : v.adicCompletion ℚ) / (d' : v.adicCompletion ℚ))) :
    ∃ C : VariableChange (v.adicCompletion ℚ),
      C • (twistAt E d).val.baseChange (v.adicCompletion ℚ) =
        (twistAt E d').val.baseChange (v.adicCompletion ℚ) := by
  let K := v.adicCompletion ℚ
  let _ : Algebra ℚ K := instAlgebraAdicCompletion (NumberField.RingOfIntegers ℚ) ℚ v
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  obtain ⟨u, hu⟩ := hsq
  have hdK : (d : K) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hd'K : (d' : K) ≠ 0 := Int.cast_ne_zero.mpr hd'
  have hu₀ : u ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hu
    exact (div_ne_zero hdK hd'K) hu
  have hu₂ : (d : K) = u ^ 2 * (d' : K) := by
    simpa only [pow_two] using (div_eq_iff hd'K).mp hu
  let C : VariableChange K := ⟨Units.mk0 u hu₀, 0, 0, 0⟩
  refine ⟨C, ?_⟩
  rw [twistAt_of_ne_zero E hd, twistAt_of_ne_zero E hd']
  change C • (twistModel E.val d).baseChange K = (twistModel E.val d').baseChange K
  ext <;> simp [baseChange, twistModel, variableChange_def, C, hu₂] <;>
    field_simp [hu₀]

/-- A local square ratio leaves the Euler polynomial at that place unchanged. -/
theorem rationalPlacePolynomial_twistAt_eq_of_ratio_isSquare (E : RationalCurve) {d d' : ℤ}
    (hd : d ≠ 0) (hd' : d' ≠ 0) (v : RationalEulerPlace)
    (hsq : IsSquare ((d : v.adicCompletion ℚ) / (d' : v.adicCompletion ℚ))) :
    rationalPlacePolynomial (twistAt E d) v = rationalPlacePolynomial (twistAt E d') v := by
  obtain ⟨C, hC⟩ := twistAt_exists_local_variableChange E hd hd' v hsq
  let _ : (twistAt E d).val.IsElliptic := (twistAt E d).property
  unfold rationalPlacePolynomial
  rw [← hC, localPolynomial_smul_of_elliptic]

theorem padic_isSquare_intCast_of_congr_square {p : ℕ} [hp : Fact p.Prime]
    (hodd : p ≠ 2) {D k : ℤ} (hD : ¬ (p : ℤ) ∣ D) (hmod : k ^ 2 ≡ D [ZMOD p]) :
    IsSquare (D : ℚ_[p]) := by
  have hk : ¬ (p : ℤ) ∣ k := by
    intro h
    exact hD (sub_add_cancel D (k ^ 2) ▸ dvd_add hmod.dvd (dvd_pow h (by decide)))
  have h₂ : ¬ (p : ℤ) ∣ (2 : ℤ) := by
    intro h
    exact hodd (Nat.le_antisymm (Nat.le_of_dvd (by decide) (by exact_mod_cast h)) hp.out.two_le)
  let F : ℤ_[p][X] := X ^ 2 - C (D : ℤ_[p])
  have hnF : ‖F.aeval (k : ℤ_[p])‖ < 1 := by
    have hdvd : (p : ℤ) ∣ k ^ 2 - D := hmod.symm.dvd
    simpa [F] using (PadicInt.norm_int_lt_one_iff_dvd (k ^ 2 - D)).mpr hdvd
  have hnorm {x : ℤ} (hx : ¬ (p : ℤ) ∣ x) : ‖(x : ℤ_[p])‖ = 1 :=
    le_antisymm (PadicInt.norm_le_one _) (le_of_not_gt (mt (PadicInt.norm_int_lt_one_iff_dvd _).mp hx))
  have hnF' : ‖F.derivative.aeval (k : ℤ_[p])‖ = 1 := by
    simp [F, derivative_pow, norm_mul, hnorm hk, show ‖(2 : ℤ_[p])‖ = 1 by simpa using hnorm h₂]
  obtain ⟨z, hz, -⟩ := hensels_lemma (show ‖F.aeval (k : ℤ_[p])‖ < ‖F.derivative.aeval (k : ℤ_[p])‖ ^ 2 by
    rwa [hnF', one_pow])
  have he : z ^ 2 = (D : ℤ_[p]) := by simpa [F, sub_eq_zero] using hz
  refine ⟨(z : ℚ_[p]), ?_⟩
  simpa [pow_two] using (congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) he).symm

private theorem int_product_congr_square_of_sector_eq {I : CurveInvariants} (E : RationalCurve)
    {i j : {x : ℤ × ℕ // SeriesIndex (I.conductor E) x}}
    (h : ellipticColumnSector E i = ellipticColumnSector E j) :
    ∃ k : ℤ, k ^ 2 ≡ i.val.1 * j.val.1 [ZMOD residueClassModulus I E] := by
  let m := residueClassModulus I E
  let a : (ZMod m)ˣ := ZMod.unitOfCoprime i.val.1.natAbs
    (DirichletSide.coprime_residueClassModulus E i.property.1.2.2)
  let b : (ZMod m)ˣ := ZMod.unitOfCoprime j.val.1.natAbs
    (DirichletSide.coprime_residueClassModulus E j.property.1.2.2)
  have hab : modUnitClass m a = modUnitClass m b := congrArg Prod.snd h
  have hc : modUnitClass m (a * b) = 1 := by
    rw [map_mul, hab, ← map_mul]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨b, by simp [pow_two]⟩
  obtain ⟨u, hu⟩ := (QuotientGroup.eq_one_iff (a * b)).mp hc
  change u ^ 2 = a * b at hu
  have hsign : decide (0 < i.val.1) = decide (0 < j.val.1) := congrArg Prod.fst h
  have hprod : 0 ≤ i.val.1 * j.val.1 := by
    by_cases hi : 0 < i.val.1
    · have hj : 0 < j.val.1 := by simpa [hi, eq_comm] using hsign
      exact mul_nonneg hi.le hj.le
    · have hj : ¬ 0 < j.val.1 := by simpa [hi, eq_comm] using hsign
      exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt hi) (le_of_not_gt hj)
  have hnat : (i.val.1.natAbs : ℤ) * (j.val.1.natAbs : ℤ) = i.val.1 * j.val.1 := by
    rw [← Int.natCast_mul, ← Int.natAbs_mul, Int.natAbs_of_nonneg hprod]
  let k : ℤ := (u : ZMod m).val
  refine ⟨k, (ZMod.intCast_eq_intCast_iff _ _ m).mp ?_⟩
  rw [← hnat]
  simpa [k, a, b] using congrArg (fun x : (ZMod m)ˣ => (x : ZMod m)) hu

private theorem padic_isSquare_product_of_sector_eq {I : CurveInvariants} (E : RationalCurve)
    {i j : {x : ℤ × ℕ // SeriesIndex (I.conductor E) x}}
    (h : ellipticColumnSector E i = ellipticColumnSector E j)
    (p : ℕ) [hp : Fact p.Prime] (hpN : p ∈ (2 * I.conductor E).primeFactors) :
    IsSquare ((i.val.1 * j.val.1 : ℤ) : ℚ_[p]) := by
  let D := i.val.1 * j.val.1
  obtain ⟨k, hk⟩ := int_product_congr_square_of_sector_eq E h
  have hdiv : 4 * p ∣ residueClassModulus I E := by
    unfold residueClassModulus
    by_cases h₂ : p = 2
    · subst p
      exact dvd_mul_right _ _
    have hN := (hp.out.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hpN)).resolve_left
      (fun h => h₂ ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h))
    exact Nat.mul_dvd_mul (by decide : 4 ∣ 8) (Finset.dvd_prod_of_mem id
      (Finset.mem_erase.mpr ⟨h₂, hp.out.mem_primeFactors hN (I.conductor_pos E).ne'⟩))
  have hnD : ¬ (p : ℤ) ∣ D := by
    have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
    intro hd
    rcases hp'.dvd_mul.mp hd with hi | hj
    · exact (hp.out.coprime_iff_not_dvd.mp (i.property.1.2.2.coprime_dvd_right
        (Nat.dvd_of_mem_primeFactors hpN)).symm) (Int.natCast_dvd.mp hi)
    · exact (hp.out.coprime_iff_not_dvd.mp (j.property.1.2.2.coprime_dvd_right
        (Nat.dvd_of_mem_primeFactors hpN)).symm) (Int.natCast_dvd.mp hj)
  by_cases h₂ : p = 2
  · subst p
    have h8 : k ^ 2 ≡ D [ZMOD 8] := hk.of_dvd (by exact_mod_cast hdiv)
    have hodd : ¬ (2 : ℤ) ∣ k := by
      intro h
      have hh := (h8.of_dvd (by decide : (2 : ℤ) ∣ 8)).dvd
      exact hnD (sub_add_cancel D (k ^ 2) ▸ dvd_add hh (dvd_pow h (by decide)))
    have hsq : (1 : ℤ) ≡ k ^ 2 [ZMOD 8] := by
      change 1 % 8 = (k ^ 2) % 8
      rw [pow_two, Int.mul_emod]
      have hkr : k % 8 = 1 ∨ k % 8 = 3 ∨ k % 8 = 5 ∨ k % 8 = 7 := by omega
      rcases hkr with h' | h' | h' | h' <;> norm_num [h']
    exact padicTwo_isSquare_intCast_of_eight_dvd_sub_one (hsq.trans h8).dvd
  have hpMod : p ∣ residueClassModulus I E := (dvd_mul_left p 4).trans hdiv
  exact padic_isSquare_intCast_of_congr_square h₂ hnD (hk.of_dvd (by exact_mod_cast hpMod))

/-- Parameters in the same sector have square ratio at each omitted Euler place. -/
theorem twistAt_ratio_isSquare_of_sector_eq {I : CurveInvariants}
    (E : RationalCurve) {i j : {x : ℤ × ℕ // SeriesIndex (I.conductor E) x}}
    (h : ellipticColumnSector E i = ellipticColumnSector E j)
    (v : RationalEulerPlace) (hv : v ∈ rationalOmittedPlaces (2 * I.conductor E)) :
    IsSquare ((i.val.1 : v.adicCompletion ℚ) / (j.val.1 : v.adicCompletion ℚ)) := by
  let p := rationalPlacePrime v
  let _ : Fact p.Prime := ⟨rationalPlacePrime_prime v⟩
  have hs := padic_isSquare_product_of_sector_eq E h p (mem_rationalOmittedPlaces.mp hv)
  let e := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).symm.toRingEquiv
  let K := v.adicCompletion ℚ
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have hprod : IsSquare ((i.val.1 : K) * (j.val.1 : K)) := by
    simpa only [Int.cast_mul, map_mul, map_intCast] using IsSquare.map e hs
  obtain ⟨u, hu⟩ := hprod
  have hj : (j.val.1 : K) ≠ 0 := Int.cast_ne_zero.mpr j.property.1.1
  refine ⟨u / (j.val.1 : K), ?_⟩
  rw [div_mul_div_comm, ← hu]
  field_simp [hj]

/-- The actual omitted Euler product is identical for two indices in the same sector. -/
theorem rationalOmittedPolynomialProduct_twistAt_eq_of_sector_eq {I : CurveInvariants}
    (E : RationalCurve) {i j : {x : ℤ × ℕ // SeriesIndex (I.conductor E) x}}
    (h : ellipticColumnSector E i = ellipticColumnSector E j) :
    rationalOmittedPolynomialProduct (twistAt E i.val.1) (2 * I.conductor E) =
      rationalOmittedPolynomialProduct (twistAt E j.val.1) (2 * I.conductor E) := by
  funext s
  unfold rationalOmittedPolynomialProduct
  apply Finset.prod_congr rfl
  intro v hv
  rw [rationalPlacePolynomial_twistAt_eq_of_ratio_isSquare E i.property.1.1 j.property.1.1 v
    (twistAt_ratio_isSquare_of_sector_eq E h v hv)]

end

end AbcLFunctions
