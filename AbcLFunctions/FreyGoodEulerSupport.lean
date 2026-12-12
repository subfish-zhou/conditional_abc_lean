import AbcLFunctions.TwistEulerCoefficients

namespace AbcLFunctions

open WeierstrassCurve IsDedekindDomain.HeightOneSpectrum IsDiscreteValuationRing

noncomputable section

/-- At a canonical odd Euler place outside `abc`, the Frey curve has good reduction. -/
theorem rationalPlaceGoodAt_frey_of_not_dvd (t : AbcTriple) (v : RationalEulerPlace)
    (hodd : rationalPlacePrime v ≠ 2) (hprod : ¬ rationalPlacePrime v ∣ t.a * t.b * t.c) :
    rationalPlaceGoodAt (freyCurve t) v := by
  let p := rationalPlacePrime v
  let _ : Fact p.Prime := ⟨rationalPlacePrime_prime v⟩
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let M := freyTwistIntegralModel t 1
  let W := (freyCurve t).val.baseChange K
  let w := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have hM : M.baseChange ℚ = (freyCurve t).val := by
    ext <;> simp [M, freyTwistIntegralModel, freyCurve, freyModel, baseChange]
  have hW : (M.baseChange R).baseChange K = W := by
    change (M.baseChange R).baseChange K = (freyCurve t).val.baseChange K
    rw [← hM]
    simp only [baseChange, map_map]
    exact congrArg M.map (RingHom.ext_int _ _)
  let _ : IsIntegral R W := ⟨⟨M.baseChange R, hW.symm⟩⟩
  have hndvd : ¬(p : ℤ) ∣ M.Δ := by
    intro h
    have hzero : ((freyTwistIntegralModel t 1).Δ : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    exact hprod ((freyTwist_Δ_zmod_eq_zero t 1 hodd (by simp)).mp hzero)
  have hΔR : IsUnit (M.Δ : R) := canonicalInt_isUnit_of_not_dvd v M.Δ hndvd
  have hΔW : w W.Δ = 1 := by
    rw [← hW, baseChange, map_Δ, baseChange, map_Δ]
    change w (algebraMap R K (M.Δ : R)) = 1
    simpa only [hΔR.unit_spec] using valuation_algebraMap_unit R K hΔR.unit
  let _ : IsMinimal R W := isMinimal_of_unit_discriminant R K W hΔW
  have hd : W.Δ ≠ 0 := fun hz => by simp [w, hz] at hΔW
  let C := (W.exists_isMinimal R).choose
  have hC : C • W = W.minimal R := rfl
  have hu : w (C.u : K) = 1 := minimal_variableChange_unit R K hC hd
  change (W.minimal R).HasGoodReduction R
  refine ⟨?_⟩
  change w (W.minimal R).Δ = 1
  rw [← hC, variableChange_Δ, map_mul, map_pow, Units.val_inv_eq_inv_val, map_inv₀,
    hu, inv_one, one_pow, one_mul, hΔW]

/-- If every odd prime divisor of `abc` divides the proposed Frey conductor, the Euler places
retained in the incomplete series are good places of the original Frey curve. -/
theorem rationalPlaceGoodAt_frey_of_rad_dvd_twice (t : AbcTriple) {N : ℕ}
    (hN : t.rad ∣ 2 * N) (v : RationalEulerPlace) (hv : (rationalPlacePrime v).Coprime (2 * N)) :
    rationalPlaceGoodAt (freyCurve t) v := by
  have hp := rationalPlacePrime_prime v
  have hn := hp.coprime_iff_not_dvd.mp hv
  refine rationalPlaceGoodAt_frey_of_not_dvd t v (fun he => hn (he.symm ▸ dvd_mul_right 2 N)) ?_
  intro hpProd
  have h := (UniqueFactorizationMonoid.dvd_radical_iff_of_irreducible hp
    (mul_ne_zero (mul_ne_zero t.a_pos.ne' t.b_pos.ne') t.c_pos.ne')).mpr hpProd
  exact hn (h.trans hN)


end

end AbcLFunctions
