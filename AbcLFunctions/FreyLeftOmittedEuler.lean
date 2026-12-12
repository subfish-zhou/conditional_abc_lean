import AbcLFunctions.BadEulerReflectionBound
import AbcLFunctions.RankinOuterElliptic
import AbcLFunctions.FreyReflectionConductor

namespace AbcLFunctions
open Complex DirichletSide
open scoped BigOperators
noncomputable section

/-- A uniform archimedean norm bound on the Euler quotient at the place
over two, including good reduction, throughout the strip used in §4.2. -/
theorem two_euler_reflection_quotient_le (E : RationalCurve) (v : RationalEulerPlace)
    (hp : rationalPlacePrime v = 2) {w : ℂ} (hlo : -(1/2 : ℝ) ≤ w.re) (hhi : w.re ≤ 0) :
    let f := fun z : ℂ => (rationalPlacePolynomial E v).eval₂ (Int.castRingHom ℂ)
      ((rationalPlacePrime v : ℂ)^(-z))
    ‖f (w+1/2) / f (1-w+1/2)‖ ≤ 28 := by
  by_cases hg : rationalPlaceGoodAt E v
  · dsimp only
    have hd := norm_rationalPlacePolynomial_eval_lower_of_hasse finiteFieldHasseBound E v
      (a := 3/2) (by norm_num) (z := 1-w+1/2) (by simp; linarith)
    rw [hp] at hd ⊢
    rw [show (1-(↑(2:ℕ):ℝ)^(1/2-3/2:ℝ))^2 = 1/4 by norm_num] at hd
    let u := (2 : ℂ)^(-(w+1/2))
    have hu : ‖u‖ ≤ 1 := by
      change ‖((2 : ℕ) : ℂ)^(-(w+1/2))‖ ≤ 1
      rw [Complex.norm_natCast_cpow_of_pos (by decide : 0 < (2 : ℕ))]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp; linarith)
    have hpoly : rationalPlacePolynomial E v = 1 -
        Polynomial.C (E.val.LFunction (rationalPlacePrime v))*Polynomial.X +
        Polynomial.C (rationalPlacePrime v : ℤ)*Polynomial.X^2 := by
      rw [rationalLFunction_prime_of_goodReduction E v hg]
      unfold rationalPlacePolynomial WeierstrassCurve.localPolynomial
      unfold rationalPlaceGoodAt at hg
      rw [ite_eq_left hg, rationalPlace_residue_card]
    rw [hp] at hpoly
    have htrace : ‖(E.val.LFunction 2 : ℂ)‖ ≤ 4 := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
      have ht := rationalLFunction_prime_sq_le E Nat.prime_two
      norm_num at ht
      nlinarith [sq_abs ((E.val.LFunction 2) : ℝ), sq_nonneg (|(E.val.LFunction 2 : ℝ)|-4)]
    have hlin : ‖(E.val.LFunction 2 : ℂ)*u‖ ≤ 4 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hu).trans htrace
    have hquad : ‖(2 : ℂ)*u^2‖ ≤ 2 := by
      rw [norm_mul, norm_pow]
      simpa using mul_le_mul_of_nonneg_left (show ‖u‖^2 ≤ 1 from pow_le_one₀ (norm_nonneg _) hu)
        (by norm_num : 0 ≤ (2:ℝ))
    have hn : ‖(rationalPlacePolynomial E v).eval₂ (Int.castRingHom ℂ) u‖ ≤ 7 := by
      rw [hpoly]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
        Polynomial.eval₂_one, Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_pow,
        Int.coe_castRingHom, Nat.cast_ofNat, Int.cast_ofNat]
      have h := norm_sub_le (1:ℂ) ((E.val.LFunction 2:ℂ)*u)
      rw [norm_one] at h
      exact (norm_add_le _ _).trans (by linarith)
    rw [norm_div]
    apply (div_le_iff₀ (by linarith : 0 < ‖(rationalPlacePolynomial E v).eval₂ (Int.castRingHom ℂ)
      ((2:ℂ)^(-(1-w+1/2)))‖)).mpr
    change ‖(rationalPlacePolynomial E v).eval₂ _ u‖ ≤ _
    linarith
  · exact (bad_euler_reflection_quotient_le_four E v hg hlo hhi).trans (by norm_num)

/-- On the left strip, the complete product of the removed elliptic factors
costs only an arbitrarily small power of the base Frey conductor. -/
theorem frey_omitted_euler_left_subpower {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (t : AbcTriple) (d : ℤ), SquarefreeTwist d →
    ∀ w : ℂ, -(1/2 : ℝ) ≤ w.re → w.re ≤ 0 →
    let N := curveAlgorithmicConductor (freyCurve t)
    let W := twistAt (freyCurve t) d
    ‖rationalOmittedPolynomialProduct W (2*N) (w+1/2) /
      rationalOmittedPolynomialProduct W (2*N) (1-w+1/2)‖ ≤ K*(N:ℝ)^δ := by
  classical
  obtain ⟨c,hc,H⟩ := primeFactorProduct_lower (b := 28) hδ (by norm_num)
  refine ⟨c⁻¹*(2:ℝ)^δ, by positivity, fun t d hd w hlo hhi => ?_⟩
  let N := curveAlgorithmicConductor (freyCurve t)
  let M := 2*N
  let W := twistAt (freyCurve t) d
  have hM : 0 < M := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero _))
  have hb := H M hM M.primeFactors (fun _ hp => hp) (fun _ => (28:ℝ)⁻¹) (by simp)
  rw [Finset.prod_const] at hb
  have hinv := inv_anti₀ (mul_pos hc (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hM) _)) hb
  rw [inv_pow, inv_inv, mul_inv_rev, Real.rpow_neg (Nat.cast_nonneg M), inv_inv, mul_comm] at hinv
  have hcM : (rationalOmittedPlaces M).card ≤ M.primeFactors.card := by
    apply Finset.card_le_card_of_injOn rationalPlacePrime
    · intro v hv
      exact mem_rationalOmittedPlaces.mp hv
    · exact rationalPlacePrime_injective.injOn
  change ‖rationalOmittedPolynomialProduct W M (w+1/2) / rationalOmittedPolynomialProduct W M
    (1-w+1/2)‖ ≤ _
  rw [rationalOmittedPolynomialProduct, rationalOmittedPolynomialProduct, ← Finset.prod_div_distrib, norm_prod]
  calc
    _ ≤ ∏ _v ∈ rationalOmittedPlaces M, (28:ℝ) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro v hv
      by_cases hp : rationalPlacePrime v = 2
      · exact two_euler_reflection_quotient_le W v hp hlo hhi
      · have hN : rationalPlacePrime v ∣ N := ((rationalPlacePrime_prime v).dvd_mul.mp
            (Nat.dvd_of_mem_primeFactors (mem_rationalOmittedPlaces.mp hv))).resolve_left
            (fun h => hp ((Nat.prime_dvd_prime_iff_eq (rationalPlacePrime_prime v) Nat.prime_two).mp h))
        exact (bad_euler_reflection_quotient_le_four W v (frey_bad_place_of_squarefree_twist t hd v hp hN)
          hlo hhi).trans (by norm_num)
    _ ≤ (28:ℝ)^M.primeFactors.card := by
      rw [Finset.prod_const]
      exact pow_le_pow_right₀ (by norm_num) hcM
    _ ≤ _ := hinv
    _ = _ := by rw [show (M:ℝ) = 2*(N:ℝ) by simp [M], Real.mul_rpow (by norm_num) (Nat.cast_nonneg _), mul_assoc]

/-- The omitted Euler quotient in every actual elliptic matrix entry of the
Frey family is subpower, uniformly in both the character and the class. -/
theorem frey_paper_entry_omitted_euler_left (F : TateLevelFrickeForms) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (t : AbcTriple)
      (ξ : ProjectionChar (CurveResidueClasses F.bsdInvariants (freyCurve t)))
      (C : CurveResidueClasses F.bsdInvariants (freyCurve t)) (w : ℂ),
      -(1/2 : ℝ) ≤ w.re → w.re ≤ 0 →
      let N := curveAlgorithmicConductor (freyCurve t)
      let W := twistAt (freyCurve t) ((F.paperReflectionClasses (freyCurve t)).representative ξ C)
      ‖rationalOmittedPolynomialProduct W (2*N) (w+1/2) /
        rationalOmittedPolynomialProduct W (2*N) (1-w+1/2)‖ ≤ K*(N:ℝ)^δ := by
  obtain ⟨K,hK,H⟩ := frey_omitted_euler_left_subpower hδ
  refine ⟨K,hK,fun t ξ C w hlo hhi => ?_⟩
  let χ := squareClassDirichletCharacter ξ
  let i := sectorRepresentative (I := F.bsdInvariants) (freyCurve t) (true,C)
  let κ := characterTwistParameter χ
  have hκ : Squarefree κ.natAbs := by
    change Squarefree (characterTwistParameter χ).natAbs
    rw [characterTwistParameter_natAbs]
    exact squarefree_squarefreePart _
  have hc := i.property.1.2.2.coprime_dvd_right
    (characterTwistParameter_abs_dvd_two_conductor (I := F.bsdInvariants) (freyCurve t) χ)
  have hd : SquarefreeTwist (κ*i.val.1) := by
    refine ⟨mul_ne_zero (Int.natAbs_ne_zero.mp hκ.ne_zero) i.property.1.1,?_⟩
    rw [Int.natAbs_mul, Nat.squarefree_mul hc.symm]
    exact ⟨hκ,i.property.1.2.1⟩
  exact H t _ hd w hlo hhi

end
end AbcLFunctions
