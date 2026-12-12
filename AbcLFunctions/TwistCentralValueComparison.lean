import AbcLFunctions.FrickeTwistFormOrder
import AbcLFunctions.EulerBounds

namespace AbcLFunctions
open UpperHalfPlane DirichletSide
open scoped MatrixGroups ModularForm
noncomputable section

private theorem weighted_polynomial_at_one (E : RationalCurve) (v : RationalEulerPlace)
    (a : ℂ) (ha : ‖a‖ ≤ 1) :
    ‖(rationalPlacePolynomial E v).eval₂ (Int.castRingHom ℂ)
      (a * (rationalPlacePrime v : ℂ)^(-(1:ℂ)))‖ ≤ 4 := by
  let p := rationalPlacePrime v
  let u := a * (p:ℂ)^(-(1:ℂ))
  have hp := rationalPlacePrime_prime v
  have hp₁ : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_le
  have hp₀ := zero_lt_one.trans_le hp₁
  have hu : ‖u‖ ≤ (p:ℝ)⁻¹ := by
    simp only [u,Complex.cpow_neg,Complex.cpow_one,norm_mul,norm_inv,Complex.norm_natCast]
    exact mul_le_of_le_one_left (by positivity) ha
  have hu₁ : ‖u‖ ≤ 1 := hu.trans (inv_le_one_of_one_le₀ hp₁)
  change ‖(rationalPlacePolynomial E v).eval₂ _ u‖ ≤ 4
  by_cases hg : rationalPlaceGoodAt E v
  · have hpoly : rationalPlacePolynomial E v =
        1 - Polynomial.C (E.val.LFunction p)*Polynomial.X + Polynomial.C (p:ℤ)*Polynomial.X^2 := by
      rw [rationalLFunction_prime_of_goodReduction E v hg]
      unfold rationalPlacePolynomial WeierstrassCurve.localPolynomial
      unfold rationalPlaceGoodAt at hg
      rw [ite_eq_left hg,rationalPlace_residue_card]
    have ht : ‖(E.val.LFunction p:ℂ)‖ ≤ 2*(p:ℝ) := by
      rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
      nlinarith [rationalLFunction_prime_sq_le E hp,sq_abs (E.val.LFunction p:ℝ),
        mul_nonneg hp₀.le (sub_nonneg.mpr hp₁),sq_nonneg (|(E.val.LFunction p:ℝ)| - 2*p)]
    have hlin : ‖(E.val.LFunction p:ℂ)*u‖ ≤ 2 := by
      rw [norm_mul]
      exact (mul_le_mul ht hu (norm_nonneg _) (by positivity)).trans_eq (by field_simp)
    have hquad : ‖(p:ℂ)*u^2‖ ≤ 1 := by
      rw [norm_mul,Complex.norm_natCast,norm_pow,pow_two]
      have h := mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (norm_nonneg _) hu₁).trans hu) hp₀.le
      simpa [hp₀.ne'] using h
    rw [hpoly]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_one,
      Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_pow, Int.coe_castRingHom, Int.cast_natCast]
    have h := norm_sub_le (1:ℂ) ((E.val.LFunction p:ℂ)*u)
    rw [norm_one] at h
    exact (norm_add_le _ _).trans (by linarith)
  · unfold rationalPlacePolynomial WeierstrassCurve.localPolynomial
    unfold rationalPlaceGoodAt at hg
    rw [ite_eq_right hg]
    split_ifs <;> simp only [Polynomial.eval₂_add,Polynomial.eval₂_sub,Polynomial.eval₂_one,Polynomial.eval₂_X]
    · exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    · exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    · norm_num

/-- The finite Euler quotient comparing a character-twisted modular form with
the curve twist costs arbitrarily little in the modulus of the removed primes. -/
theorem characterOmittedFactors_central_ratio {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (M : ℕ), 0 < M → ∀ {q : ℕ} (χ : DirichletCharacter ℂ q)
      (E W : RationalCurve), ‖characterOmittedFactors χ E M 1 /
        rationalOmittedPolynomialProduct W M 1‖ ≤ K*(M:ℝ)^δ := by
  let b := (1-(2:ℝ)^(1/2-(1:ℝ)))^2
  have htwo : (2:ℝ)^(1/2-(1:ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hb : 0 < b := pow_pos (sub_pos.mpr htwo) _
  have hb₁ : b ≤ 1 := by
    apply pow_le_one₀ (sub_nonneg.mpr htwo.le) (sub_le_self _ (by positivity))
  let L := 4/b
  have hL : 1 ≤ L := (le_div_iff₀ hb).mpr (by linarith)
  obtain ⟨c,hc,hsmall⟩ := primeFactorProduct_lower hδ hL
  refine ⟨c⁻¹,inv_pos.mpr hc,fun M hM q χ E W => ?_⟩
  let S := rationalOmittedPlaces M
  have himage : S.image rationalPlacePrime = M.primeFactors := by
    ext p
    constructor
    · rintro hp
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
      exact mem_rationalOmittedPlaces.mp hv
    · intro hp
      obtain ⟨v,rfl⟩ := rationalPlacePrime_cover p (Nat.prime_of_mem_primeFactors hp)
      exact Finset.mem_image.mpr ⟨v,mem_rationalOmittedPlaces.mpr hp,rfl⟩
  have hlocal (v : RationalEulerPlace) :
      b ≤ ‖(rationalPlacePolynomial W v).eval₂ (Int.castRingHom ℂ) ((rationalPlacePrime v:ℂ)^(-(1:ℂ)))‖ := by
    have hp₂ : (2:ℝ) ≤ rationalPlacePrime v := by exact_mod_cast (rationalPlacePrime_prime v).two_le
    apply le_trans _ (norm_rationalPlacePolynomial_eval_lower_of_hasse finiteFieldHasseBound W v
      (a := 1) (by norm_num) (z := 1) (by norm_num))
    exact pow_le_pow_left₀ (sub_nonneg.mpr htwo.le) (sub_le_sub_left
      (Real.rpow_le_rpow_of_nonpos (by norm_num) hp₂ (by norm_num)) _) _
  have hp := hsmall M hM M.primeFactors (fun _ h => h) (fun _ => L⁻¹) (fun _ _ => le_rfl)
  rw [← himage,Finset.prod_image rationalPlacePrime_injective.injOn,Finset.prod_const] at hp
  have hk := inv_anti₀ (mul_pos hc (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hM) _)) hp
  rw [inv_pow,inv_inv,mul_inv_rev,Real.rpow_neg (Nat.cast_nonneg _),inv_inv,mul_comm] at hk
  rw [characterOmittedFactors,rationalOmittedPolynomialProduct,← Finset.prod_div_distrib,norm_prod]
  apply le_trans _ hk
  rw [← Finset.prod_const]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro v _
  rw [norm_div]
  exact div_le_div₀ (by norm_num) (weighted_polynomial_at_one E v _ (χ.norm_le_one _)) hb (hlocal v)

/-- The full Hasse–Weil central value is controlled by the value of the
width-one cusp form with character-twisted coefficients, uniformly in the twist. -/
theorem frickeTwistForm_center_norm (F : TateLevelFrickeForms) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (E : RationalCurve) {D : ℤ}, D % 4 = 1 → Squarefree D.natAbs →
      ∀ {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] [Γ.HasDetOne], Γ.strictWidthInfty = 1 →
      ∀ g : CuspForm Γ 2, (∀ n : ℕ, (qExpansion 1 g).coeff n =
        squarefreeJacobiChar D.natAbs (n : ZMod D.natAbs) * (qExpansion 1 (F.form E)).coeff n) →
      ‖F.bsdInvariants.lFunction (twistAt E D) 1‖ ≤
        K*(2*(curveAlgorithmicConductor E:ℝ))^δ * ‖ModularForm.L (by decide : (0:ℤ)<2) g 1‖ := by
  obtain ⟨K,hK,hbound⟩ := characterOmittedFactors_central_ratio hδ
  refine ⟨K,hK,?_⟩
  intro E D hD hSq Γ _ _ hw g hg
  let I := F.bsdInvariants
  let M := 2*I.conductor E
  have hM : 0 < M := Nat.mul_pos (by decide) (I.conductor_pos E)
  let χ := squarefreeJacobiChar D.natAbs
  have hD₀ : D ≠ 0 := by intro heq; simp [heq] at hD
  have h := characterTwist_eq_incomplete χ I E hD₀ hSq hM.ne' (dvd_mul_right 2 _)
    (rationalPlaceGoodAt_of_algorithmicConductor_dvd E (F.conductor_dvd_twice E)) (fun p hp hc => by
      have h₂ : p ≠ 2 := by rintro rfl; exact Nat.prime_two.coprime_iff_not_dvd.mp hc (dvd_mul_right 2 _)
      simpa only [χ,oddDiscriminantLocalSymbol,ite_eq_right h₂] using signedJacobi_prime hD hSq hp)
    _ (CuspForm.differentiable_L (by decide : (0:ℤ)<2) g) (B := 2) (fun z hz => by
      have hq := CuspForm.LSeries_qExpansion_coeff_eq (by decide : (0:ℤ)<2) g (s := z) (by norm_num; exact hz)
      simpa only [χ,hw,Complex.ofReal_one,Complex.one_cpow,one_mul,hg,F.coeff_eq] using hq.symm)
  let W := twistAt E D
  have hval := congrFun h 1
  have hne := rationalOmittedPolynomialProduct_ne_zero_of_hasse finiteFieldHasseBound W M (z := 1) (by norm_num)
  have heq : I.lFunction W 1 = ModularForm.L (by decide : (0:ℤ)<2) g 1 *
      (characterOmittedFactors χ E M 1 / rationalOmittedPolynomialProduct W M 1) := by
    rw [← mul_div_assoc,eq_div_iff hne]
    exact hval.symm
  change ‖I.lFunction W 1‖ ≤ _
  rw [heq,norm_mul,mul_comm]
  have hMval : (M:ℝ) = 2*(curveAlgorithmicConductor E:ℝ) := by
    change ((2*curveAlgorithmicConductor E:ℕ):ℝ) = _
    push_cast
    rfl
  simpa only [hMval] using mul_le_mul_of_nonneg_right (hbound M hM χ E W)
    (norm_nonneg (ModularForm.L (by decide : (0:ℤ)<2) g 1))

end
end AbcLFunctions
