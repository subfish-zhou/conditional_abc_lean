import AbcLFunctions.FreyLeftOmittedEuler

namespace AbcLFunctions
open DirichletSide Complex
noncomputable section

/-- The full elliptic multiplier on the left lines in §4.2, with the precise
normalized conductor of the row and class retained for subsequent cancellation. -/
theorem frey_elliptic_reflection_entry_left_uniform (F : TateLevelFrickeForms) :
    ∃ k : ℕ, ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 0 < B ∧
      ∀ (ρ : ℝ), 0 ≤ ρ → ρ ≤ 1/4 → ∀ (t : AbcTriple)
      (ξ : ProjectionChar (CurveResidueClasses F.bsdInvariants (freyCurve t)))
      (C : CurveResidueClasses F.bsdInvariants (freyCurve t)) (w : ℂ), w.re = -ρ →
      ‖(F.paperReflectionClasses (freyCurve t)).entry w ξ C‖ ≤ B*(1+|w.im|)^k*
        ((F.paperReflectionClasses (freyCurve t)).conductor ξ C : ℝ)^(1/2+ρ)*
        (curveAlgorithmicConductor (freyCurve t) : ℝ)^δ := by
  obtain ⟨A,hA,k,hGamma⟩ := ellipticGammaFactor_reflection_strip_bound
    (a := -(1/4)) (b := 0) (by norm_num)
  refine ⟨k,fun δ hδ => ?_⟩
  obtain ⟨K,hK,hEuler⟩ := frey_paper_entry_omitted_euler_left F hδ
  refine ⟨(A+1)*K,by positivity,fun ρ hρ hρ' t ξ C w hw => ?_⟩
  let E := freyCurve t
  let D := F.paperReflectionClasses E
  let W := twistAt E (D.representative ξ C)
  let Q := D.conductor ξ C
  let N := curveAlgorithmicConductor E
  have hg := hGamma w (by rw [hw]; constructor <;> linarith)
  have he := hEuler t ξ C w (by linarith) (by linarith)
  have hpow : ‖(Q : ℂ)^((1/2 : ℂ)-w)‖ = (Q:ℝ)^(1/2+ρ) := by
    rw [norm_natCast_cpow_of_pos (D.conductor_pos ξ C), sub_re, div_ofNat_re, one_re, hw, sub_neg_eq_add]
  change ‖(Q:ℂ)^((1/2:ℂ)-w)*(-F.eigenvalue W)*
    (ellipticGammaFactor (1-w)/ellipticGammaFactor w)*
    (rationalOmittedPolynomialProduct W (2*N) (w+1/2) /
     rationalOmittedPolynomialProduct W (2*N) (1-w+1/2))‖ ≤ _
  simp only [norm_mul, hpow, norm_neg,
    show ‖F.eigenvalue W‖ = 1 from F.bsdFrickeForms.norm_eigenvalue W, mul_one]
  calc
    _ ≤ (Q:ℝ)^(1/2+ρ)*((A+1)*(1+|w.im|)^k)*(K*(N:ℝ)^δ) := by
      apply mul_le_mul _ he (norm_nonneg _) (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hg.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    _ = _ := by change _ = ((A+1)*K)*(1+|w.im|)^k*(Q:ℝ)^(1/2+ρ)*(N:ℝ)^δ; ring

end
end AbcLFunctions
