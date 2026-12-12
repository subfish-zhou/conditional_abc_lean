import AbcLFunctions.RankinOuterGamma
import AbcLFunctions.FreyLeftDirichletEntry
import AbcLFunctions.RankinOuterEuler
import AbcLFunctions.RankinOuterElliptic
import AbcLFunctions.PaperMain

namespace AbcLFunctions
open DirichletSide Complex
noncomputable section

theorem jacobi_outer_conductor_uniform :
    ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 0 < B ∧
      ∀ (m : ℕ) [NeZero m], 4 ∣ m → ∀ (M : ℕ), 0 < M →
      ∀ (ψ : ProjectionChar (UnitSquareClass m)) (C : UnitSquareClass m) (w : ℂ), w.re = -(3/4) →
      ‖jacobiReflectionEntry M.primeFactors ψ C w‖ ≤ B*(1+|w.im|)^2*
        ((squareClassDirichletCharacter ψ).conductor:ℝ)^(5/4:ℝ)*(M:ℝ)^(3/4+δ) := by
  classical
  obtain ⟨A,hA,hg⟩ := gammaRatio_outer_quadratic
  intro δ hδ
  obtain ⟨B,hB,he⟩ := omittedEuler_outer_ratio_uniform hδ
  have hA₀ := zero_lt_one.trans_le hA
  refine ⟨A*B,by positivity,?_⟩
  intro m _ h4 M hM ψ C w hw
  let χ := squareClassDirichletCharacter ψ
  by_cases h : ∃ i : {n : ℕ // n.Coprime m}, natUnitSquareClass i.val i.property = C
  · let i := h.choose
    let θ := primitiveJacobiTwist χ i.val
    let : NeZero (χ.conductor * squarefreePart i.val) :=
      ⟨mul_ne_zero χ.conductor_ne_zero (squarefree_squarefreePart _).ne_zero⟩
    have hi : i.val ≠ 0 := by
      intro hz
      have hc := i.property
      rw [hz,Nat.coprime_zero_left] at hc
      exact (by decide : ¬4 ∣ 1) (hc ▸ h4)
    have hθ : θ.IsPrimitive := primitiveJacobiTwist_isPrimitive χ
      (even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h4)) hi i.property
    have hΓ := hg _ θ w hw
    have hpow : ‖(χ.conductor:ℂ)^((1/2:ℂ)-w)‖ = (χ.conductor:ℝ)^(5/4:ℝ) := by
      rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero χ.conductor_ne_zero),sub_re,div_ofNat_re,one_re,hw]
      norm_num
    rw [jacobiReflectionEntry,dite_eq_left h]
    change ‖reflectionMultiplier θ M.primeFactors χ.conductor w‖ ≤ _
    simp only [reflectionMultiplier,norm_mul,DirichletCharacter.norm_rootNumber hθ,mul_one,hpow]
    calc
      _ ≤ (χ.conductor:ℝ)^(5/4:ℝ)*(A*(1+|w.im|)^2)*(B*(M:ℝ)^(3/4+δ)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hΓ (by positivity)) (he M hM _ θ w hw)
          (norm_nonneg _) (by positivity)
      _ = _ := by dsimp only [χ]; ring
  · rw [jacobiReflectionEntry,dite_eq_right h,norm_zero]
    positivity

/-- On the left outer boundary, every Dirichlet entry has exponent 2 plus an
arbitrarily small loss, uniformly in both character parameters and in the elliptic curve. -/
theorem paper_jacobi_outer_entry_uniform_height (F : TateLevelFrickeForms) :
    ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 0 < B ∧ ∀ (E : RationalCurve)
      (ψ : ProjectionChar (CurveResidueClasses F.bsdInvariants E))
      (C : CurveResidueClasses F.bsdInvariants E) (w : ℂ), w.re = -(3/4) →
      ‖jacobiReflectionEntry (2*curveAlgorithmicConductor E).primeFactors ψ C w‖ ≤
        B*(1+|w.im|)^2*(curveAlgorithmicConductor E:ℝ)^(2+δ) := by
  intro δ hδ
  obtain ⟨R,hR,hh⟩ := jacobi_outer_conductor_uniform δ hδ
  refine ⟨R*(8:ℝ)^(5/4:ℝ)*2^(3/4+δ),by positivity,fun E ψ C w hw => ?_⟩
  let N := curveAlgorithmicConductor E
  have hN := Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero E)
  have hNr : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  let m := residueClassModulus F.bsdInvariants E
  let χ := squareClassDirichletCharacter ψ
  have hdiv : m ∣ 8*N := Nat.mul_dvd_mul_left _ ((Finset.prod_dvd_prod_of_subset _ _ id
    (Finset.erase_subset ..)).trans (Nat.prod_primeFactors_dvd N))
  have hq : (χ.conductor:ℝ) ≤ 8*(N:ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (by decide : 0 < 8) hN) (χ.conductor_dvd_level.trans hdiv)
  have hb := hh m (four_dvd_residueClassModulus _ E) (2*N) (Nat.mul_pos (by decide) hN) ψ C w hw
  rw [Nat.cast_mul,Nat.cast_ofNat] at hb
  apply hb.trans
  change _ ≤ R*8^(5/4:ℝ)*2^(3/4+δ)*(1+|w.im|)^2*(N:ℝ)^(2+δ)
  calc
    _ ≤ R*(1+|w.im|)^2*(8*(N:ℝ))^(5/4:ℝ)*(2*(N:ℝ))^(3/4+δ) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hq (by norm_num)) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 8) hNr.le,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hNr.le,
        show 2+δ = 5/4+(3/4+δ) by ring,Real.rpow_add hNr (5/4) (3/4+δ)]
      ring

theorem paper_jacobi_outer_entry_uniform (F : TateLevelFrickeForms) :
    ∃ k : ℕ, ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 0 < B ∧ ∀ (E : RationalCurve)
      (ψ : ProjectionChar (CurveResidueClasses F.bsdInvariants E))
      (C : CurveResidueClasses F.bsdInvariants E) (w : ℂ), w.re = -(3/4) →
      ‖jacobiReflectionEntry (2*curveAlgorithmicConductor E).primeFactors ψ C w‖ ≤
        B*(1+|w.im|)^k*(curveAlgorithmicConductor E:ℝ)^(2+δ) :=
  ⟨2, paper_jacobi_outer_entry_uniform_height F⟩

/-- The scalar component takes the principal row of the first Dirichlet matrix.
Its primitive conductor is one on every curve. -/
theorem paper_principal_jacobi_outer_entry_uniform_height (F : TateLevelFrickeForms) :
    ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 0 < B ∧ ∀ (E : RationalCurve)
      (C : CurveResidueClasses F.bsdInvariants E) (w : ℂ), w.re = -(3/4) →
      ‖jacobiReflectionEntry (2*curveAlgorithmicConductor E).primeFactors 0 C w‖ ≤
        B*(1+|w.im|)^2*(curveAlgorithmicConductor E:ℝ)^(3/4+δ) := by
  intro δ hδ
  obtain ⟨R,hR,hh⟩ := jacobi_outer_conductor_uniform δ hδ
  refine ⟨R*2^(3/4+δ),by positivity,fun E C w hw => ?_⟩
  let m := residueClassModulus F.bsdInvariants E
  let N := curveAlgorithmicConductor E
  have principal : squareClassDirichletCharacter (0 : ProjectionChar (UnitSquareClass m)) = 1 := by
    ext x
    rw [squareClassDirichletCharacter_apply_coe, MulChar.one_apply_coe, AddChar.zero_apply]
  have hN := Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero E)
  have hb := hh m (four_dvd_residueClassModulus _ E) (2*N) (Nat.mul_pos (by decide) hN) 0 C w hw
  rw [principal, DirichletCharacter.conductor_one, Nat.cast_one, Real.one_rpow, mul_one,
    Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (Nat.cast_nonneg N)] at hb
  exact hb.trans_eq (by ring)

theorem paper_principal_jacobi_outer_entry_uniform (F : TateLevelFrickeForms) :
    ∃ k : ℕ, ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 0 < B ∧ ∀ (E : RationalCurve)
      (C : CurveResidueClasses F.bsdInvariants E) (w : ℂ), w.re = -(3/4) →
      ‖jacobiReflectionEntry (2*curveAlgorithmicConductor E).primeFactors 0 C w‖ ≤
        B*(1+|w.im|)^k*(curveAlgorithmicConductor E:ℝ)^(3/4+δ) :=
  ⟨2, paper_principal_jacobi_outer_entry_uniform_height F⟩

/-- On the same line, a power bound on the actual reflection level gives
conductor exponent 5 power / 4 + 3/2 plus an arbitrarily small loss for the full elliptic entry. -/
theorem paper_elliptic_outer_entry_uniform_pow_height (F : TateLevelFrickeForms) (power : ℕ) (L : ℝ) (hL : 0 < L) :
    ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 0 < B ∧ ∀ (E : RationalCurve)
      (ξ : ProjectionChar (CurveResidueClasses F.bsdInvariants E))
      (C : CurveResidueClasses F.bsdInvariants E) (w : ℂ),
      ((F.paperReflectionClasses E).conductor ξ C:ℝ) ≤ L*(curveAlgorithmicConductor E:ℝ)^power →
      w.re = -(3/4) → ‖(F.paperReflectionClasses E).entry w ξ C‖ ≤
        B*(1+|w.im|)^3*(curveAlgorithmicConductor E:ℝ)^((power:ℝ)*(5/4)+(3/2+δ)) := by
  obtain ⟨A,hA,hΓ⟩ := ellipticGammaFactor_outer_cubic
  intro δ hδ
  obtain ⟨R,hR,hEuler⟩ := rationalOmittedPolynomialProduct_outer_ratio_uniform hδ
  let B := (A+1)*R*L^(5/4:ℝ)*2^(3/2+δ)
  refine ⟨B,by dsimp only [B]; positivity,fun E ξ C w hQ hw => ?_⟩
  let N := curveAlgorithmicConductor E
  let D := F.paperReflectionClasses E
  let Q := D.conductor ξ C
  let W := twistAt E (D.representative ξ C)
  have hN := Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero E)
  have hNr : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hg := hΓ w hw
  have he := hEuler (2*N) (Nat.mul_pos (by decide) hN) W w hw
  rw [Nat.cast_mul,Nat.cast_ofNat] at he
  have hpow : ‖(Q:ℂ)^((1/2:ℂ)-w)‖ = (Q:ℝ)^(5/4:ℝ) := by
    rw [norm_natCast_cpow_of_pos (D.conductor_pos ξ C),sub_re,div_ofNat_re,one_re,hw]
    norm_num [Q]
  change ‖(Q:ℂ)^((1/2:ℂ)-w)*(-F.eigenvalue W)*(ellipticGammaFactor (1-w)/ellipticGammaFactor w)*
    (rationalOmittedPolynomialProduct W (2*N) (w+1/2) / rationalOmittedPolynomialProduct W (2*N) (1-w+1/2))‖ ≤ _
  simp only [norm_mul,hpow,norm_neg,show ‖F.eigenvalue W‖ = 1 from F.bsdFrickeForms.norm_eigenvalue W,mul_one]
  calc
    _ ≤ (L*(N:ℝ)^power)^(5/4:ℝ)*((A+1)*(1+|w.im|)^3)*(R*(2*(N:ℝ))^(3/2+δ)) := by
      apply mul_le_mul _ he (norm_nonneg _) (by positivity)
      exact mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg _) hQ (by norm_num))
        (hg.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))) (norm_nonneg _) (by positivity)
    _ = _ := by
      change _ = B*(1+|w.im|)^3*(N:ℝ)^((power:ℝ)*(5/4)+(3/2+δ))
      rw [Real.mul_rpow hL.le (by positivity),← Real.rpow_natCast_mul hNr.le,
        Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hNr.le,
        Real.rpow_add hNr ((power:ℝ)*(5/4)) (3/2+δ)]
      dsimp only [B]
      ring


theorem paper_elliptic_outer_entry_uniform_pow (F : TateLevelFrickeForms) (power : ℕ) (L : ℝ) (hL : 0 < L) :
    ∃ k : ℕ, ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 0 < B ∧ ∀ (E : RationalCurve)
      (ξ : ProjectionChar (CurveResidueClasses F.bsdInvariants E))
      (C : CurveResidueClasses F.bsdInvariants E) (w : ℂ),
      ((F.paperReflectionClasses E).conductor ξ C:ℝ) ≤ L*(curveAlgorithmicConductor E:ℝ)^power →
      w.re = -(3/4) → ‖(F.paperReflectionClasses E).entry w ξ C‖ ≤
        B*(1+|w.im|)^k*(curveAlgorithmicConductor E:ℝ)^((power:ℝ)*(5/4)+(3/2+δ)) :=
  ⟨3, paper_elliptic_outer_entry_uniform_pow_height F power L hL⟩

/-- On the same line, a quadratic bound on the actual reflection level gives
conductor exponent 4 plus an arbitrarily small loss for the full elliptic entry. -/
theorem paper_elliptic_outer_entry_uniform (F : TateLevelFrickeForms) (L : ℝ) (hL : 0 < L) :
    ∃ k : ℕ, ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 0 < B ∧ ∀ (E : RationalCurve)
      (ξ : ProjectionChar (CurveResidueClasses F.bsdInvariants E))
      (C : CurveResidueClasses F.bsdInvariants E) (w : ℂ),
      ((F.paperReflectionClasses E).conductor ξ C:ℝ) ≤ L*(curveAlgorithmicConductor E:ℝ)^2 →
      w.re = -(3/4) → ‖(F.paperReflectionClasses E).entry w ξ C‖ ≤
        B*(1+|w.im|)^k*(curveAlgorithmicConductor E:ℝ)^(4+δ) := by
  simpa only [show ∀ δ : ℝ, ((2:ℕ):ℝ)*(5/4)+(3/2+δ) = 4+δ from fun δ => by ring] using
    paper_elliptic_outer_entry_uniform_pow F 2 L hL

end
end AbcLFunctions
