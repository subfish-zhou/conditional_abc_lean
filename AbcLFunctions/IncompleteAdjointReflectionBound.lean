import AbcLFunctions.AdjointResidueReflection
import AbcLFunctions.CharacterOuterEntries
import AbcLFunctions.FrickeConductorBound
import AbcLFunctions.RankinReflectionBounds
import AbcLFunctions.ReflectionClassCount

/-! Uniform bounds for the three actual reflection matrices on the residue axis. -/

namespace AbcLFunctions
open Complex Set DirichletSide
noncomputable section

/-- The two elliptic reflections on the adjoint left boundary have normalized real
parts −3/8 and 1/8. This bound covers both, including every deleted prime. -/
private theorem omitted_elliptic_ratio :
    ∃ K : ℝ, 0 < K ∧ ∀ (M : ℕ), 0 < M → ∀ (E : RationalCurve) (w : ℂ),
      w.re ∈ Icc (-(1/2:ℝ)) (1/4) →
      ‖rationalOmittedPolynomialProduct E M (w+1/2) /
        rationalOmittedPolynomialProduct E M (1-w+1/2)‖ ≤ K*(M:ℝ)^4 := by
  classical
  let b := (1-(2:ℝ)^(1/2-(1:ℝ)))^2
  have ht : (2:ℝ)^(1/2-(1:ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hb : 0 < b := pow_pos (sub_pos.mpr ht) _
  have hb₁ : b ≤ 1 := pow_le_one₀ (sub_nonneg.mpr ht.le) (sub_le_self _ (by positivity))
  obtain ⟨c,hc,hprod⟩ := primeFactorProduct_lower (δ := 1) (b := b⁻¹) zero_lt_one
    (one_le_inv_iff₀.mpr ⟨hb,hb₁⟩)
  refine ⟨c⁻¹,inv_pos.mpr hc,fun M hM E w hw => ?_⟩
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
  have hM₀ : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
  have hr : (∏ v ∈ S, (rationalPlacePrime v:ℝ)) ≤ M := by
    have h := Finset.prod_image (f := fun p : ℕ => (p:ℝ)) (s := S) rationalPlacePrime_injective.injOn
    rw [← h,himage,← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hM (Nat.prod_primeFactors_dvd M)
  have hnum := norm_rationalOmittedPolynomialProduct_le E M
    (z := w+1/2) (by simp; linarith [hw.1])
  have hn : ‖rationalOmittedPolynomialProduct E M (w+1/2)‖ ≤ (M:ℝ)^3 := by
    apply hnum.trans
    calc
      _ ≤ ∏ v ∈ S, (rationalPlacePrime v:ℝ)^3 := by
        apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
        intro v _
        let p : ℝ := rationalPlacePrime v
        have hp : 2 ≤ p := by dsimp only [p]; exact_mod_cast (rationalPlacePrime_prime v).two_le
        change 1+p^2+p ≤ p^3
        nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg p), sq_nonneg (p-1)]
      _ = (∏ v ∈ S, (rationalPlacePrime v:ℝ))^3 := Finset.prod_pow ..
      _ ≤ _ := pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) hr _
  have hs := hprod M hM M.primeFactors (fun _ h => h) (fun _ => b) (by simp)
  rw [Real.rpow_neg_one, ← himage,Finset.prod_image rationalPlacePrime_injective.injOn] at hs
  have hd : c*(M:ℝ)⁻¹ ≤ ‖rationalOmittedPolynomialProduct E M (1-w+1/2)‖ := by
    rw [rationalOmittedPolynomialProduct,norm_prod]
    apply hs.trans (Finset.prod_le_prod₀ (fun _ _ => hb.le) ?_)
    intro v _
    have hp : (2:ℝ) ≤ rationalPlacePrime v := by exact_mod_cast (rationalPlacePrime_prime v).two_le
    apply le_trans _ (norm_rationalPlacePolynomial_eval_lower_of_hasse finiteFieldHasseBound E v
      (a := 1) (by norm_num) (z := 1-w+1/2) (by simp; linarith [hw.2]))
    exact pow_le_pow_left₀ (sub_nonneg.mpr ht.le) (sub_le_sub_left
      (Real.rpow_le_rpow_of_nonpos (by norm_num) hp (by norm_num)) _) _
  rw [norm_div]
  exact (div_le_div₀ (by positivity) hn (by positivity) hd).trans_eq (by
    field_simp [hc.ne',hM₀.ne'])

/-- Uniform estimate for the actual elliptic entries over the full rational
curve family, measured in the conductor of the original curve. -/
private theorem elliptic_entry_bound (F : TateLevelFrickeForms) :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ (E : RationalCurve)
      (ξ : ProjectionChar (CurveResidueClasses F.bsdInvariants E))
      (c : CurveResidueClasses F.bsdInvariants E) (w : ℂ), w.re ∈ Icc (-(1/2:ℝ)) (1/4) →
      ‖(F.paperReflectionClasses E).entry w ξ c‖ ≤
        C * (curveAlgorithmicConductor E:ℝ)^6 * (1+|w.im|)^k := by
  obtain ⟨K,hK,he⟩ := omitted_elliptic_ratio
  obtain ⟨A,hA,k,hg⟩ := ellipticGammaFactor_reflection_strip_bound
    (a := -(1/2)) (b := 1/4) (by norm_num)
  refine ⟨64*(A+1)*K*2^4,by positivity,k,fun E ξ c w hw => ?_⟩
  let N := curveAlgorithmicConductor E
  let D := F.paperReflectionClasses E
  let Q := D.conductor ξ c
  let W := twistAt E (D.representative ξ c)
  have hQ : (Q:ℝ) ≤ 64*(N:ℝ)^2 := by exact_mod_cast general_reflection_level_le_quadratic F E ξ c
  have hlev : ‖(Q:ℂ)^((1/2:ℂ)-w)‖ ≤ 64*(N:ℝ)^2 := by
    rw [norm_natCast_cpow_of_pos (D.conductor_pos ξ c), sub_re, div_ofNat_re,one_re]
    exact (Real.rpow_le_self_of_one_le (by exact_mod_cast D.conductor_pos ξ c) (by linarith [hw.1])).trans hQ
  have hquot := he (2*N) (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero E))) W w hw
  rw [Nat.cast_mul,Nat.cast_ofNat] at hquot
  change ‖(Q:ℂ)^((1/2:ℂ)-w)*(-F.eigenvalue W)*(ellipticGammaFactor (1-w)/ellipticGammaFactor w)*
    (rationalOmittedPolynomialProduct W (2*N) (w+1/2)/rationalOmittedPolynomialProduct W (2*N) (1-w+1/2))‖ ≤ _
  simp only [norm_mul,norm_neg,show ‖F.eigenvalue W‖ = 1 from F.bsdFrickeForms.norm_eigenvalue W,mul_one]
  have hga := (hg w hw).trans (mul_le_mul_of_nonneg_right (by linarith : A ≤ A+1) (by positivity))
  exact (mul_le_mul (mul_le_mul hlev hga (norm_nonneg _) (by positivity)) hquot (norm_nonneg _) (by positivity)).trans_eq
    (by change _ = 64*(A+1)*K*2^4*(N:ℝ)^6*(1+|w.im|)^k; ring)

local instance adjointBoundCharFintype {I : CurveInvariants} (E : RationalCurve) :
    Fintype (ProjectionChar (CurveResidueClasses I E)) :=
  @AddChar.instFintype (Additive (CurveResidueClasses I E)) ℂ inferInstance inferInstance
    (Finite.of_fintype (CurveResidueClasses I E))

set_option maxHeartbeats 1200000 in
/-- On Re u = −3/4 the scalar multiplier of the actual residue has polynomial
growth in the conductor and in height, with absolute exponents. -/
theorem TateLevelFrickeForms.adjointResidueMultiplier_left_bound (F : TateLevelFrickeForms) :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ (E : RationalCurve) (u : ℂ), u.re = -(3/4) →
      ‖adjointResidueMultiplier (F.paperReflectionClasses E) u‖ ≤
        C*(curveAlgorithmicConductor E:ℝ)^18*(1+|u.im|)^k := by
  obtain ⟨A,hA,k,ha⟩ := elliptic_entry_bound F
  obtain ⟨B,hB,hb⟩ := paper_jacobi_outer_entry_uniform_height F 1 zero_lt_one
  obtain ⟨J,hJ,hj⟩ := curveResidueClasses_card_subpower (δ := 1) zero_lt_one
  refine ⟨J^3*A^2*B,by positivity,k+(2+k),fun E u hu => ?_⟩
  let N : ℝ := curveAlgorithmicConductor E
  let T := 1+|u.im|
  let G := CurveResidueClasses F.bsdInvariants E
  let D := F.paperReflectionClasses E
  let W := fun (ψ : ProjectionChar G) (c : G) =>
    jacobiReflectionEntry (2*curveAlgorithmicConductor E).primeFactors ψ c u
  have hN₀ : 0 ≤ N := Nat.cast_nonneg _
  have hT₀ : 0 ≤ T := by dsimp only [T]; positivity
  have hG : (Fintype.card G:ℝ) ≤ J*N := by
    have h := hj F.bsdInvariants E
    rw [Real.rpow_one] at h
    rw [show F.bsdInvariants.conductor E = curveAlgorithmicConductor E from rfl] at h
    exact h
  have hW (ψ c) : ‖W ψ c‖ ≤ B*T^2*N^3 := by
    simpa only [show (2+(1:ℝ)) = (3:ℕ) by norm_num,Real.rpow_natCast] using hb E ψ c u hu
  have entry (w : ℂ) (hw : w.re ∈ Icc (-(1/2:ℝ)) (1/4)) (ht : |w.im| ≤ |u.im|) (ψ c) :
      ‖D.entry w ψ c‖ ≤ A*N^6*T^k :=
    (ha E ψ c w hw).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add_right ht 1) k) (by positivity))
  have he₁ := entry (u/2) (by rw [div_ofNat_re,hu]; norm_num)
    (by rw [div_ofNat_im,abs_div]; norm_num)
  have he₂ := entry ((u+1)/2) (by rw [div_ofNat_re,add_re,one_re,hu]; norm_num)
    (by rw [div_ofNat_im,add_im,one_im,add_zero,abs_div]; norm_num)
  have hvec (ψ ξ : ProjectionChar G) : ‖adjointResidueVector (I := F.bsdInvariants) E ψ ξ‖ ≤ 1 := by
    unfold adjointResidueVector
    split <;> simp
  let V := adjointResidueVector (I := F.bsdInvariants) E
  let inner := sReflectionMatrix (G := G) (D.entry ((u+1)/2)) V
  let mid := wReflectionMatrix (G := G) W inner
  let g : ℝ := Fintype.card G
  let a := A*N^6*T^k
  let b := B*T^2*N^3
  have hinner (ψ ξ : ProjectionChar G) : ‖inner ψ ξ‖ ≤ g*a*1 :=
    sReflectionMatrix_entry_bound (G := G) (D.entry ((u+1)/2)) V he₂ hvec ψ ξ
  have hmid (ψ ξ : ProjectionChar G) : ‖mid ψ ξ‖ ≤ g*b*(g*a*1) :=
    wReflectionMatrix_entry_bound (G := G) W inner hW hinner ψ ξ
  have houter := sReflectionMatrix_entry_bound (G := G) (D.entry (u/2)) mid he₁ hmid 0 0
  simp only [adjointResidueMultiplier,adjointResidueOperator,ContinuousLinearMap.comp_apply,
    sReflectionMatrixCLM_apply,curveWReflectionCLM,wReflectionMatrixCLM_apply,
    show F.bsdInvariants.conductor E = curveAlgorithmicConductor E from rfl]
  apply houter.trans
  change g*a*(g*b*(g*a*1)) ≤ J^3*A^2*B*N^18*T^(k+(2+k))
  have hab : 0 ≤ a := by dsimp only [a]; positivity
  have hbb : 0 ≤ b := by dsimp only [b]; positivity
  have hgg : 0 ≤ g := Nat.cast_nonneg _
  calc
    _ = g^3*(a^2*b) := by ring
    _ ≤ (J*N)^3*(a^2*b) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hgg hG _) (by positivity)
    _ = _ := by dsimp only [a,b]; simp only [pow_add]; ring

end
end AbcLFunctions
