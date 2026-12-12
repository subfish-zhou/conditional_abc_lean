import AbcLFunctions.FrickeTwistForm
import AbcLFunctions.CharacterTwistIdentification
import AbcLFunctions.PaperMain
import Mathlib.Analysis.Fourier.ZMod

namespace AbcLFunctions
open DirichletSide
open Matrix Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup CongruenceSubgroup UpperHalfPlane
open scoped MatrixGroups ModularForm BigOperators Pointwise
noncomputable section

private theorem translate_fricke_period_matrix {N q r : ℕ} [NeZero N] [NeZero q] [NeZero r] (hlevel : N ∣ r*q^2) (a : ℤ) :
    let U := upperRightHom ((a:ℝ)/q)
    let W := TauCeti.frickeGL ℝ (r*q^2)
    ∃ γ : SL(2,ℤ), γ ∈ Gamma0 N ∧ (U*W)*upperRightHom 1 = mapGL ℝ γ*(U*W) := by
  let γ : SL(2,ℤ) := ⟨!![1-a*r*q,a^2*r; -(r:ℤ)*q^2,1+a*r*q],by rw [det_fin_two_of]; ring⟩
  refine ⟨γ,?_,?_⟩
  · rw [Gamma0_mem]
    change ((-(r:ℤ)*q^2:ℤ) : ZMod N) = 0
    have hz := (ZMod.natCast_eq_zero_iff (r*q^2) N).mpr hlevel
    push_cast at hz ⊢
    rw [neg_mul, hz, neg_zero]
  · apply Units.ext
    have hγ : (↑(mapGL ℝ γ) : Matrix (Fin 2) (Fin 2) ℝ) =
        !![1-(a:ℝ)*r*q,(a:ℝ)^2*r; -(r:ℝ)*q^2,1+(a:ℝ)*r*q] := by
      ext i j
      fin_cases i <;> fin_cases j <;> change ((γ.val _ _:ℤ):ℝ) = _ <;> simp [γ]
    simp only [Units.val_mul,upperRightHom_apply,TauCeti.coe_frickeGL,hγ,Nat.cast_mul,Nat.cast_pow]
    simp only [Matrix.mul_fin_two]
    ext i j
    have hq : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    fin_cases i <;> fin_cases j <;> simp <;> field_simp [hq] <;> ring

private def FormAtBothCusps (M : ℕ) [NeZero M] (φ : ℍ → ℂ) : Prop :=
  ∃ Γ : Subgroup (GL (Fin 2) ℝ), Γ.IsArithmetic ∧ Γ.HasDetOne ∧ Γ.strictWidthInfty = 1 ∧
    1 ∈ (ConjAct.toConjAct (TauCeti.frickeGL ℝ M)⁻¹ • Γ).strictPeriods ∧
    ∃ f : CuspForm Γ 2, (f : ℍ → ℂ) = φ

private theorem formBoth_add {M : ℕ} [NeZero M] {φ ψ : ℍ → ℂ}
    (h : FormAtBothCusps M φ) (hh : FormAtBothCusps M ψ) : FormAtBothCusps M (φ+ψ) := by
  obtain ⟨G, _, _, wG, pG, f, rfl⟩ := h
  obtain ⟨H, _, _, wH, pH, g, rfl⟩ := hh
  refine ⟨G⊓H,inferInstance,inferInstance,?_,?_,f.restrict inf_le_left+g.restrict inf_le_right,rfl⟩
  · apply Subgroup.strictWidthInfty_eq_of_strictPeriods_eq_zmultiples _ zero_le_one
    have hg := Subgroup.strictPeriods_eq_zmultiples_strictWidthInfty (𝒢 := G)
    have hh := Subgroup.strictPeriods_eq_zmultiples_strictWidthInfty (𝒢 := H)
    rw [wG] at hg
    rw [wH] at hh
    ext x
    change (x ∈ G.strictPeriods ∧ x ∈ H.strictPeriods) ↔ _
    rw [hg,hh,and_self]
  · simp only [Subgroup.mem_strictPeriods_iff,Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at pG pH ⊢
    exact ⟨pG,pH⟩

private theorem formBoth_translate {N q r : ℕ} [NeZero N] [NeZero q] [NeZero r] (hlevel : N ∣ r*q^2)
    (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2) (a : ℤ) (c : ℂ) :
    FormAtBothCusps (r*q^2) (c • ((f:ℍ→ℂ) ∣[(2:ℤ)] upperRightHom ((a:ℝ)/q))) := by
  let U := upperRightHom ((a:ℝ)/q)
  let W := TauCeti.frickeGL ℝ (r*q^2)
  let G : Subgroup (GL (Fin 2) ℝ) := Gamma0 N
  let H := ConjAct.toConjAct U⁻¹ • G
  have hU : map (Rat.castHom ℝ) (upperRightHom ((a:ℚ)/q)) = U := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U,Matrix.GeneralLinearGroup.map_apply,upperRightHom_apply]
  have hH : H.IsArithmetic := by
    have h := Subgroup.IsArithmetic.conj G (upperRightHom ((a:ℚ)/q))⁻¹
    simpa only [H,map_inv,hU,ConjAct.toConjAct_inv] using h
  have hw := Subgroup.strictWidthInfty_conj_of_upperTriangular G (g := U) (by simp [U,upperRightHom_apply])
  refine ⟨H,hH,inferInstanceAs (ConjAct.toConjAct U⁻¹ • G).HasDetOne,?_,?_,c • CuspForm.translate f U,rfl⟩
  · simpa [H,U,G,upperRightHom_apply] using hw
  · obtain ⟨γ,hγ,h⟩ := translate_fricke_period_matrix (N := N) (q := q) hlevel a
    change (U*W)*upperRightHom 1 = mapGL ℝ γ*(U*W) at h
    have he : U*(W*upperRightHom 1*W⁻¹)*U⁻¹ = mapGL ℝ γ := by
      calc
        _ = ((U*W)*upperRightHom 1)*(U*W)⁻¹ := by group
        _ = _ := by rw [h]; group
    change (1:ℝ) ∈ (ConjAct.toConjAct W⁻¹ • (ConjAct.toConjAct U⁻¹ • G)).strictPeriods
    simp only [Subgroup.mem_strictPeriods_iff,Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
      ← ConjAct.toConjAct_inv,inv_inv,ConjAct.toConjAct_smul]
    rw [he]
    exact ⟨γ,hγ,rfl⟩

private def translateSum {q : ℕ} [NeZero q] (c : ZMod q → ℂ) (f : ℍ → ℂ) : ℍ → ℂ :=
  ∑ a : ZMod q, c a • (f ∣[(2:ℤ)] upperRightHom ((a.val:ℝ)/q))

private theorem formBoth_sum {N q r : ℕ} [NeZero N] [NeZero q] [NeZero r] (hlevel : N ∣ r*q^2)
    (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2) (c : ZMod q → ℂ) :
    FormAtBothCusps (r*q^2) (translateSum c f) := by
  classical
  let u := fun a : ZMod q => c a • ((f:ℍ→ℂ) ∣[(2:ℤ)] upperRightHom ((a.val:ℝ)/q))
  have hh (s : Finset (ZMod q)) : FormAtBothCusps (r*q^2) (∑ a ∈ s, u a) := by
    induction s using Finset.induction_on with
    | empty =>
      simpa using (formBoth_translate (N := N) (q := q) hlevel f 0 0)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      apply formBoth_add _ ih
      simpa only [u,Int.cast_natCast] using (formBoth_translate (N := N) (q := q) hlevel f (a.val:ℤ) (c a))
  exact hh Finset.univ

private theorem translate_value (f : ℍ → ℂ) (r : ℝ) (z : ℍ) :
    (f ∣[(2:ℤ)] upperRightHom r) z = f (upperRightHom r • z) := by
  simp [ModularForm.slash_apply,UpperHalfPlane.σ,denom,Matrix.GeneralLinearGroup.val_det_apply,
    upperRightHom_apply,Matrix.det_fin_two_of]

private theorem translate_phase {q : ℕ} [NeZero q] (a : ZMod q) (n : ℕ) (z : ℍ) :
    Function.Periodic.qParam 1 ((upperRightHom ((a.val:ℝ)/q) • z : ℍ):ℂ)^n =
      Function.Periodic.qParam 1 (z:ℂ)^n * ZMod.stdAddChar ((n:ZMod q)*a) := by
  have htr (r : ℝ) : ((upperRightHom r • z : ℍ):ℂ) = (z:ℂ)+r := by
    rw [coe_smul_of_det_pos (by simp [Matrix.GeneralLinearGroup.val_det_apply,upperRightHom_apply,Matrix.det_fin_two_of])]
    simp [num,denom,upperRightHom_apply]
  rw [htr,Function.Periodic.qParam,Function.Periodic.qParam,
    show (n:ZMod q)*a = ((n*a.val:ℕ):ZMod q) by simp,DBN.Gen.stdAddChar_natCast',
    ← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_add]
  push_cast
  congr 1
  ring

/-- Arbitrary periodic changes of coefficients preserve cuspidality on a
width-one group and give a period-one Fricke transform at any common multiple of N and q². -/
theorem periodic_coefficient_cusp_of_dvd {N q r : ℕ} [NeZero N] [NeZero q] [NeZero r]
    (hlevel : N ∣ r*q^2)
    (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2) (P : ZMod q → ℂ) :
    ∃ Γ : Subgroup (GL (Fin 2) ℝ), Γ.IsArithmetic ∧ Γ.HasDetOne ∧ Γ.strictWidthInfty = 1 ∧
      1 ∈ (ConjAct.toConjAct (TauCeti.frickeGL ℝ (r*q^2))⁻¹ • Γ).strictPeriods ∧
      ∃ g : CuspForm Γ 2, ∀ n : ℕ, (qExpansion 1 g).coeff n = P n * (qExpansion 1 f).coeff n := by
  classical
  let c := fun a : ZMod q => (q:ℂ)⁻¹ * ZMod.dft P a
  obtain ⟨Γ,hΓ,dΓ,hw,hW,g,hg⟩ := formBoth_sum hlevel f c
  let := hΓ
  let := dΓ
  refine ⟨Γ,hΓ,dΓ,hw,hW,g,fun n => ?_⟩
  symm
  refine ModularFormClass.qExpansion_coeff_unique (f := g) (c := fun m : ℕ => P m * (qExpansion 1 f).coeff m) (Γ := Γ) zero_lt_one (hw ▸ Γ.strictWidthInfty_mem_strictPeriods) ?_ n
  intro z
  let T (a : ZMod q) := upperRightHom ((a.val:ℝ)/q)
  have hc (n : ℕ) : ∑ a : ZMod q, c a * ZMod.stdAddChar ((n:ZMod q)*a) = P n := by
    have hh := congrFun (ZMod.dft.symm_apply_apply P) (n:ZMod q)
    rw [ZMod.invDFT_apply] at hh
    simp only [smul_eq_mul,Finset.mul_sum] at hh
    rw [← hh]
    apply Finset.sum_congr rfl
    intro a _
    rw [mul_comm (n:ZMod q) a]
    dsimp [c]
    ring
  have hh := hasSum_sum (s := Finset.univ) (fun a (_ : a ∈ (Finset.univ : Finset (ZMod q))) =>
    (ModularForm.hasSum_qExpansion f zero_lt_one (by simp : (1:ℝ) ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods)
      (T a • z)).mul_left (c a))
  convert hh using 1
  · funext n
    rw [← hc n]
    simp only [T,translate_phase,Finset.sum_mul,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro a _
    ring
  · simp only [hg,translateSum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,T,translate_value]

/-- Arbitrary periodic changes of coefficients preserve cuspidality on a
width-one group and give a period-one Fricke transform at level Nq². -/
theorem periodic_coefficient_cusp {N q : ℕ} [NeZero N] [NeZero q]
    (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2) (P : ZMod q → ℂ) :
    ∃ Γ : Subgroup (GL (Fin 2) ℝ), Γ.IsArithmetic ∧ Γ.HasDetOne ∧ Γ.strictWidthInfty = 1 ∧
      1 ∈ (ConjAct.toConjAct (TauCeti.frickeGL ℝ (N*q^2))⁻¹ • Γ).strictPeriods ∧
      ∃ g : CuspForm Γ 2, ∀ n : ℕ, (qExpansion 1 g).coeff n = P n * (qExpansion 1 f).coeff n :=
  periodic_coefficient_cusp_of_dvd (dvd_mul_right N (q^2)) f P

/-- The first cusp function for an auxiliary quadratic character is precisely
the complete L-function of the twist times its omitted Euler polynomial. -/
theorem periodic_auxiliary_twist_cusp (F : TateLevelFrickeForms) (E : RationalCurve)
    (ξ : DirichletCharacter ℂ (residueClassModulus F.bsdInvariants E)) (hξ : ξ.IsQuadratic) :
    let N := curveAlgorithmicConductor E
    letI : NeZero N := ⟨curveAlgorithmicConductor_ne_zero E⟩
    let q := residueClassModulus F.bsdInvariants E
    let W := twistAt E (characterTwistParameter ξ)
    ∃ Γ : Subgroup (GL (Fin 2) ℝ), ∃ hΓ : Γ.IsArithmetic, letI := hΓ; Γ.HasDetOne ∧ Γ.strictWidthInfty = 1 ∧
      1 ∈ (ConjAct.toConjAct (TauCeti.frickeGL ℝ (N*q^2))⁻¹ • Γ).strictPeriods ∧
      ∃ g : CuspForm Γ 2, ModularForm.L (by decide : (0:ℤ)<2) g =
        F.bsdInvariants.lFunction W * rationalOmittedPolynomialProduct W (2*N) := by
  let I := F.bsdInvariants
  let N := curveAlgorithmicConductor E
  let q := residueClassModulus I E
  let κ := characterTwistParameter ξ
  let W := twistAt E κ
  let : NeZero N := ⟨curveAlgorithmicConductor_ne_zero E⟩
  obtain ⟨Γ,hΓ,dΓ,hw,hW,g,hg⟩ := periodic_coefficient_cusp (F.form E) (fun a => ξ a)
  let := hΓ
  let := dΓ
  refine ⟨Γ,hΓ,dΓ,hw,hW,g,?_⟩
  have hs : Squarefree κ.natAbs := by
    rw [show κ.natAbs = _ from characterTwistParameter_natAbs ξ]
    exact squarefree_squarefreePart _
  apply entire_eq_of_eq_rightHalfPlane (CuspForm.differentiable_L (by decide) g)
    ((I.lFunction_entire W).mul (rationalOmittedPolynomialProduct_differentiable W (2*N))) 3
  intro z hz
  let s : ℂ := z-1/2
  have hsz : s+1/2=z := sub_add_cancel .. 
  have hsRe : 2 < s.re := by dsimp [s]; simp only [Complex.div_ofNat_re,Complex.one_re]; linarith
  have hi := (rationalIncompleteL_eq_series I E κ hsRe).trans (incompleteLSeries_eq_jacobi I E
    (Int.natAbs_ne_zero.mp hs.ne_zero) hs s (rationalPlaceGoodAt_of_algorithmicConductor_dvd E (F.conductor_dvd_twice E)))
  change I.lFunction W (s+1/2) * rationalOmittedPolynomialProduct W (2*N) (s+1/2) = _ at hi
  rw [hsz] at hi
  change _ = I.lFunction W z * rationalOmittedPolynomialProduct W (2*N) z
  rw [hi]
  have hL := CuspForm.LSeries_qExpansion_coeff_eq (by decide : (0:ℤ)<2) g (s := z) (by norm_num; linarith)
  rw [hw,Complex.ofReal_one,Complex.one_cpow,one_mul] at hL
  rw [← hL]
  congr 1
  funext n
  rw [hg,F.coeff_eq]
  by_cases hn : n.Coprime (2*I.conductor E)
  · rw [ite_eq_left hn]
    by_cases hn0 : n=0
    · simp [hn0]
    · rw [characterTwistParameter_apply ξ hξ hn0 (Nat.coprime_mul_iff_right.mp hn).1
        ((coprime_residueClassModulus_iff (I := I) E n).mpr hn)]
  · rw [ite_eq_right hn,MulChar.map_nonunit _ (fun h => hn ((coprime_residueClassModulus_iff (I := I) E n).mp
      ((ZMod.isUnit_iff_coprime _ _).mp h))),zero_mul]

end
end AbcLFunctions
