import AbcLFunctions.PeriodicTwistCusp
namespace AbcLFunctions
open DirichletSide Matrix Matrix.GeneralLinearGroup UpperHalfPlane
open scoped MatrixGroups ModularForm Pointwise
noncomputable section
/-- The first cusp function for an auxiliary quadratic character is precisely
the complete L-function of the twist times its omitted Euler polynomial. -/
theorem periodic_supported_twist_cusp (F : TateLevelFrickeForms) (E : RationalCurve)
    (κ : ℤ) (hκ : SquarefreeTwist κ) (hsup : κ.natAbs ∣ 2*curveAlgorithmicConductor E) :
    let N := curveAlgorithmicConductor E
    letI : NeZero N := ⟨curveAlgorithmicConductor_ne_zero E⟩
    let q := 8*N
    let W := twistAt E κ
    ∃ Γ : Subgroup (GL (Fin 2) ℝ), ∃ hΓ : Γ.IsArithmetic, letI := hΓ; Γ.HasDetOne ∧ Γ.strictWidthInfty = 1 ∧
      1 ∈ (ConjAct.toConjAct (TauCeti.frickeGL ℝ (q^2))⁻¹ • Γ).strictPeriods ∧
      ∃ g : CuspForm Γ 2, ModularForm.L (by decide : (0:ℤ)<2) g =
        F.bsdInvariants.lFunction W * rationalOmittedPolynomialProduct W (2*N) := by
  let I := F.bsdInvariants
  let N := curveAlgorithmicConductor E
  let q := 8*N
  let W := twistAt E κ
  let : NeZero N := ⟨curveAlgorithmicConductor_ne_zero E⟩
  let P (a : ZMod q) : ℂ := if a.val.Coprime (2*N) then (jacobiSym κ a.val : ℂ) else 0
  have hperiod (n : ℕ) : P n = if n.Coprime (2*N) then (jacobiSym κ n : ℂ) else 0 := by
    have d : 2*N ∣ q := ⟨4, by dsimp [q]; ring⟩
    have dx : 4*κ.natAbs ∣ q := by
      convert Nat.mul_dvd_mul_left 4 hsup using 1; dsimp [q,N]; ring
    have hcop : (n%q).Coprime (2*N) ↔ n.Coprime (2*N) := by
      simp only [Nat.Coprime,((Nat.mod_modEq n q).of_dvd d).gcd_eq]
    simp only [P,ZMod.val_natCast,hcop]
    split_ifs with hn
    · have ho := (Nat.coprime_mul_iff_right.mp hn).1.odd_of_right
      have ho' : Odd (n%q) := ho.mod_even (by dsimp [q]; exact Even.mul_right (by decide) N)
      rw [jacobiSym.mod_right κ ho',Nat.mod_mod_of_dvd n dx,← jacobiSym.mod_right κ ho]
    · rfl
  obtain ⟨Γ,hΓ,dΓ,hw,hW,g,hg⟩ := periodic_coefficient_cusp_of_dvd (r := 1) (q := q)
    (show N ∣ 1*q^2 by rw [one_mul]; exact (dvd_mul_left N 8).trans (dvd_pow_self q (by decide))) (F.form E) P
  let := hΓ
  let := dΓ
  refine ⟨Γ,hΓ,dΓ,hw,by simpa only [one_mul] using hW,g,?_⟩
  have hs := hκ.2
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
  rw [hperiod]
  change (if n.Coprime (2*N) then (jacobiSym κ n : ℂ) else 0) * _ = if n.Coprime (2*N) then _ else 0
  split_ifs <;> simp

end
end AbcLFunctions

