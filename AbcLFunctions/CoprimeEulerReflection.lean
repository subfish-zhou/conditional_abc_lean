import AbcLFunctions.FrickeTwistCentralOrder
import AbcLFunctions.FrickeTwistSymbols
import AbcLFunctions.FrickeTwistForm
import AbcLFunctions.CoprimeEulerCancellation

namespace AbcLFunctions
open DirichletSide UpperHalfPlane TauCeti
open scoped MatrixGroups ModularForm
noncomputable section

private theorem gammaC_ne_zero_of_pos {u : ℂ} (hu : 0 < u.re) : Complex.Gammaℂ u ≠ 0 := by
  rw [Complex.Gammaℂ_def]
  exact mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))))) (Complex.Gamma_ne_zero_of_re_pos hu)

private theorem weight_two_L_reflection {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] [Γ.HasDetOne]
    (f : CuspForm Γ 2) (M : ℕ) [NeZero M] (ev : ℂ)
    (hev : (f : ℍ → ℂ) ∣[(2:ℤ)] frickeGL ℝ M = ev • (f : ℍ → ℂ))
    (z : ℂ) (h : 0 < z.re) (h' : z.re < 2) :
    Complex.Gammaℂ (2-z) * ModularForm.L (by decide : (0:ℤ)<2) f (2-z) =
      -ev * Complex.exp ((Real.log M : ℂ)*(z-1)) * (Complex.Gammaℂ z * ModularForm.L (by decide) f z) := by
  let L := ModularForm.L (by decide : (0:ℤ)<2) f
  let v := 2-z
  have hv : 0 < v.re := by dsimp [v]; norm_num [Complex.sub_re]; linarith
  have hg : ((ev • f : CuspForm Γ 2) : ℍ → ℂ) =
      (Real.sqrt M : ℂ) ^ (2-(2:ℤ)) • ((f : ℍ → ℂ) ∣[(2:ℤ)] frickeGL ℝ M) := by
    rw [hev]; simp
  have he := CuspForm.frickeCompletedL_sub_eq_I_zpow_mul f (ev • f) M hg z
  rw [CuspForm.frickeCompletedL_smul] at he
  have hi : Complex.I^(2:ℤ) = -1 := by norm_num [Complex.I_sq]
  rw [hi] at he
  have hc (u : ℂ) (hu : 0 < u.re) :
      f.frickeCompletedL (M.toPNat (NeZero.pos M)) u = (M:ℂ)^(u/2)*(Complex.Gammaℂ u*L u/2) := by
    have hn : u ≠ 0 := fun hh => by simp [hh] at hu
    rw [CuspForm.frickeCompletedL_eq_cpow_mul_Λ _ _ (by decide : (0:ℤ)<2)]
    dsimp only [L]
    rw [ModularForm.L_apply_of_ne_zero _ _ hn]
    field_simp [gammaC_ne_zero_of_pos hu]
    exact mul_comm _ _
  change f.frickeCompletedL (M.toPNat (NeZero.pos M)) v =
    -1 * (ev * f.frickeCompletedL (M.toPNat (NeZero.pos M)) z) at he
  rw [hc v hv,hc z h] at he
  have hM : (M:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hlevel : (M:ℂ)^(z/2) = (M:ℂ)^(v/2)*Complex.exp ((Real.log M:ℂ)*(z-1)) := by
    rw [Complex.cpow_def_of_ne_zero hM,Complex.cpow_def_of_ne_zero hM,← Complex.exp_add,
      ← Complex.ofReal_natCast,← Complex.ofReal_log (Nat.cast_nonneg M)]
    congr 1
    dsimp only [v]
    ring
  rw [hlevel] at he
  apply mul_left_cancel₀ (Complex.cpow_ne_zero_iff.mpr (Or.inl hM) : (M:ℂ)^(v/2) ≠ 0)
  change _ * (Complex.Gammaℂ v*L v) = _ * (-ev * _ * (Complex.Gammaℂ z * L z))
  linear_combination 2 * he

/-- Comparing the two Fricke equations leaves only their eigenvalue ratio and
the ratio of the levels in the reflection of the finite Euler products. -/
theorem coprime_euler_reflection (F : TateLevelFrickeForms) (E : RationalCurve) {D : ℤ}
    (h4 : D % 4 = 1) (hS : Squarefree D.natAbs) (hc : D.natAbs.Coprime (2*curveAlgorithmicConductor E)) :
    let N := curveAlgorithmicConductor E
    let d := D.natAbs
    let χ := squarefreeJacobiChar d
    let W := twistAt E D
    let A := characterOmittedFactors χ E (2*N)
    let B := rationalOmittedPolynomialProduct W (2*N)
    let c := F.eigenvalue E * χ (-(N : ZMod d)) / F.eigenvalue W
    let k := Real.log (N*d^2 : ℕ) - Real.log (curveAlgorithmicConductor W)
    ∀ z : ℂ, A z * B (2-z) = c * Complex.exp ((k:ℂ)*(z-1)) * B z * A (2-z) := by
  dsimp only
  let I := F.bsdInvariants
  let N := curveAlgorithmicConductor E
  let d := D.natAbs
  let χ := squarefreeJacobiChar d
  let W := twistAt E D
  let M := N*d^2
  let Q := curveAlgorithmicConductor W
  let A := characterOmittedFactors χ E (2*N)
  let B := rationalOmittedPolynomialProduct W (2*N)
  let H := I.lFunction W
  let ev := F.eigenvalue E * χ (-(N:ZMod d))
  let e := F.eigenvalue W
  let k := Real.log M - Real.log Q
  let : NeZero N := ⟨curveAlgorithmicConductor_ne_zero E⟩
  let : NeZero d := ⟨hS.ne_zero⟩
  let : NeZero Q := ⟨curveAlgorithmicConductor_ne_zero W⟩
  let : NeZero M := ⟨mul_ne_zero (NeZero.ne N) (pow_ne_zero 2 (NeZero.ne d))⟩
  have hcop : N.Coprime d := (Nat.coprime_mul_iff_right.mp hc).2.symm
  have hodd : Odd d := Nat.coprime_two_right.mp (Nat.coprime_mul_iff_right.mp hc).1
  obtain ⟨Γ,hΓ,dΓ,hw,g,hg,hgW⟩ := exists_quadraticTwist_frickeForm hcop χ
    (squarefreeJacobiChar_isPrimitive hS hodd) (squarefreeJacobiChar_quadratic d)
    (F.form E) (F.eigenvalue E) (F.fricke_eq E)
  let := hΓ
  let := dΓ
  let G := ModularForm.L (by decide : (0:ℤ)<2) g
  have hD : D ≠ 0 := by omega
  have hM : 2*N ≠ 0 := mul_ne_zero (by decide) (NeZero.ne N)
  have hid := characterTwist_eq_incomplete χ I E hD hS hM (dvd_mul_right 2 _)
    (rationalPlaceGoodAt_of_algorithmicConductor_dvd E (F.conductor_dvd_twice E)) (fun p hp hpM => by
      have ht : p ≠ 2 := by rintro rfl; exact Nat.prime_two.coprime_iff_not_dvd.mp hpM (dvd_mul_right 2 _)
      simpa only [χ,oddDiscriminantLocalSymbol,ite_eq_right ht] using signedJacobi_prime h4 hS hp)
    G (CuspForm.differentiable_L (by decide : (0:ℤ)<2) g) (B := 2) (fun z hz => by
      have hq := CuspForm.LSeries_qExpansion_coeff_eq (by decide : (0:ℤ)<2) g (s := z) (by norm_num; exact hz)
      simpa only [G,χ,hw,Complex.ofReal_one,Complex.one_cpow,one_mul,hg,F.coeff_eq] using hq.symm)
  have eq (z : ℂ) : G z*A z = H z*B z := congrFun hid z
  have hA : Differentiable ℂ A := characterOmittedFactors_differentiable χ E (2*N)
  have hB : Differentiable ℂ B := rationalOmittedPolynomialProduct_differentiable W (2*N)
  have he : e ≠ 0 := by
    have hh : ‖e‖ = 1 := F.bsdFrickeForms.norm_eigenvalue W
    exact norm_ne_zero_iff.mp (hh.trans_ne one_ne_zero)
  change ∀ z : ℂ, A z*B (2-z) = ev/e * Complex.exp ((k:ℂ)*(z-1)) * B z * A (2-z)
  apply entire_cancel_on_central_strip (H := H) (I.lFunction_entire W) (by fun_prop)
    (by fun_prop) (ellipticL_exists_ne_zero I W)
  intro z hz hz'
  let v := 2-z
  let X := Complex.exp ((Real.log Q:ℂ)*(z-1))
  let Y := Complex.exp ((Real.log M:ℂ)*(z-1))
  let Z := Complex.exp ((k:ℂ)*(z-1))
  have hx : X ≠ 0 := Complex.exp_ne_zero _
  have hz0 : 0 < z.re := by linarith
  have hz2 : z.re < 2 := by linarith
  have hX : X*Z = Y := by
    dsimp [X,Y,Z,k]
    rw [← Complex.exp_add,Complex.ofReal_sub]
    congr 1
    ring
  have hW : Complex.Gammaℂ v*H v = -e * X * (Complex.Gammaℂ z*H z) :=
    weight_two_L_reflection (F.form W) Q e (F.fricke_eq W) z hz0 hz2
  have hG : Complex.Gammaℂ v*G v = -ev * Y * (Complex.Gammaℂ z*G z) :=
    weight_two_L_reflection g M ev hgW z hz0 hz2
  have hprod : e*X*Complex.Gammaℂ z*(H z*(A z*B v)) =
      ev*Y*Complex.Gammaℂ z*(H z*(B z*A v)) := by
    linear_combination A z*B v*hW - A z*A v*hG + Complex.Gammaℂ v*A z*eq v +
      ev*Y*Complex.Gammaℂ z*A v*eq z
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero he hx) (gammaC_ne_zero_of_pos hz0))
  change e*X*Complex.Gammaℂ z*(H z*(A z*B v)) =
    e*X*Complex.Gammaℂ z*(H z*(ev/e*Z*B z*A v))
  rw [hprod,← hX]
  field_simp

end
end AbcLFunctions
