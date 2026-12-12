import AbcLFunctions.FrickeCentralSign
import AbcLFunctions.GeometricMain

/-! The Fricke sign is determined by the order of the ordinary weight-two L-function at one. -/

namespace AbcLFunctions
open Complex Filter Set UpperHalfPlane
open scoped Topology MatrixGroups ModularForm
noncomputable section

theorem ellipticL_order_finite (I : CurveInvariants) (E : RationalCurve) :
    analyticOrderAt (I.lFunction E) 1 ≠ ⊤ := by
  intro ht
  have hzero : I.lFunction E = 0 := AnalyticOnNhd.eq_of_eventuallyEq
    (fun z _ => (I.lFunction_entire E).analyticAt z)
    (fun z _ => (differentiable_const (0 : ℂ)).analyticAt z) (analyticOrderAt_eq_top.mp ht)
  let a := fun n => (E.val.LFunction n : ℂ)
  have hlarge : (fun x : ℝ => LSeries a (x : ℂ)) =ᶠ[atTop] 0 := by
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
    simpa only [a, hzero, Pi.zero_apply, WeierstrassCurve.LSeries, Function.comp_def] using (I.lFunction_eq_series E x hx).symm
  have habs : LSeries.abscissaOfAbsConv a < ⊤ :=
    (rationalLFunction_summable E (s := (5:ℂ)) (by norm_num)).abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)
  have h := ((LSeries_eventually_eq_zero_iff'.mp hlarge).resolve_right habs.ne) 1 one_ne_zero
  simp [a, rationalLFunction_coeff_one] at h

theorem weightTwo_fricke_sign_eq_order {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] [Γ.HasDetOne]
    (f : CuspForm Γ 2) (N : ℕ) [NeZero N] (η : ℂ)
    (hη : (f : ℍ → ℂ) ∣[(2:ℤ)] TauCeti.frickeGL ℝ N = η • (f : ℍ → ℂ))
    (hfin : analyticOrderAt (ModularForm.L (by decide : (0:ℤ)<2) f) 1 ≠ ⊤) :
    -η = (-1)^analyticOrderNatAt (ModularForm.L (by decide : (0:ℤ)<2) f) 1 := by
  let hk : (0:ℤ) < 2 := by decide
  let C := f.frickeCompletedL (N.toPNat (NeZero.pos N))
  have hC : Differentiable ℂ C := f.differentiable_frickeCompletedL _ hk
  let U (s : ℂ) := (2 * (Gammaℂ s)⁻¹) / (N:ℂ)^(s/2)
  have hn : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hn' (z : ℂ) : (N:ℂ)^(z/2) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hn)
  have hU : Differentiable ℂ U := by
    apply (Complex.differentiable_Gammaℂ_inv.const_mul 2).div _ hn'
    exact (differentiable_const_cpow_of_neZero (N:ℂ)).comp (differentiable_id.div_const _)
  have hU₁ : U 1 ≠ 0 := by
    unfold U
    rw [Gammaℂ_one]
    exact div_ne_zero (mul_ne_zero (by norm_num) (inv_ne_zero (div_ne_zero one_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)))) (hn' 1)
  have hmatch : ModularForm.L hk f =ᶠ[𝓝 (1:ℂ)] U * C := by
    filter_upwards [isOpen_ne.mem_nhds (show (1:ℂ) ≠ 0 by norm_num)] with s hs
    rw [Pi.mul_apply, ModularForm.L_apply_of_ne_zero _ _ hs]
    unfold U C
    rw [CuspForm.frickeCompletedL_eq_cpow_mul_Λ _ _ hk]
    change _ = (2 * (Gammaℂ s)⁻¹ / (N:ℂ)^(s/2)) * ((N:ℂ)^(s/2)*_)
    rw [div_mul_eq_mul_div, mul_left_comm _ ((N:ℂ)^(s/2)), mul_div_cancel_left₀ _ (hn' s)]
    ring
  have hord := analyticOrderAt_congr hmatch
  rw [analyticOrderAt_mul (hU.analyticAt _) (hC.analyticAt _),
    (hU.analyticAt _).analyticOrderAt_eq_zero.mpr hU₁, zero_add] at hord
  have hg : ((η • f : CuspForm Γ 2) : ℍ → ℂ) =
      (Real.sqrt N : ℂ) ^ (2-(2:ℤ)) • ((f : ℍ → ℂ) ∣[(2:ℤ)] TauCeti.frickeGL ℝ N) := by
    rw [hη]; simp
  have hFE (z : ℂ) : C (2*1-z) = (-η)* C z := by
    have h := CuspForm.frickeCompletedL_sub_eq_I_zpow_mul f (η • f) N hg z
    rw [CuspForm.frickeCompletedL_smul] at h
    simpa [C, show Complex.I ^ (2:ℤ) = -1 by rw [show (2:ℤ) = ((2:ℕ):ℤ) by decide, zpow_natCast, Complex.I_sq]] using h
  have h := reflection_multiplier_at_center (hC.analyticAt _) (hord ▸ hfin)
    (w := fun _ => -η) continuousAt_const (Eventually.of_forall hFE)
  simpa only [analyticOrderNatAt, hord] using h

end
end AbcLFunctions
