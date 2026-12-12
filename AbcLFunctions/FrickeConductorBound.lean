import AbcLFunctions.SupportedTwistCusp
import AbcLFunctions.ReflectedEulerLower
import AbcLFunctions.GeneralReflectionConductor
import AbcLFunctions.CoprimeEulerReflection

namespace AbcLFunctions
open DirichletSide Matrix Matrix.GeneralLinearGroup UpperHalfPlane CongruenceSubgroup TauCeti Filter
open scoped MatrixGroups ModularForm Pointwise Topology
noncomputable section

private theorem width_one_fricke_companion {Γ : Subgroup (GL (Fin 2) ℝ)}
    [Γ.IsArithmetic] [Γ.HasDetOne] (M : ℕ) [NeZero M] (g : CuspForm Γ 2)
    (hp : 1 ∈ (ConjAct.toConjAct (frickeGL ℝ M)⁻¹ • Γ).strictPeriods) :
    ∃ H : Subgroup (GL (Fin 2) ℝ), H.IsArithmetic ∧ H.HasDetOne ∧ H.strictWidthInfty = 1 ∧
      ∃ h : CuspForm H 2, (h : ℍ → ℂ) = (g : ℍ → ℂ) ∣[(2:ℤ)] frickeGL ℝ M := by
  let W := frickeGL ℝ M
  let K := ConjAct.toConjAct W⁻¹ • Γ
  let Γ₁ : Subgroup (GL (Fin 2) ℝ) := Gamma0 1
  let H := K⊓Γ₁
  have hr : map (Rat.castHom ℝ) (frickeGL ℚ M) = W := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [W,Matrix.GeneralLinearGroup.map_apply,coe_frickeGL]
  have : K.IsArithmetic := by
    have h := Subgroup.IsArithmetic.conj Γ (frickeGL ℚ M)⁻¹
    simpa only [K,map_inv,hr,ConjAct.toConjAct_inv] using h
  have : K.HasDetOne := inferInstanceAs (ConjAct.toConjAct W⁻¹ • Γ).HasDetOne
  refine ⟨H,inferInstanceAs (K⊓Γ₁).IsArithmetic,inferInstanceAs (K⊓Γ₁).HasDetOne,?_,
    (CuspForm.translate g W).restrict (show H ≤ K from inf_le_left),rfl⟩
  apply Subgroup.strictWidthInfty_eq_of_strictPeriods_eq_zmultiples _ zero_le_one
  have h1 : AddSubgroup.zmultiples (1:ℝ) ≤ K.strictPeriods :=
    (AddSubgroup.zmultiples_le).mpr hp
  ext x
  change (x ∈ K.strictPeriods ∧ x ∈ (Gamma0 1 : Subgroup (GL (Fin 2) ℝ)).strictPeriods) ↔ _
  rw [strictPeriods_Gamma0]
  exact ⟨And.right, fun hx => ⟨h1 hx,hx⟩⟩

theorem width_one_cusp_L_tendsto {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (g : CuspForm Γ 2) (hw : Γ.strictWidthInfty = 1) :
    Tendsto (fun x : ℝ => ModularForm.L (by decide : (0:ℤ)<2) g (x:ℂ)) atTop
      (𝓝 ((qExpansion 1 g).coeff 1)) := by
  have hb := CuspForm.abscissaOfAbsConv_qExpansion_coeff_le g
  have ht := LSeries.tendsto_atTop (hb.trans_lt (by norm_num; exact EReal.coe_lt_top (2:ℝ)))
  rw [hw] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (2:ℝ)] with x hx
  have he := CuspForm.LSeries_qExpansion_coeff_eq (by decide : (0:ℤ)<2) g (s := (x:ℂ)) (by norm_num; exact hx)
  simpa only [hw,Complex.ofReal_one,Complex.one_cpow,one_mul] using he

theorem attached_L_tendsto_one (F : TateLevelFrickeForms) (W : RationalCurve) :
    Tendsto (fun x : ℝ => F.bsdInvariants.lFunction W (x:ℂ)) atTop (𝓝 1) := by
  let : NeZero (curveAlgorithmicConductor W) := ⟨curveAlgorithmicConductor_ne_zero W⟩
  have h := width_one_cusp_L_tendsto (F.form W) (by simp)
  rwa [F.coeff_eq,rationalLFunction_coeff_one,Int.cast_one] at h

private theorem gammaC_ne_zero_of_pos {u : ℂ} (hu : 0 < u.re) : Complex.Gammaℂ u ≠ 0 := by
  rw [Complex.Gammaℂ_def]
  exact mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))))) (Complex.Gamma_ne_zero_of_re_pos hu)

private theorem companion_reflection {Γ K : Subgroup (GL (Fin 2) ℝ)}
    [Γ.IsArithmetic] [K.IsArithmetic] [K.HasDetOne] (f : CuspForm Γ 2) (g : CuspForm K 2) (M : ℕ) [NeZero M]
    (ev : ℂ) (hg : (f : ℍ → ℂ) ∣[(2:ℤ)] frickeGL ℝ M = ev • (g : ℍ → ℂ))
    (z : ℂ) (h : 0 < z.re) (h' : z.re < 2) :
    Complex.Gammaℂ (2-z) * ModularForm.L (by decide : (0:ℤ)<2) f (2-z) =
      -ev * Complex.exp ((Real.log M : ℂ)*(z-1)) * (Complex.Gammaℂ z * ModularForm.L (by decide) g z) := by
  let v := 2-z
  have hv : 0 < v.re := by dsimp [v]; norm_num [Complex.sub_re]; linarith
  have he := CuspForm.frickeCompletedL_sub_eq_I_zpow_mul f (ev • g) M (by rw [hg]; simp) z
  rw [CuspForm.frickeCompletedL_smul] at he
  have hi : Complex.I^(2:ℤ) = -1 := by norm_num [Complex.I_sq]
  rw [hi] at he
  have hc {G : Subgroup (GL (Fin 2) ℝ)} [G.IsArithmetic] (a : CuspForm G 2) (u : ℂ) (hu : 0 < u.re) :
      a.frickeCompletedL (M.toPNat (NeZero.pos M)) u = (M:ℂ)^(u/2)*(Complex.Gammaℂ u*ModularForm.L (by decide : (0:ℤ)<2) a u/2) := by
    have hn : u ≠ 0 := fun hh => by simp [hh] at hu
    rw [CuspForm.frickeCompletedL_eq_cpow_mul_Λ _ _ (by decide : (0:ℤ)<2)]
    rw [ModularForm.L_apply_of_ne_zero _ _ hn]
    field_simp [gammaC_ne_zero_of_pos hu]
    exact mul_comm _ _
  change f.frickeCompletedL (M.toPNat (NeZero.pos M)) v =
    -1 * (ev * g.frickeCompletedL (M.toPNat (NeZero.pos M)) z) at he
  rw [hc f v hv,hc g z h] at he
  have hM : (M:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hlevel : (M:ℂ)^(z/2) = (M:ℂ)^(v/2)*Complex.exp ((Real.log M:ℂ)*(z-1)) := by
    rw [Complex.cpow_def_of_ne_zero hM,Complex.cpow_def_of_ne_zero hM,← Complex.exp_add,
      ← Complex.ofReal_natCast,← Complex.ofReal_log (Nat.cast_nonneg M)]
    congr 1
    dsimp only [v]
    ring
  rw [hlevel] at he
  apply mul_left_cancel₀ (Complex.cpow_ne_zero_iff.mpr (Or.inl hM) : (M:ℂ)^(v/2) ≠ 0)
  change _ * (Complex.Gammaℂ v*ModularForm.L _ f v) = _ * (-ev * _ * (Complex.Gammaℂ z * ModularForm.L _ g z))
  linear_combination 2 * he


/-- Comparing the two completed functional equations cancels both gamma factors
and continues the reflected finite Euler polynomial to all complex arguments. -/
private theorem companion_L_identity (F : TateLevelFrickeForms) (W : RationalCurve) (m M : ℕ) [NeZero M]
    {Γ K : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] [K.IsArithmetic] [K.HasDetOne]
    (f : CuspForm Γ 2) (g : CuspForm K 2)
    (hg : (g : ℍ → ℂ) = (f : ℍ → ℂ) ∣[(2:ℤ)] frickeGL ℝ M)
    (hf : ModularForm.L (by decide : (0:ℤ)<2) f = F.bsdInvariants.lFunction W * rationalOmittedPolynomialProduct W m) :
    ∀ z : ℂ, ModularForm.L (by decide : (0:ℤ)<2) g z =
      F.eigenvalue W * Complex.exp (((Real.log (curveAlgorithmicConductor W) - Real.log M : ℝ):ℂ)*(z-1)) *
        F.bsdInvariants.lFunction W z * rationalOmittedPolynomialProduct W m (2-z) := by
  let Q := curveAlgorithmicConductor W
  let : NeZero (curveAlgorithmicConductor W) := ⟨curveAlgorithmicConductor_ne_zero W⟩
  let H := F.bsdInvariants.lFunction W
  let B := rationalOmittedPolynomialProduct W m
  let G := ModularForm.L (by decide : (0:ℤ)<2) g
  let e := F.eigenvalue W
  let k := Real.log Q - Real.log M
  have hB : Differentiable ℂ B := rationalOmittedPolynomialProduct_differentiable W m
  have hH : Differentiable ℂ H := F.bsdInvariants.lFunction_entire W
  have hG : Differentiable ℂ G := CuspForm.differentiable_L (by decide) g
  let V := fun z : ℂ => e * Complex.exp ((k:ℂ)*(z-1)) * H z * B (2-z)
  have hV : Differentiable ℂ V := by dsimp only [V]; fun_prop
  apply entire_cancel_on_central_strip (H := fun _ => 1) (differentiable_const _) hG hV ⟨0,one_ne_zero⟩
  intro z hz hz'
  have hp : 0 < z.re := by linarith
  have h2 : z.re < 2 := by linarith
  let v := 2-z
  let X := Complex.exp ((Real.log Q:ℂ)*(z-1))
  let Y := Complex.exp ((Real.log M:ℂ)*(z-1))
  let Z := Complex.exp ((k:ℂ)*(z-1))
  have hYZ : Y*Z=X := by
    dsimp only [X,Y,Z,k]
    rw [← Complex.exp_add,Complex.ofReal_sub]
    congr 1
    ring
  have hW := companion_reflection (F.form W) (F.form W) Q e (F.fricke_eq W) z hp h2
  have hC := companion_reflection f g M 1 (by simpa using hg.symm) z hp h2
  change Complex.Gammaℂ v * H v = -e * X * (Complex.Gammaℂ z * H z) at hW
  rw [hf] at hC
  change Complex.Gammaℂ v * (H v* B v) = -(1:ℂ) * Y * (Complex.Gammaℂ z * G z) at hC
  simp only [one_mul]
  apply mul_left_cancel₀ (mul_ne_zero (Complex.exp_ne_zero _ : Y ≠ 0) (gammaC_ne_zero_of_pos hp))
  change Y * Complex.Gammaℂ z * G z = Y * Complex.Gammaℂ z * (e * Z * H z * B v)
  rw [← hYZ] at hW
  linear_combination hC - B v*hW

/-- A supported quadratic twist of any attached elliptic curve has algorithmic
conductor at most (8N)². -/
theorem supported_twist_conductor_le_quadratic (F : TateLevelFrickeForms) (E : RationalCurve)
    (κ : ℤ) (hκ : SquarefreeTwist κ) (hs : κ.natAbs ∣ 2*curveAlgorithmicConductor E) :
    curveAlgorithmicConductor (twistAt E κ) ≤ 64 * curveAlgorithmicConductor E ^ 2 := by
  let N := curveAlgorithmicConductor E
  let W := twistAt E κ
  let Q := curveAlgorithmicConductor W
  let M := (8*N)^2
  let : NeZero N := ⟨curveAlgorithmicConductor_ne_zero E⟩
  let : NeZero M := inferInstanceAs (NeZero ((8*N)^2))
  obtain ⟨Γ,hΓ,dΓ,_,hp,f,hf⟩ := periodic_supported_twist_cusp F E κ hκ hs
  let := hΓ
  let := dΓ
  obtain ⟨K,hK,dK,hw,g,hg⟩ := width_one_fricke_companion M f hp
  let := hK
  let := dK
  have he := companion_L_identity F W (2*N) M f g hg hf
  suffices Q ≤ M by simpa only [M,N,show ∀ n : ℕ, (8*n)^2 = 64*n^2 by intro n; ring] using this
  by_contra! h
  let k := Real.log Q - Real.log M
  have hk : 0 < k := sub_pos.mpr (Real.log_lt_log (by exact_mod_cast NeZero.pos M) (by exact_mod_cast h))
  have hexp : Tendsto (fun x : ℝ => Real.exp (k*(x-1))) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_atTop_add_const_right _ (-1:ℝ) tendsto_id).const_mul_atTop hk)
  have hG := (width_one_cusp_L_tendsto g hw).norm
  have hH := (attached_L_tendsto_one F W).norm
  rw [norm_one] at hH
  let K₀ := ‖(qExpansion 1 g).coeff 1‖+1
  have hu := hG.eventually_lt_const (by dsimp only [K₀]; linarith : ‖(qExpansion 1 g).coeff 1‖ < K₀)
  have hl := hH.eventually_const_lt (by norm_num : (1/2:ℝ)<1)
  have hb := rationalOmittedPolynomialProduct_left_eventually_one_le W (2*N)
  obtain ⟨x,hx,gx,hxH,bx⟩ := ((hexp.eventually_gt_atTop (2*K₀)).and (hu.and (hl.and hb))).exists
  have hh := congrArg norm (he (x:ℂ))
  have hnorm : ‖F.eigenvalue W‖ = 1 := F.bsdFrickeForms.norm_eigenvalue W
  rw [norm_mul,norm_mul,norm_mul,hnorm,one_mul,Complex.norm_exp] at hh
  change ‖ModularForm.L _ g (x:ℂ)‖ = Real.exp (((k:ℂ)*((x:ℂ)-1)).re) * _ * _ at hh
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.sub_re,Complex.ofReal_re,Complex.one_re] at hh
  have hlow := mul_le_mul_of_nonneg_left bx (mul_nonneg (Real.exp_pos (k*(x-1))).le (norm_nonneg (F.bsdInvariants.lFunction W (x:ℂ))))
  rw [mul_one,← hh] at hlow
  change ‖ModularForm.L _ g (x:ℂ)‖ < K₀ at gx
  change 1/2 < ‖F.bsdInvariants.lFunction W (x:ℂ)‖ at hxH
  nlinarith [mul_pos (Real.exp_pos (k*(x-1))) (sub_pos.mpr hxH)]

theorem general_character_twist_conductor_le_quadratic (F : TateLevelFrickeForms)
    (E : RationalCurve)
    (ξ : DirichletCharacter ℂ (residueClassModulus F.bsdInvariants E))
    (d : ℕ) (hd : Squarefree d) (hc : d.Coprime (2*curveAlgorithmicConductor E)) :
    curveAlgorithmicConductor (twistAt E (characterTwistParameter ξ*(d:ℤ))) ≤
      (64*curveAlgorithmicConductor E^2)*d^2 := by
  let κ := characterTwistParameter ξ
  have hs : Squarefree κ.natAbs := by
    rw [show κ.natAbs = _ from characterTwistParameter_natAbs ξ]
    exact squarefree_squarefreePart _
  have hk : SquarefreeTwist κ := ⟨Int.natAbs_ne_zero.mp hs.ne_zero, hs⟩
  have hsup := characterTwistParameter_abs_dvd_two_conductor (I := F.bsdInvariants) E ξ
  let i : {j : ℤ × ℕ // SeriesIndex (curveAlgorithmicConductor E) j} :=
    ⟨((d:ℤ),1),⟨⟨Int.natCast_ne_zero.mpr hd.ne_zero,by simpa,by simpa⟩,Nat.one_pos, Nat.coprime_one_left _⟩⟩
  obtain ⟨u,he⟩ := auxiliary_twist_conductor_eq_signed F E hk hsup i
  have hu : (u:ℤ).natAbs = 1 := by rcases Int.units_eq_one_or u with hu | hu <;> rw [hu] <;> decide
  have ha : (κ*(u:ℤ)).natAbs = κ.natAbs := by rw [Int.natAbs_mul,hu,mul_one]
  have hb := supported_twist_conductor_le_quadratic F E
    (κ := κ*(u:ℤ)) ⟨mul_ne_zero hk.1 u.ne_zero,ha ▸ hk.2⟩ (ha ▸ hsup)
  change curveAlgorithmicConductor (twistAt E (κ*(d:ℤ))) = _ * (d:ℤ).natAbs^2 at he
  rw [Int.natAbs_natCast] at he
  rw [show characterTwistParameter ξ = κ from rfl,he]
  exact Nat.mul_le_mul_right _ hb

theorem general_reflection_level_le_quadratic (F : TateLevelFrickeForms) (E : RationalCurve)
    (ξ : ProjectionChar (CurveResidueClasses F.bsdInvariants E))
    (C : CurveResidueClasses F.bsdInvariants E) :
    (F.paperReflectionClasses E).conductor ξ C ≤ 64*curveAlgorithmicConductor E^2 := by
  obtain ⟨u,he⟩ := paper_reflection_conductor_eq_signed_auxiliary F E ξ C
  let χ := squareClassDirichletCharacter ξ
  let κ := characterTwistParameter χ
  have hs : Squarefree κ.natAbs := by
    rw [show κ.natAbs = _ from characterTwistParameter_natAbs χ]
    exact squarefree_squarefreePart _
  have hu : (u:ℤ).natAbs = 1 := by rcases Int.units_eq_one_or u with hu | hu <;> rw [hu] <;> decide
  have ha : (κ*(u:ℤ)).natAbs = κ.natAbs := by rw [Int.natAbs_mul,hu,mul_one]
  rw [he]
  exact supported_twist_conductor_le_quadratic F E (κ := κ*(u:ℤ))
    ⟨mul_ne_zero (Int.natAbs_ne_zero.mp hs.ne_zero) u.ne_zero,ha ▸ hs⟩
    (ha ▸ characterTwistParameter_abs_dvd_two_conductor (I := F.bsdInvariants) E χ)

end
end AbcLFunctions
