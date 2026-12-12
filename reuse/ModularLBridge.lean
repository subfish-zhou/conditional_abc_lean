import TauCeti.NumberTheory.ModularForms.LFunction.FunctionalEquation
import AbcLFunctions.EllipticModularL

open Matrix.SpecialLinearGroup CongruenceSubgroup TauCeti UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace AbcLFunctions.ModularLBridge

noncomputable section

variable {N : ℕ} [NeZero N]

abbrev WeightTwoCuspForm (N : ℕ) := CuspForm ((Gamma1 N).map (mapGL ℝ)) 2

/-- The classical completed L-function shifted to center 1/2. -/
def unitaryCompleted (f : WeightTwoCuspForm N) (s : ℂ) : ℂ :=
  f.frickeCompletedL (N.toPNat (NeZero.pos N)) (s + 1 / 2)

theorem differentiable_unitaryCompleted (f : WeightTwoCuspForm N) :
    Differentiable ℂ (unitaryCompleted f) :=
  (f.differentiable_frickeCompletedL (N.toPNat (NeZero.pos N)) (by decide)).comp
    (differentiable_id.add (differentiable_const _))

theorem unitaryCompleted_one_sub (f : WeightTwoCuspForm N) (η : ℂ)
    (hη : normalizedFrickeOperatorCusp 2 f = η • f) (s : ℂ) :
    unitaryCompleted f (1 - s) = (-η) * unitaryCompleted f s := by
  have h := CuspForm.frickeCompletedL_functional_equation_gamma1 f (by decide) (s + 1 / 2)
  rw [hη, CuspForm.frickeCompletedL_smul] at h
  unfold unitaryCompleted
  rw [show (1 - s + 1 / 2 : ℂ) = (((2 : ℤ) : ℂ) - (s + 1 / 2)) by push_cast; ring, h]
  have hi : Complex.I ^ (2 : ℤ) = -1 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by decide, zpow_natCast, Complex.I_sq]
  rw [hi, neg_one_mul, neg_mul]

theorem gamma0_unitary_fricke_functional_equation
    (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2) (η : ℂ)
    (hη : (f : ℍ → ℂ) ∣[(2 : ℤ)] frickeGL ℝ N = η • (f : ℍ → ℂ)) (s : ℂ) :
    f.frickeCompletedL (N.toPNat (NeZero.pos N)) (1 - s + 1 / 2) =
      (-η) * f.frickeCompletedL (N.toPNat (NeZero.pos N)) (s + 1 / 2) := by
  have hg : ((η • f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2) : ℍ → ℂ) =
      (Real.sqrt N : ℂ) ^ (2 - (2 : ℤ)) • ((f : ℍ → ℂ) ∣[(2 : ℤ)] frickeGL ℝ N) := by
    rw [hη]
    simp
  have h := CuspForm.frickeCompletedL_sub_eq_I_zpow_mul f (η • f) N hg (s + 1 / 2)
  rw [CuspForm.frickeCompletedL_smul] at h
  rw [show (1 - s + 1 / 2 : ℂ) = (((2 : ℤ) : ℂ) - (s + 1 / 2)) by push_cast; ring, h]
  have hi : Complex.I ^ (2 : ℤ) = -1 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by decide, zpow_natCast, Complex.I_sq]
  rw [hi, neg_one_mul, neg_mul]

/-- Complete the actual rational Hasse–Weil L-function, in the unitary normalization. -/
def completedEllipticL (I : CurveInvariants) (E : RationalCurve) (s : ℂ) : ℂ :=
  let u := s + 1 / 2
  (I.conductor E : ℂ) ^ (u / 2) * (Complex.Gammaℂ u / 2) * I.lFunction E u

/-- A coefficient match and the Fricke eigenvalue of the attached form give
the functional equation of the actual elliptic L-function in the central strip. -/
theorem completedEllipticL_functionalEquation (I : CurveInvariants) (E : RationalCurve)
    (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2)
    (hlevel : N = I.conductor E)
    (hmatch : ∀ n : ℕ, (qExpansion 1 f).coeff n = (E.val.LFunction n : ℂ))
    (η : ℂ) (hη : (f : ℍ → ℂ) ∣[(2 : ℤ)] frickeGL ℝ N = η • (f : ℍ → ℂ))
    (s : ℂ) (hs : -(1 / 2 : ℝ) < s.re) (hs' : s.re < (3 / 2 : ℝ)) :
    completedEllipticL I E (1 - s) = (-η) * completedEllipticL I E s := by
  have hk : (0 : ℤ) < 2 := by decide
  obtain ⟨hentire, hseries⟩ := cuspForm_L_eq_elliptic_series E N f hmatch
  have hL : ModularForm.L hk f = I.lFunction E := entire_eq_of_eq_rightHalfPlane
    hentire (I.lFunction_entire E) 2 (fun z hz => (hseries z hz).trans (I.lFunction_eq_series E z hz).symm)
  have heq (x : ℂ) (hx : 0 < (x + 1 / 2).re) :
      f.frickeCompletedL (N.toPNat (NeZero.pos N)) (x + 1 / 2) = completedEllipticL I E x := by
    let u : ℂ := x + 1 / 2
    change 0 < u.re at hx
    have hu : u ≠ 0 := fun hz => by simp only [hz, Complex.zero_re, lt_self_iff_false] at hx
    have hGamma : Complex.Gammaℂ u ≠ 0 := by
      rw [Complex.Gammaℂ_def]
      exact mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.cpow_ne_zero_iff.mpr (Or.inl (by
          exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))))
        (Complex.Gamma_ne_zero_of_re_pos hx)
    rw [CuspForm.frickeCompletedL_eq_cpow_mul_Λ _ _ hk]
    change (N : ℂ) ^ (u / 2) * ModularForm.Λ hk f u =
      (I.conductor E : ℂ) ^ (u / 2) * (Complex.Gammaℂ u / 2) * I.lFunction E u
    rw [← hlevel, ← hL, ModularForm.L_apply_of_ne_zero hk f hu]
    field_simp
  have hhalf : (1 / 2 : ℂ).re = (1 / 2 : ℝ) := by
    norm_num [Complex.div_re, Complex.normSq_apply]
  have hx : 0 < (s + 1 / 2).re := by
    rw [Complex.add_re, hhalf]
    linarith
  have hx' : 0 < (1 - s + 1 / 2).re := by
    rw [Complex.add_re, Complex.sub_re, Complex.one_re, hhalf]
    linarith
  simpa only [heq s hx, heq (1 - s) hx'] using gamma0_unitary_fricke_functional_equation f η hη s

def unitaryCoefficients (f : WeightTwoCuspForm N) (n : ℕ) : ℂ :=
  (qExpansion 1 f).coeff n / (n : ℂ) ^ (1 / 2 : ℂ)

theorem LSeries_unitaryCoefficients_eq (f : WeightTwoCuspForm N) (s : ℂ)
    (hs : 3 / 2 < s.re) :
    LSeries (unitaryCoefficients f) s = ModularForm.L (by decide) f (s + 1 / 2) := by
  have hshift : LSeries (unitaryCoefficients f) s =
      LSeries (fun n ↦ (qExpansion 1 f).coeff n) (s + 1 / 2) := by
    unfold LSeries
    apply tsum_congr
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, unitaryCoefficients,
        div_div, mul_comm ((n : ℂ) ^ (1 / 2 : ℂ)),
        ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn)]
  rw [hshift]
  have h := CuspForm.LSeries_qExpansion_coeff_eq (f := f) (s := s + 1 / 2)
    (by decide : (0 : ℤ) < 2) (by
      rw [Complex.add_re]
      norm_num [Complex.div_re] at *
      linarith)
  simpa using h

#print axioms CuspForm.hasEntireExtension_qExpansion_coeff
#print axioms CuspForm.frickeCompletedL_functional_equation_gamma1
#print axioms differentiable_unitaryCompleted
#print axioms unitaryCompleted_one_sub
#print axioms gamma0_unitary_fricke_functional_equation
#print axioms completedEllipticL_functionalEquation
#print axioms LSeries_unitaryCoefficients_eq

end

end AbcLFunctions.ModularLBridge
