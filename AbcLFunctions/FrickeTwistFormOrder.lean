import AbcLFunctions.FrickeTwistCentralOrder
import AbcLFunctions.FrickeTwistSymbols

namespace AbcLFunctions
open UpperHalfPlane DirichletSide
open scoped MatrixGroups ModularForm

/-- A width-one cusp form whose Fourier expansion is the primitive character
twist has the same central order as the actual Hasse–Weil twist. -/
theorem frickeTwistForm_center_order (F : TateLevelFrickeForms)
    (E : RationalCurve) {D : ℤ} (hD : D % 4 = 1) (hSq : Squarefree D.natAbs)
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] [Γ.HasDetOne]
    (hw : Γ.strictWidthInfty = 1) (g : CuspForm Γ 2)
    (hg : ∀ n : ℕ, (qExpansion 1 g).coeff n =
      squarefreeJacobiChar D.natAbs (n : ZMod D.natAbs) * (qExpansion 1 (F.form E)).coeff n) :
    analyticOrderAt (ModularForm.L (by decide : (0 : ℤ)<2) g) 1 =
      analyticOrderAt (F.bsdInvariants.lFunction (twistAt E D)) 1 := by
  let I := F.bsdInvariants
  have hD₀ : D ≠ 0 := by intro h; simp [h] at hD
  apply characterTwist_center_order (squarefreeJacobiChar D.natAbs) I E hD₀ hSq
    (M := 2*I.conductor E) (mul_ne_zero (by decide) (I.conductor_pos E).ne')
    (dvd_mul_right 2 _) (rationalPlaceGoodAt_of_algorithmicConductor_dvd E (F.conductor_dvd_twice E))
    _ _ (CuspForm.differentiable_L _ g) (B := 2)
  · intro z hz
    have h := CuspForm.LSeries_qExpansion_coeff_eq (by decide : (0:ℤ)<2) g (s := z) (by
      norm_num
      exact hz)
    simpa only [hw, Complex.ofReal_one, Complex.one_cpow, one_mul, hg, F.coeff_eq] using h.symm
  · intro p hp hc
    have h₂ : p ≠ 2 := by
      rintro rfl
      exact Nat.prime_two.coprime_iff_not_dvd.mp hc (dvd_mul_right 2 _)
    simpa only [oddDiscriminantLocalSymbol, ite_eq_right h₂] using signedJacobi_prime hD hSq hp

end AbcLFunctions
