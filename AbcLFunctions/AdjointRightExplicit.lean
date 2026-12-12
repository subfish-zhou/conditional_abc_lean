import AbcLFunctions.AdjointRightLower
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace AbcLFunctions
open Set
noncomputable section

/-- Comparison of the zeta tail with the integral from one to infinity. -/
theorem norm_real_zeta_add_one_le {h : ℝ} (hh : 0 < h) :
    ‖riemannZeta ((1+h : ℝ) : ℂ)‖ ≤ 1 + h⁻¹ := by
  let a := -(1+h)
  have ha : a < -1 := by dsimp [a]; linarith
  let f : ℝ → ℝ := fun x => x ^ a
  have anti : AntitoneOn f (Ici (1 : ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx) hxy (by linarith)
  have hi := integrableOn_Ioi_rpow_of_lt ha (c := 1) zero_lt_one
  have hn (x : ℝ) (hx : x ∈ Ioi (1 : ℝ)) : 0 ≤ f x :=
    Real.rpow_nonneg (zero_lt_one.trans hx).le _
  have ht := AntitoneOn.tsum_comp_add_le_integral (f := f) 1
    (by simpa using anti) (by simpa using hi) (by simpa using hn)
  change (∑' n : ℕ, f ((n+1+1 : ℕ) : ℝ)) ≤ ∫ x : ℝ in Ioi (1 : ℝ), x ^ a at ht
  rw [integral_Ioi_rpow_of_lt ha zero_lt_one,Real.one_rpow] at ht
  have he : -1/(a+1) = h⁻¹ := by rw [show a + 1 = -h by dsimp [a]; ring]; simp
  rw [he] at ht
  let P (n : ℕ) := f ((n+1 : ℕ) : ℝ)
  have hs : Summable P := by
    exact (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ)^a) 1).2 (Real.summable_nat_rpow.mpr ha)
  have heq : riemannZeta ((1+h : ℝ) : ℂ) = ((∑' n : ℕ, P n) : ℝ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by change 1 < 1+h; linarith), Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    dsimp only [P,f,a]
    rw [Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_neg, Complex.cpow_neg]
    simp only [one_div,Nat.cast_add,Nat.cast_one,Complex.ofReal_add,Complex.ofReal_one,
      Complex.ofReal_natCast]
  rw [heq, Complex.norm_of_nonneg (tsum_nonneg fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _),
    hs.tsum_eq_zero_add]
  simpa [P,f] using add_le_add_left ht 1

/-- On the positive real axis the constant in the lower bound can be made explicit. -/
theorem TateLevelFrickeForms.incompleteAdjoint_lower_right_explicit
    (F : TateLevelFrickeForms) (E : RationalCurve) {h : ℝ} (hh : 0 < h) :
    h / (1+h) ≤ ‖F.incompleteAdjoint E ((1+h : ℝ) : ℂ)‖ := by
  let s : ℂ := ((1+h : ℝ) : ℂ)
  have H := F.one_le_zeta_mul_incompleteAdjoint_norm E (x := 1+h) (by linarith)
  change 1 ≤ ‖riemannZeta s * F.incompleteAdjoint E s‖ at H
  rw [norm_mul] at H
  have hu := H.trans (mul_le_mul_of_nonneg_right (norm_real_zeta_add_one_le hh)
    (norm_nonneg (F.incompleteAdjoint E s)))
  apply (div_le_iff₀ (by linarith : 0 < 1+h)).2
  have hhu := mul_le_mul_of_nonneg_left hu hh.le
  calc
    h = h * 1 := (mul_one _).symm
    _ ≤ h * ((1+h⁻¹) * ‖F.incompleteAdjoint E s‖) := hhu
    _ = ‖F.incompleteAdjoint E s‖ * (1+h) := by
      rw [← mul_assoc,mul_add,mul_one,mul_inv_cancel₀ hh.ne']; ring

end
end AbcLFunctions
