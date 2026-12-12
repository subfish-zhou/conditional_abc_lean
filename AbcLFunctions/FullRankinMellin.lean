import AbcLFunctions.FullRankinResidue
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet

/-! Parseval and the Mellin normalization of the full elliptic Rankin residue. -/

namespace AbcLFunctions.TateLevelFrickeForms
open Complex Filter Set UpperHalfPlane MeasureTheory CongruenceSubgroup
open scoped Topology ModularForm MatrixGroups
noncomputable section

/-- The integral of the squared modulus of the attached form over one period
at height y. Only the positive half-line enters its Mellin transform. -/
def horizontalMeanSquare (F : TateLevelFrickeForms) (E : RationalCurve) (y : ℝ) : ℝ :=
  if hy : 0 < y then
    ∫ x in (0:ℝ)..1, ‖F.form E ⟨x+y*UpperHalfPlane.I,by simpa using hy⟩‖^2
  else 0

private theorem horizontalMeanSquare_hasSum (F : TateLevelFrickeForms) (E : RationalCurve)
    {y : ℝ} (hy : 0 < y) :
    HasSum (fun n : ℕ => (rankinSquareCoeff E 1 n:ℂ) * (Real.exp (-(4*Real.pi*n)*y):ℂ))
      (F.horizontalMeanSquare E y : ℂ) := by
  let : NeZero (curveAlgorithmicConductor E) := ⟨curveAlgorithmicConductor_ne_zero E⟩
  have hper : (1:ℝ) ∈ (Gamma0 (curveAlgorithmicConductor E) : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have h := UpperHalfPlane.hasSum_norm_sq_qExpansion_coeff_mul_exp one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex (F.form E) hper)
    (ModularFormClass.holo (F.form E)) (ModularFormClass.bdd_at_infty (F.form E)) hy
  simpa only [horizontalMeanSquare,dite_eq_left hy,rankinSquareCoeff,ite_eq_left (Nat.coprime_one_right _),
    F.coeff_eq,inv_one,one_mul,div_one,neg_mul,ofReal_mul] using Complex.hasSum_ofReal.mpr h

/-- In weight two the Mellin transform of the horizontal integral at z+1 has
gamma factor Γ(z+1)/(4π)^(z+1), for the full squared Fourier coefficients. -/
theorem mellin_horizontalMeanSquare (F : TateLevelFrickeForms) (E : RationalCurve)
    {z : ℂ} (hz : 1 < z.re) :
    mellin (fun y => (F.horizontalMeanSquare E y:ℂ)) (z+1) =
      Complex.Gamma (z+1) / (4*(Real.pi:ℂ))^(z+1) *
        LSeries (fun n => (rankinSquareCoeff E 1 n:ℂ)) (z+1) := by
  let a (n : ℕ) : ℂ := rankinSquareCoeff E 1 n
  let s := z+1
  let c := 4*Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  have hs : 2 < s.re := by change 2 < z.re+1; linarith
  have ha₀ : a 0 = 0 := by simp [a,rankinSquareCoeff]
  have hls : LSeriesSummable a s := F.rankinSquare_summable E 1 hs
  have hconv : Summable fun n : ℕ => ‖a n‖/(n:ℝ)^s.re := by
    apply (summable_norm_iff.mpr hls).congr
    intro n
    rw [LSeries.norm_term_eq]
    by_cases hn : n = 0
    · simp [hn,ha₀]
    · simp [hn]
  have hM := hasSum_mellin (a := a) (p := fun n : ℕ => c*n) (s := s)
    (fun n => by rcases n.eq_zero_or_pos with rfl|h; exact Or.inl ha₀; exact Or.inr (mul_pos hc (Nat.cast_pos.mpr h)))
    (by linarith : 0 < s.re) (fun y hy => F.horizontalMeanSquare_hasSum E hy) (by
      simpa only [Real.mul_rpow hc.le (Nat.cast_nonneg _),div_mul_eq_div_div_swap] using
        hconv.div_const (c^s.re))
  have H : HasSum (fun n : ℕ => Complex.Gamma s * a n / ((c*(n:ℝ):ℝ):ℂ)^s)
      ((Complex.Gamma s / (c:ℂ)^s) * LSeries a s) := by
    apply (hls.LSeriesHasSum.mul_left (Complex.Gamma s/(c:ℂ)^s)).congr_fun
    intro n
    rcases n.eq_zero_or_pos with rfl|hn
    · simp [ha₀]
    rw [LSeries.term_of_ne_zero (Nat.ne_of_gt hn),ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hc.le (Nat.cast_nonneg _)]
    push_cast
    ring
  simpa only [s,c,a,ofReal_mul,ofReal_ofNat] using hM.unique H

/-- The integral pole contributes exactly R_E/(16π²). -/
theorem tendsto_mellin_horizontalMeanSquare (F : TateLevelFrickeForms) (E : RationalCurve) :
    Tendsto (fun z : ℂ => (z-1)*mellin (fun y => (F.horizontalMeanSquare E y:ℂ)) (z+1))
      (𝓝[{z : ℂ | 1 < z.re}] 1) (𝓝 ((F.fullRankinResidue E:ℂ)/(16*(Real.pi:ℂ)^2))) := by
  let C (z : ℂ) := Complex.Gamma (z+1)/(4*(Real.pi:ℂ))^(z+1)
  have hπ : (4*(Real.pi:ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hg : ContinuousAt (fun z : ℂ => Complex.Gamma (z+1)) 1 :=
    (Complex.differentiableAt_Gamma _ (fun n hn => by
      have he := congrArg Complex.re hn; simp at he; linarith [Nat.cast_nonneg (α := ℝ) n])).continuousAt.comp
        (continuousAt_id.add continuousAt_const)
  have hC : ContinuousAt C 1 := hg.div (by fun_prop (disch := assumption)) (Complex.cpow_ne_zero_iff.mpr (Or.inl hπ))
  have h₁ : C 1*(F.fullRankinResidue E:ℂ) = (F.fullRankinResidue E:ℂ)/(16*(Real.pi:ℂ)^2) := by
    norm_num [C,Complex.Gamma_nat_eq_factorial,mul_pow]
    ring
  rw [← h₁]
  apply (hC.continuousWithinAt.tendsto.mul (F.tendsto_fullRankinResidue E)).congr'
  filter_upwards [eventually_mem_nhdsWithin (a := (1:ℂ)) (s := {z : ℂ | 1 < z.re})] with z hz
  rw [F.mellin_horizontalMeanSquare E hz]
  dsimp only [C]
  ring

end
end AbcLFunctions.TateLevelFrickeForms
