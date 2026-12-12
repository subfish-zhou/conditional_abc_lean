import AbcLFunctions.SturmResidue

/-! A uniform lower estimate to the right of the pole in (3.7). -/
namespace AbcLFunctions
open Complex
open scoped ComplexOrder
noncomputable section

private theorem one_le_local_rankin_norm {I : CurveInvariants} {E : RationalCurve}
    (A : AdjointRamifiedFactors I E) (p : Nat.Primes) {x : ℝ} (hx : 1 < x) :
    1 ≤ ‖(1 - (p : ℂ)^(-(x : ℂ)))⁻¹ *
      symmetricSquareEulerFactor (actualAdjointRoots (I := I) E A.root) p (x : ℂ)‖ := by
  let R := actualAdjointRoots (I := I) E A.root
  let u : ℝ := (p : ℝ)^(-x)
  have hu : 0 ≤ u := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hu₁ : u < 1 := Real.rpow_lt_one_of_one_lt_of_neg
    (by exact_mod_cast p.property.one_lt) (by linarith)
  have hpow : (p : ℂ)^(-(x : ℂ)) = (u : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (by positivity)]
  have hs := (hasSum_zetaSymmetricSquareLocalSeries (R p) (u : ℂ)
    (by simpa only [Complex.norm_of_nonneg hu] using hu₁) (A.root_norm p p.property)).2
  have hr := Complex.hasSum_re hs
  have hnonneg (n : ℕ) :
      0 ≤ ((PowerSeries.coeff n (zetaSymmetricSquareLocalSeries (R p))) * (u : ℂ)^n).re := by
    rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    apply mul_nonneg _ (pow_nonneg hu n)
    rw [← zetaSymmetricSquareCoefficient_prime_pow R p.property n]
    exact zetaSymmetricSquareCoefficient_nonneg R A.actual_cases _
  have h := hr.summable.sum_le_tsum ({0} : Finset ℕ) (fun n _ => hnonneg n)
  rw [hr.tsum_eq] at h
  rw [symmetricSquareEulerFactor, hpow]
  apply le_trans _ (Complex.re_le_norm _)
  simpa using h

/-- The nonnegative Rankin–Selberg Euler coefficients, including the constant
coefficient one at every prime, give a lower bound uniform in the curve.
Only one zeta factor is lost, also when all primes over 2N are deleted. -/
theorem TateLevelFrickeForms.one_le_zeta_mul_incompleteAdjoint_norm
    (F : TateLevelFrickeForms) (E : RationalCurve) {x : ℝ} (hx : 1 < x) :
    1 ≤ ‖riemannZeta (x : ℂ) * F.incompleteAdjoint E (x : ℂ)‖ := by
  let A : AdjointRamifiedFactors F.bsdInvariants E := ⟨fun _ => [], fun _ _ _ => Or.inl rfl⟩
  have H := (riemannZeta_eulerProduct_hasProd (s := (x : ℂ)) hx).mul (F.incompleteAdjoint_hasProd E (s := (x : ℂ)) hx)
  apply ge_of_tendsto (Filter.Tendsto.norm H)
  exact .of_forall fun S => by
    rw [norm_prod]
    exact Finset.one_le_prod₀ fun p _ => one_le_local_rankin_norm A p hx

/-- Approaching the pole from the right, the loss in the lower bound is at
most linear in the distance to one, uniformly in both level and curve. -/
theorem TateLevelFrickeForms.incompleteAdjoint_linear_lower_right
    (F : TateLevelFrickeForms) :
    ∃ c : ℝ, 0 < c ∧ ∀ (E : RationalCurve) (h : ℝ), 0 < h → h ≤ 1 →
      c*h ≤ ‖F.incompleteAdjoint E ((1+h : ℝ) : ℂ)‖ := by
  obtain ⟨C,hC,H⟩ := norm_riemannZeta₁_le_right_halfplane (δ := 1) zero_lt_one
  let B := 1 + 9*C
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B⁻¹, inv_pos.mpr hB, fun E h hh hle => ?_⟩
  let s : ℂ := ((1+h : ℝ) : ℂ)
  have hs : s ≠ 1 := by dsimp [s]; exact_mod_cast (show 1+h ≠ 1 by linarith)
  have h1 : (1 : ℝ) ≤ s.re := by change 1 ≤ 1+h; linarith
  have hn : ‖s‖ = 1+h := Complex.norm_of_nonneg (by linarith)
  have hz : ‖riemannZeta₁ s‖ ≤ B := by
    calc
      _ ≤ C*(1+‖s‖)^2 := H s h1
      _ ≤ C*3^2 := by
        rw [hn]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) hC
      _ ≤ B := by dsimp [B]; linarith
  have hd : ‖s-1‖ = h := by
    rw [show s-1 = (h : ℂ) by simp [s], Complex.norm_of_nonneg hh.le]
  have hζ : h * ‖riemannZeta s‖ ≤ B := by
    rwa [riemannZeta_eq_inv_sub_mul hs,norm_mul,norm_inv,hd,← mul_assoc,mul_inv_cancel₀ hh.ne',one_mul]
  have hprod := F.one_le_zeta_mul_incompleteAdjoint_norm E (x := 1+h) (by linarith)
  change 1 ≤ ‖riemannZeta s * F.incompleteAdjoint E s‖ at hprod
  rw [norm_mul] at hprod
  rw [← div_eq_inv_mul, div_le_iff₀ hB]
  calc
    h = h*1 := (mul_one _).symm
    _ ≤ h*(‖riemannZeta s‖ * ‖F.incompleteAdjoint E s‖) := mul_le_mul_of_nonneg_left hprod hh.le
    _ ≤ ‖F.incompleteAdjoint E s‖ * B := by
      rw [← mul_assoc,mul_comm _ B]
      exact mul_le_mul_of_nonneg_right hζ (norm_nonneg _)
end
end AbcLFunctions
