import AbcLFunctions.WatkinsQualitative
import Mathlib.NumberTheory.LSeries.Positivity

/-! Positivity at one for the entire adjoint L-function with the given Euler factors. -/

open scoped ComplexOrder
open Set

namespace AbcLFunctions

noncomputable section

theorem symmetricSquareEulerFactor_nonneg (R : ℕ → List ℂ)
    (hnorm : ∀ p, p.Prime → ∀ r ∈ R p, ‖r‖ ≤ 1)
    (hcases : ∀ p, p.Prime → R p = [] ∨ (∃ a : ℝ, |a| ≤ 1 ∧ R p = [(a : ℂ)]) ∨
      ∃ α β : ℂ, α * β = 1 ∧ ‖α‖ = 1 ∧ R p = [1, α ^ 2, β ^ 2])
    (hreal : ∀ p, p.Prime → ∀ j : ℕ, (PowerSeries.coeff j (zetaSymmetricSquareLocalSeries (R p))).im = 0)
    (p : Nat.Primes) {x : ℝ} (hx : 1 < x) :
    0 ≤ symmetricSquareEulerFactor R p (x : ℂ) := by
  let u : ℝ := (p : ℝ) ^ (-x)
  have hu₀ : 0 ≤ u := Real.rpow_nonneg (by positivity) _
  have hu₁ : u < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.property.one_lt) (by linarith)
  have hpow : (p : ℂ) ^ (-(x : ℂ)) = (u : ℂ) := by
    rw [show (p : ℂ) = ((p : ℝ) : ℂ) from (Complex.ofReal_natCast _).symm,
      ← Complex.ofReal_neg, ← Complex.ofReal_cpow (by positivity)]
  have hsum := (hasSum_zetaSymmetricSquareLocalSeries (R p) (u : ℂ)
    (by simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu₀] using hu₁)
    (hnorm p p.property)).2.tsum_eq
  let b (j : ℕ) := PowerSeries.coeff j (zetaSymmetricSquareLocalSeries (R p))
  have hb (j : ℕ) : 0 ≤ b j := by
    have hre : 0 ≤ (b j).re := by
      rw [← zetaSymmetricSquareCoefficient_prime_pow R p.property j]
      exact zetaSymmetricSquareCoefficient_nonneg R hcases _
    have him : (b j).im = 0 := hreal p p.property j
    rw [← show ((b j).re : ℂ) = b j from Complex.ext rfl him.symm]
    exact Complex.zero_le_real.mpr hre
  have hnonneg : 0 ≤ ∑' j, b j * (u : ℂ) ^ j :=
    tsum_nonneg fun j => mul_nonneg (hb j) (pow_nonneg (Complex.zero_le_real.mpr hu₀) j)
  have hdiff : 0 ≤ 1 - (u : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.zero_le_real.mpr (sub_nonneg.mpr hu₁.le)
  have hne : 1 - (u : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hu₁.ne')
  calc
    0 ≤ (1 - (u : ℂ)) * ∑' j, b j * (u : ℂ) ^ j := mul_nonneg hdiff hnonneg
    _ = symmetricSquareEulerFactor R p (x : ℂ) := by
      dsimp only [b]
      rw [hsum, symmetricSquareEulerFactor, hpow, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

private theorem AdjointLData.value_nonneg {Q value : ℝ} (D : AdjointLData Q value) :
    0 ≤ value := by
  have hmaps : MapsTo (fun x : ℝ => D.L (x : ℂ)) (Ioi 1) (Ici 0) := by
    intro x hx
    exact (D.eulerProduct (x : ℂ) (by simpa using hx)).nonneg
      fun p => symmetricSquareEulerFactor_nonneg D.root D.local_root_norm D.local_root_cases D.real_local_coefficient p hx
  have h := hmaps.closure_left (D.entire.continuous.comp Complex.continuous_ofReal) isClosed_Ici
  rw [closure_Ioi] at h
  apply Complex.zero_le_real.mp
  simpa only [mem_Ici, Complex.ofReal_one, D.centralValue] using h (le_refl (1 : ℝ))

private theorem AdjointLData.L_one_ne_zero {Q value : ℝ} (D : AdjointLData Q value) :
    D.L 1 ≠ 0 := by
  intro hL
  let F (s : ℂ) := dslope D.L 1 s * riemannZeta₁ s
  have hF : Differentiable ℂ F := fun z =>
    ((D.entire.analyticAt z).dslope 1).differentiableAt.mul
      (differentiable_riemannZeta₁ z)
  have hF_eq (s : ℂ) (hs : s ≠ 1) : F s = riemannZeta s * D.L s := by
    dsimp only [F]
    rw [dslope_of_ne D.L hs, slope_def_field, hL, sub_zero, riemannZeta_eq_inv_sub_mul hs]
    ring
  let a (n : ℕ) : ℂ := (zetaSymmetricSquareCoefficient D.root n : ℝ)
  have ha₀ : a 0 = 0 := by simp [a]
  have ha : 0 ≤ a := fun n =>
    Complex.zero_le_real.mpr (zetaSymmetricSquareCoefficient_nonneg D.root D.local_root_cases n)
  have ha₁ : 0 < a 1 := by simp [a]
  have hsum (s : ℂ) (hs : 5 ≤ s.re) : LSeriesSummable a s := by
    apply summable_norm_iff.mp
    apply (summable_zetaSymmetricSquareCoefficient D.root D.local_degree D.local_root_norm hs).congr
    intro n
    by_cases hn : n = 0
    · simp [hn]
    · simp only [LSeries.term_def₀ ha₀, a, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.neg_re]
  have habscissa : LSeries.abscissaOfAbsConv a ≤ (5 : ℝ) := by
    simpa using (hsum 5 (by norm_num)).abscissaOfAbsConv_le
  have hseries : {s : ℂ | (5 : ℝ) < s.re}.EqOn F (LSeries a) := by
    intro s (hs : (5 : ℝ) < s.re)
    have hne : s ≠ 1 := by
      intro h
      norm_num [h] at hs
    rw [hF_eq s hne]
    have he := zeta_mul_symmetricSquare_eq_series D.root D.local_degree D.local_root_norm
      D.real_local_coefficient hs.le (D.eulerProduct s (by linarith))
    rw [he, LSeries, (hsum s hs.le).tsum_eq_zero_add, LSeries.term_zero, zero_add]
    simp only [LSeries.term_def₀ ha₀, a]
  have hpos := LSeries.positive_of_differentiable_of_eqOn ha ha₁ hF habscissa hseries (-2)
  have hζ : riemannZeta (-2 : ℂ) = 0 := by
    simpa using riemannZeta_neg_two_mul_nat_add_one 0
  have he : F ((-2 : ℝ) : ℂ) = 0 := by
    rw [hF_eq _ (by norm_num), show ((-2 : ℝ) : ℂ) = -2 by norm_num, hζ, zero_mul]
  exact (he ▸ hpos).false

/-- The value at one is strictly positive for the normalized adjoint Euler product. -/
theorem AdjointLData.value_pos {Q value : ℝ} (D : AdjointLData Q value) :
    0 < value := by
  refine lt_of_le_of_ne D.value_nonneg ?_
  intro h
  exact D.L_one_ne_zero (by simp [D.centralValue, ← h])

end

end AbcLFunctions
