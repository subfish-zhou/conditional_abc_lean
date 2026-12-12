import AbcLFunctions.SturmResidue
import Mathlib.NumberTheory.LSeries.WienerIkehara
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-! The ordinary mean of the squared, unitarily normalized Fourier
coefficients away from 2N and its exact relation to the residue in Lemma 3.3. -/

namespace AbcLFunctions
open Complex Set Filter RankinSelberg
open scoped Topology
noncomputable section

private theorem weighted_partial_sums {a : ℕ → ℝ} {C : ℝ} (ha : ∀ n, 0 ≤ a n)
    (hC : 0 ≤ C) (hA : ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 n, a i ≤ C * (n:ℝ)^2) :
    ∀ n : ℕ, ∑ i ∈ Finset.range n, a i / (i:ℝ) ≤ (2*C) * n := by
  let A (n : ℕ) := ∑ i ∈ Finset.Icc 1 n, a i
  let B (n : ℕ) := ∑ i ∈ Finset.Icc 1 n, a i / (i:ℝ)
  have step (n : ℕ) : B n - A n / (n:ℝ) ≤ C * n := by
    induction n with
    | zero => simp [A,B]
    | succ n ih =>
      rw [show A (n+1) = A n + a (n+1) from Finset.sum_Icc_succ_top (by omega) _,
        show B (n+1) = B n + a (n+1) / ((n+1:ℕ):ℝ) from Finset.sum_Icc_succ_top (by omega) _,
        Nat.cast_add_one, add_div]
      cases n with
      | zero => simpa [A,B] using hC
      | succ n =>
        let x : ℝ := n.succ
        have hx : 0 < x := Nat.cast_pos.mpr (Nat.succ_pos _)
        have hx' : 0 < x+1 := by linarith
        have hfrac : A n.succ / x - A n.succ / (x+1) = A n.succ / (x*(x+1)) := by
          field_simp
          ring
        have hbound := hA n.succ
        change A n.succ ≤ C*x^2 at hbound
        have hu : A n.succ / (x*(x+1)) ≤ C := (div_le_iff₀ (mul_pos hx hx')).mpr (by nlinarith)
        change B n.succ - A n.succ / x ≤ C*x at ih
        change B n.succ + _ / (x+1) - (A n.succ / (x+1) + _ / (x+1)) ≤ C*(x+1)
        linarith
  intro n
  have hB : B n ≤ 2*C*n := by
    cases n with
    | zero => simp [B]
    | succ n =>
      have hx : 0 < (n.succ:ℝ) := Nat.cast_pos.mpr n.succ_pos
      have hu : A n.succ / (n.succ:ℝ) ≤ C*n.succ := (div_le_iff₀ hx).mpr (by
        simpa only [A, pow_two, mul_assoc] using hA n.succ)
      linarith [step n.succ]
  apply le_trans _ hB
  calc
    _ ≤ ∑ i ∈ insert 0 (Finset.Icc 1 n), a i / (i:ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        have := Finset.mem_range.mp hi
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      · exact fun i _ _ => div_nonneg (ha i) (Nat.cast_nonneg _)
    _ = B n := by simp [B]

private theorem weighted_LSeries (a : ℕ → ℝ) (s : ℂ) :
    LSeries (fun n : ℕ => ((a n/(n:ℝ) : ℝ) : ℂ)) s =
      LSeries (fun n : ℕ => (a n : ℂ)) (s+1) := by
  apply tsum_congr
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hz : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    simp only [LSeries.term_def, hn, ite_false, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.cpow_add _ _ hz, Complex.cpow_one]
    ring

private def zetaTwoReal (M : ℕ) : ℝ :=
  (∏ p ∈ M.primeFactors, (1 - ((p:ℝ)^2)⁻¹)) * (Real.pi^2/6)

private theorem zetaTwoReal_coe (M : ℕ) : (zetaTwoReal M : ℂ) = incompleteZeta M 2 := by
  simp [zetaTwoReal, incompleteZeta, zetaDeletion, riemannZeta_two, Complex.cpow_neg]

theorem incompleteZeta_two_bounds (M : ℕ) [NeZero M] :
    1 ≤ (incompleteZeta M 2).re ∧ (incompleteZeta M 2).re ≤ Real.pi^2/6 := by
  constructor
  · let χ : DirichletCharacter ℂ M := 1
    let a (n : ℕ) := χ (n : ZMod M)
    have hs : LSeriesSummable a 2 := χ.LSeriesSummable_of_one_lt_re (by norm_num)
    have he : LSeries a 2 = incompleteZeta M 2 := by
      change LSeries (fun n : ℕ => χ (n : ZMod M)) 2 = _
      rw [← DirichletCharacter.LFunction_eq_LSeries χ (by norm_num)]
      exact (DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := M) (by norm_num : (2:ℂ) ≠ 1)).trans rfl
    have h := Complex.hasSum_re hs.LSeriesHasSum
    have hp (n : ℕ) : 0 ≤ (LSeries.term a 2 n).re := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · rw [LSeries.term_def, ite_eq_right hn]
        by_cases hu : IsUnit (n : ZMod M)
        · have hu' : a n = 1 := MulChar.one_apply hu
          rw [hu']
          have hcast : 1 / (n:ℂ)^(2:ℂ) = ((1 / (n:ℝ)^2 : ℝ) : ℂ) := by norm_num
          rw [hcast, Complex.ofReal_re]
          positivity
        · simp [a, χ.map_nonunit hu]
    have h₁ := h.summable.sum_le_tsum ({1} : Finset ℕ) (fun n _ => hp n)
    rw [h.tsum_eq, he] at h₁
    simpa [LSeries.term_def, a] using h₁
  · rw [← zetaTwoReal_coe, Complex.ofReal_re]
    unfold zetaTwoReal
    apply mul_le_of_le_one_left (by positivity)
    apply Finset.prod_le_one₀
    · intro p hp
      have h : 1 ≤ (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ h))
    · exact fun p _ => sub_le_self _ (by positivity)

/-- Average over n < x of |aₙ|²/n with the indices at 2N omitted. -/
def rankinSquareMean (E : RationalCurve) (x : ℕ) : ℝ :=
  (∑ n ∈ Finset.range x, rankinSquareCoeff E (2 * curveAlgorithmicConductor E) n / (n:ℝ)) / x

/-- The sharp cutoff mean in Lemma 3.3 has the residue divided by the
incomplete zeta value at two. The size at which the mean is close to its
limit may depend on the curve. -/
theorem TateLevelFrickeForms.rankinSquare_mean (F : TateLevelFrickeForms) (E : RationalCurve) :
    let M := 2 * curveAlgorithmicConductor E
    Tendsto (rankinSquareMean E)
      atTop (𝓝 (F.incompleteAdjointResidue E / (incompleteZeta M 2).re)) := by
  let M := 2 * curveAlgorithmicConductor E
  let a := rankinSquareCoeff E M
  let f (n : ℕ) := a n / (n:ℝ)
  let H (s : ℂ) := regularizedZeta M (s/2) * F.incompleteAdjoint E s * (2*s-1) / regularizedZeta M s
  let V := F.incompleteAdjointResidue E / (incompleteZeta M 2).re
  have hc : (V:ℂ) = H 1 := by
    have hreal : ((F.incompleteAdjoint E 1).re : ℂ) = F.incompleteAdjoint E 1 :=
      Complex.ext rfl (F.incompleteAdjoint_real_at_one E).symm
    have hz : regularizedZeta M 1 = incompleteZeta M 2 := by
      rw [regularizedZeta_eq _ (by norm_num)]; norm_num
    dsimp only [V,H,TateLevelFrickeForms.incompleteAdjointResidue]
    rw [regularizedZeta_center, hz, ← zetaTwoReal_coe]
    push_cast
    rw [Complex.ofReal_re, hreal]
    change _ * (∏ p ∈ M.primeFactors, _) / _ = _
    ring
  have hhol (s : ℂ) (hs : 1/2 < s.re) : AnalyticAt ℂ H s := by
    have hnum := (((regularizedZeta_differentiable M).comp (by fun_prop :
      Differentiable ℂ (fun z : ℂ => z/2))).analyticAt s).mul (F.incompleteAdjoint_analytic E s (by dsimp; linarith))
    exact (hnum.mul (show AnalyticAt ℂ (fun z : ℂ => 2*z-1) s by fun_prop)).div
      ((regularizedZeta_differentiable M).analyticAt s) (regularizedZeta_ne_zero M hs.le)
  have hh (s : ℂ) (hs : 1 < s.re) :
      H s = (s-1) * LSeries (fun n => (f n : ℂ)) s := by
    have h₁ : s ≠ 1 := fun h => by norm_num [h] at hs
    have h₂ : 2*s ≠ 1 := by
      intro h
      have he := congrArg Complex.re h
      simp [Complex.mul_re] at he
      linarith
    have hζ := incompleteZeta_ne_zero M (u := 2*s) (by simp [Complex.mul_re]; linarith)
    have he := rankinSquare_global (I := F.bsdInvariants) F E (F.conductor_dvd_twice E) hs
    dsimp only at he
    rw [(F.incompleteAdjoint_hasProd E hs).tprod_eq] at he
    change incompleteZeta M (2*s) * LSeries (fun n => (a n : ℂ)) (s+1) =
      incompleteZeta M s * F.incompleteAdjoint E s at he
    have hhalf : 2*(s/2) = s := by ring
    dsimp only [H, f]
    rw [weighted_LSeries, regularizedZeta_eq M (by rw [hhalf]; exact h₁), hhalf, regularizedZeta_eq M h₂]
    apply (div_eq_iff (mul_ne_zero (sub_ne_zero.mpr h₂) hζ)).mpr
    linear_combination (s-1)*(2*s-1)*he.symm
  obtain ⟨C,hC,hA⟩ := F.rankin_square_partial_sums E M
  apply WienerIkehara.tendsto_sum_range_div (G := dslope H 1) (C := 2*C)
  · exact weighted_partial_sums (rankinSquareCoeff_nonneg E M) hC hA
  · exact fun s hs => ((hhol s (by change 1 ≤ s.re at hs; linarith)).dslope 1).continuousAt.continuousWithinAt
  · intro s (hs : 1 < s.re)
    have h₁ : s ≠ 1 := fun h => by norm_num [h] at hs
    rw [dslope_of_ne _ h₁, slope_def_field, hh s hs, ← hc]
    change _ = LSeries (fun n => (f n : ℂ)) s - (V:ℂ)/(s-1)
    field_simp [sub_ne_zero.mpr h₁]
  · exact fun n => div_nonneg (rankinSquareCoeff_nonneg E M _) (Nat.cast_nonneg _)

/-- Uniformity in Lemma 3.3 is equivalent to a lower bound for finite
coefficient averages at arbitrarily large cutoffs for each member of the
family. No common cutoff or rate of convergence is required. -/
theorem TateLevelFrickeForms.residue_lower_iff_rankinSquareMean (F : TateLevelFrickeForms)
    {ι : Type*} (curve : ι → RationalCurve) :
    (∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ i,
      c * (curveAlgorithmicConductor (curve i) : ℝ)^(-δ) ≤ F.incompleteAdjointResidue (curve i)) ↔
    (∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ i, ∃ᶠ x : ℕ in atTop,
      c * (curveAlgorithmicConductor (curve i) : ℝ)^(-δ) ≤ rankinSquareMean (curve i) x) := by
  let K := Real.pi^2/6
  have hK : 0 < K := by dsimp [K]; positivity
  have bounds (E : RationalCurve) := by
    letI : NeZero (2 * curveAlgorithmicConductor E) := ⟨mul_ne_zero (by decide) (curveAlgorithmicConductor_ne_zero E)⟩
    exact incompleteZeta_two_bounds (2 * curveAlgorithmicConductor E)
  constructor
  · intro H δ hδ
    obtain ⟨c,hc,h⟩ := H δ hδ
    refine ⟨c/(2*K), by positivity, fun i => ?_⟩
    let E := curve i
    let r := (curveAlgorithmicConductor E : ℝ)^(-δ)
    let z := (incompleteZeta (2*curveAlgorithmicConductor E) 2).re
    obtain ⟨hz,hzK⟩ := bounds E
    have hr : 0 < r := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero E))) _
    have hcut : c/(2*K)*r < F.incompleteAdjointResidue E / z := by
      apply (lt_div_iff₀ (zero_lt_one.trans_le hz)).mpr
      calc
        _ ≤ c/(2*K)*r*K := mul_le_mul_of_nonneg_left hzK (by positivity)
        _ = c*r/2 := by field_simp
        _ < c*r := by linarith [mul_pos hc hr]
        _ ≤ _ := h i
    exact ((F.rankinSquare_mean E).eventually (Ioi_mem_nhds hcut)).frequently.mono fun _ hx => le_of_lt hx
  · intro H δ hδ
    obtain ⟨c,hc,h⟩ := H δ hδ
    refine ⟨c,hc,fun i => ?_⟩
    let E := curve i
    let a := c*(curveAlgorithmicConductor E : ℝ)^(-δ)
    let z := (incompleteZeta (2*curveAlgorithmicConductor E) 2).re
    have ha : 0 ≤ a := mul_nonneg hc.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hz : 1 ≤ z := (bounds E).1
    have hl : a ≤ F.incompleteAdjointResidue E / z := by
      by_contra! hh
      obtain ⟨x,hx,hx'⟩ := ((h i).and_eventually ((F.rankinSquare_mean E).eventually (Iio_mem_nhds hh))).exists
      exact (not_lt_of_ge hx) hx'
    exact (le_mul_of_one_le_right ha hz).trans ((le_div_iff₀ (zero_lt_one.trans_le hz)).mp hl)

/-- Theorem 1.3 using the equivalent arithmetic estimate on the nonintegral-j
Frey family. All the coefficients in this estimate come directly from the curves. -/
theorem theorem1_3_of_frey_rankinSquareMean (F : TateLevelFrickeForms)
    (hmean : ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ t : AbcTriple, ¬ IsIntegral ℤ (freyJ t) →
      ∃ᶠ x : ℕ in atTop, c*(curveAlgorithmicConductor (freyCurve t) : ℝ)^(-δ) ≤ rankinSquareMean (freyCurve t) x)
    (hBSD : F.Hypothesis11) (hLin : Hypothesis12 F.paperDoubleDirichlet) : AbcConjecture := by
  let T := {t : AbcTriple // ¬ IsIntegral ℤ (freyJ t)}
  apply theorem1_3_of_incompleteAdjoint_lower F _ hBSD hLin
  have H := (F.residue_lower_iff_rankinSquareMean (fun t : T => freyCurve t.val)).mpr fun δ hδ => by
    obtain ⟨c,hc,h⟩ := hmean δ hδ
    exact ⟨c,hc,fun t => h t.val t.property⟩
  intro δ hδ
  obtain ⟨c,hc,h⟩ := H δ hδ
  exact ⟨c,hc,fun t ht => h ⟨t,ht⟩⟩

end
end AbcLFunctions
