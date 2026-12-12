import AbcLFunctions.JacobiMellinSeparation
import AbcLFunctions.JacobiParabolicPoisson

namespace AbcLFunctions.HeathBrown
open MeasureTheory Finset
open scoped SchwartzMap FourierTransform
noncomputable section

/-- A column factor on the line of Mellin inversion. -/
def mellinColumn (σ x t : ℝ) : ℂ := (x : ℂ) ^ (-((σ : ℂ) + t * Complex.I))

theorem norm_mellinColumn (σ t : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖mellinColumn σ x t‖ = x ^ (-σ) := by
  rw [mellinColumn, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

private theorem mellinColumn_mul (σ t : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    mellinColumn σ (x*y) t = mellinColumn σ x t * mellinColumn σ y t := by
  simp only [mellinColumn, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx.le hy.le]

private theorem continuous_mellinColumn (σ : ℝ) {x : ℝ} (hx : 0 < x) :
    Continuous (mellinColumn σ x) := by
  exact (continuous_const_cpow' (Complex.ofReal_ne_zero.mpr hx.ne')).comp
    (show Continuous (fun t : ℝ => -((σ : ℂ) + t * Complex.I)) by fun_prop)

private def pairedWeight (g : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  g + SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (LinearEquiv.smulOfNeZero ℝ ℝ (-1 : ℝ) (by norm_num)).toContinuousLinearEquiv g

private theorem pairedWeight_apply (g : 𝓢(ℝ, ℂ)) (x : ℝ) : pairedWeight g x = g x + g (-x) := by
  change g x + g ((-1 : ℝ)*x) = _
  rw [neg_one_mul]

private theorem boundedSchwartzSum_eq_paired (g : 𝓢(ℝ, ℂ)) (a : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    boundedSchwartzSum g a L = ∑ k ∈ Icc 1 ⌊L⌋₊, pairedWeight g ((k:ℝ)*a) := by
  let f (l : ℤ) := if l ≠ 0 ∧ |(l:ℝ)| ≤ L then g ((l:ℝ)*a) else 0
  have hf : Summable f := by
    apply summable_of_ne_finset_zero (s := Icc (-⌈L⌉) ⌈L⌉)
    intro l hl
    apply ite_eq_right
    intro h
    have hab := abs_le.mp (h.2.trans (Int.le_ceil L))
    exact hl (mem_Icc.mpr ⟨by exact_mod_cast hab.1, by exact_mod_cast hab.2⟩)
  have hz : f 0 = 0 := by simp [f]
  have hh (n : ℕ) : f n + f (-(n:ℤ)) =
      if n ∈ Icc 1 ⌊L⌋₊ then pairedWeight g ((n:ℝ)*a) else 0 := by
    have hpos : (n:ℤ) ≠ 0 ↔ 1 ≤ n := by omega
    simp only [f, neg_ne_zero, Int.cast_natCast, Int.cast_neg, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n), hpos, mem_Icc, Nat.le_floor_iff hL]
    split_ifs <;> simp [pairedWeight_apply, neg_mul]
  change ∑' l : ℤ, f l = _
  calc
    _ = ∑' n : ℕ, (f n + f (-(n:ℤ))) := by rw [tsum_nat_add_neg hf, hz, add_zero]
    _ = _ := by
      simp_rw [hh]
      rw [tsum_eq_sum (s := Icc 1 ⌊L⌋₊) (fun n hn => ite_eq_right hn)]
      exact sum_congr rfl (fun _ hn => ite_eq_left hn)

/-- The actual truncated sum over both signs of the frequency, with independent
row and column variables. The Schwartz function is uniform in the cutoff and all scales. -/
theorem boundedSchwartzSum_mellin_columns (g : 𝓢(ℝ, ℂ)) {σ : ℝ} (hσ : 0 < σ) :
    ∃ V : 𝓢(ℝ, ℂ), ∀ {a x y L : ℝ}, 0 < a → 0 < x → 0 < y → 0 ≤ L →
      boundedSchwartzSum g (a*x*y) L = (1/(2*Real.pi) : ℝ) •
        ∫ t : ℝ, (∑ k ∈ Icc 1 ⌊L⌋₊, mellinColumn σ k t) * mellinColumn σ a t *
          mellinColumn σ x t * mellinColumn σ y t * V t := by
  obtain ⟨V, _, hV⟩ := heathBrown_mellin_separation (pairedWeight g) hσ
  refine ⟨V, ?_⟩
  intro a x y L ha hx hy hL
  let D := Icc 1 ⌊L⌋₊
  let F (k : ℕ) (t : ℝ) := mellinColumn σ k t * mellinColumn σ a t *
    mellinColumn σ x t * mellinColumn σ y t * V t
  have hp (k : ℕ) (hk : k ∈ D) : 0 < (k:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hk).1
  have hI (k : ℕ) (hk : k ∈ D) : Integrable (F k) := by
    apply V.integrable.bdd_mul (c := (k:ℝ)^(-σ) * a^(-σ) * x^(-σ) * y^(-σ))
    · exact ((((continuous_mellinColumn σ (hp k hk)).mul (continuous_mellinColumn σ ha)).mul
        (continuous_mellinColumn σ hx)).mul (continuous_mellinColumn σ hy)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun t => le_of_eq (by
        simp only [norm_mul, norm_mellinColumn _ _ (hp k hk), norm_mellinColumn _ _ ha,
          norm_mellinColumn _ _ hx, norm_mellinColumn _ _ hy])
  rw [boundedSchwartzSum_eq_paired g _ hL]
  calc
    _ = ∑ k ∈ D, (1/(2*Real.pi) : ℝ) • ∫ t : ℝ, F k t := by
      apply sum_congr rfl
      intro k hk
      rw [show (k:ℝ)*(a*x*y) = ((k:ℝ)*a)*x*y by ring]
      have h := hV (mul_pos (hp k hk) ha) hx hy
      change _ = _ • ∫ t : ℝ, mellinColumn σ ((k:ℝ)*a) t * mellinColumn σ x t *
        mellinColumn σ y t * V t at h
      simpa only [mellinColumn_mul _ _ (hp k hk) ha, F] using h
    _ = _ := by
      rw [←smul_sum, ←integral_finsetSum D hI]
      simp only [F, D, sum_mul]

/-- The cost of the truncated Dirichlet polynomial is uniform on the full line of inversion. -/
theorem truncated_mellinColumn_norm {σ L : ℝ} (hσ : 0 < σ) (hL : 0 ≤ L) (t : ℝ) :
    ‖∑ k ∈ Icc 1 ⌊L⌋₊, mellinColumn σ k t‖ ≤ L := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _k ∈ Icc 1 ⌊L⌋₊, (1:ℝ) := by
      apply sum_le_sum
      intro k hk
      have hk' : (1:ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
      rw [norm_mellinColumn _ _ (zero_lt_one.trans_le hk')]
      exact Real.rpow_le_one_of_one_le_of_nonpos hk' (neg_nonpos.mpr hσ.le)
    _ ≤ _ := by simpa using Nat.floor_le hL

end
end AbcLFunctions.HeathBrown

