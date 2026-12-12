import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Tactic

/-! Quantitative Mellin estimates for a strong functional-equation pair. -/

open Set MeasureTheory Complex

namespace AbcLFunctions

noncomputable section

private theorem mellinConvergent_indicator {f : ℝ → ℂ} {s : ℂ}
    (hf : MellinConvergent f s) {T : Set ℝ} (hT : MeasurableSet T) :
    MellinConvergent (T.indicator f) s := by
  unfold MellinConvergent at hf ⊢
  rw [← Set.indicator_smul]
  exact hf.indicator hT

/-- Split the completed Mellin integral at one and apply the functional equation
to the part below one. Both resulting transforms are of right tails. -/
theorem strongFEPair_split_at_one (P : WeakFEPair ℂ) (hP : IsStrongFEPair P) (s : ℂ) :
    P.Λ s = mellin ((Ici (1 : ℝ)).indicator P.f) s +
      P.ε * mellin ((Ioi (1 : ℝ)).indicator P.g) ((P.k : ℂ) - s) := by
  let fTail : ℝ → ℂ := (Ici 1).indicator P.f
  let gTail : ℝ → ℂ := (Ioi 1).indicator P.g
  let gReflect : ℝ → ℂ := fun t => (t : ℂ) ^ (-(P.k : ℂ)) • gTail t⁻¹
  have hfTail : MellinConvergent fTail s :=
    mellinConvergent_indicator (hP.hasMellin s).1 measurableSet_Ici
  have hgTail : MellinConvergent gTail ((P.k : ℂ) - s) :=
    mellinConvergent_indicator (hP.symm.hasMellin ((P.k : ℂ) - s)).1 measurableSet_Ioi
  have hg_inv : MellinConvergent (fun t : ℝ => gTail t⁻¹) (s + -(P.k : ℂ)) := by
    have hh : (s + -(P.k : ℂ)) / ((-1 : ℝ) : ℂ) = (P.k : ℂ) - s := by
      push_cast
      ring
    have h := (MellinConvergent.comp_rpow (f := gTail) (s := s + -(P.k : ℂ))
      (a := (-1 : ℝ)) (by norm_num)).mpr (hh ▸ hgTail)
    simpa only [Real.rpow_neg_one] using h
  have hgReflect : MellinConvergent gReflect s := MellinConvergent.cpow_smul.mpr hg_inv
  have hreflection (t : ℝ) (ht : 0 < t) :
      P.f t = fTail t + P.ε • gReflect t := by
    by_cases h1 : 1 ≤ t
    · have hi : ¬ 1 < t⁻¹ := not_lt.mpr (inv_le_one_of_one_le₀ h1)
      simp [fTail, gTail, gReflect, h1, hi]
    · have hi : 1 < t⁻¹ := (one_lt_inv₀ ht).mpr (lt_of_not_ge h1)
      have he := P.h_feq (1 / t) (one_div_pos.mpr ht)
      simp only [one_div, inv_inv] at he
      rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le] at he
      simpa [fTail, gTail, gReflect, h1, hi, ofReal_cpow ht.le, mul_smul, mul_assoc] using he
  have hsplit : mellin P.f s = mellin (fun t => fTail t + P.ε • gReflect t) s := by
    unfold mellin
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => congrArg _ (hreflection t ht)
  rw [hP.Λ_eq, hsplit, (hasMellin_add hfTail (hgReflect.const_smul P.ε)).2,
    mellin_const_smul]
  have ht : mellin gReflect s = mellin gTail ((P.k : ℂ) - s) := by
    dsimp only [gReflect]
    rw [mellin_cpow_smul, mellin_comp_inv]
    congr 1
    ring
  rw [ht]
  rfl

/-- A right-tail bound scaled by a positive parameter `Q` gives an explicit
polynomial bound on its Mellin transform. -/
theorem norm_mellin_tail_le {f : ℝ → ℂ} {T : Set ℝ} {s : ℂ} {Q C β r : ℝ}
    (hT : T ⊆ Ici 1) (hQ : 0 < Q) (hC : 0 ≤ C) (hr : 0 ≤ r) (hs : s.re - 1 ≤ r)
    (hconv : MellinConvergent (T.indicator f) s)
    (hdecay : ∀ t ∈ T, ‖f t‖ ≤ C * Q ^ β * Real.exp (-(Q⁻¹ * t))) :
    ‖mellin (T.indicator f) s‖ ≤ (C * Real.Gamma (r + 1)) * Q ^ (β + r + 1) := by
  let m : ℝ → ℝ := fun t => (C * Q ^ β) * (t ^ r * Real.exp (-(Q⁻¹ * t)))
  have hmBase : IntegrableOn (fun t : ℝ => t ^ r * Real.exp (-(Q⁻¹ * t))) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := r) (b := Q⁻¹)
      (by linarith) (by norm_num) (by positivity)
    simpa [Real.rpow_one, neg_mul] using h
  have hm : IntegrableOn m (Ioi 0) := hmBase.const_mul _
  unfold mellin
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae hconv.norm hm ((ae_restrict_iff' measurableSet_Ioi).mpr ?_)).trans ?_)
  · filter_upwards [] with t ht
    by_cases htT : t ∈ T
    · have ht₁ : 1 ≤ t := hT htT
      rw [indicator_of_mem htT, norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht,
        Complex.sub_re, Complex.one_re]
      have hpow := Real.rpow_le_rpow_of_exponent_le ht₁ hs
      dsimp only [m]
      calc
        _ ≤ t ^ r * (C * Q ^ β * Real.exp (-(Q⁻¹ * t))) :=
          mul_le_mul hpow (hdecay t htT) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · simp [indicator_of_notMem htT, m, mul_nonneg, hC, Real.rpow_nonneg hQ.le,
        Real.rpow_nonneg ht.le, (Real.exp_pos _).le]
  · dsimp only [m]
    rw [integral_const_mul, show (fun t : ℝ => t ^ r * Real.exp (-(Q⁻¹ * t))) =
      (fun t : ℝ => t ^ (r + 1 - 1) * Real.exp (-(Q⁻¹ * t))) by simp,
      Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) (by positivity),
      one_div, inv_inv, show Q ^ (β + r + 1) = Q ^ β * Q ^ (r + 1) by
        rw [show β + r + 1 = β + (r + 1) by ring, Real.rpow_add hQ]]
    exact le_of_eq (by ring)

/-- A quantitative vertical-strip estimate for the completed weight-two
transform. Both right-tail estimates are used, including the reflected form. -/
theorem norm_strongFEPair_lambda_le_of_abs_re (P : WeakFEPair ℂ) (hP : IsStrongFEPair P)
    (hk : P.k = 2) (hε : ‖P.ε‖ ≤ 1) {s : ℂ} {A Q C β : ℝ}
    (hA : 0 ≤ A) (hs : |s.re| ≤ A) (hQ : 0 < Q) (hC : 0 ≤ C)
    (hf : ∀ t : ℝ, 1 ≤ t → ‖P.f t‖ ≤ C * Q ^ β * Real.exp (-(Q⁻¹ * t)))
    (hg : ∀ t : ℝ, 1 ≤ t → ‖P.g t‖ ≤ C * Q ^ β * Real.exp (-(Q⁻¹ * t))) :
    ‖P.Λ s‖ ≤ (2 * C * Real.Gamma (A + 2)) * Q ^ (β + A + 2) := by
  obtain ⟨hs₁, hs₂⟩ := abs_le.mp hs
  have hcut : Ioi (1 : ℝ) ⊆ Ici 1 := Ioi_subset_Ici_self
  have hF := norm_mellin_tail_le (f := P.f) (T := Ici 1) (s := s) (r := A + 1)
    (subset_refl _) hQ hC (by linarith) (by linarith)
    (mellinConvergent_indicator (hP.hasMellin s).1 measurableSet_Ici) hf
  have href : ((P.k : ℂ) - s).re - 1 ≤ A + 1 := by
    rw [Complex.sub_re, Complex.ofReal_re, hk]
    linarith
  have hG := norm_mellin_tail_le (f := P.g) (T := Ioi 1) (s := (P.k : ℂ) - s) (r := A + 1)
    hcut hQ hC (by linarith) href
    (mellinConvergent_indicator (hP.symm.hasMellin ((P.k : ℂ) - s)).1 measurableSet_Ioi)
    (fun t ht => hg t (hcut ht))
  rw [strongFEPair_split_at_one P hP]
  calc
    _ ≤ ‖mellin ((Ici (1 : ℝ)).indicator P.f) s‖ +
        ‖P.ε * mellin ((Ioi (1 : ℝ)).indicator P.g) ((P.k : ℂ) - s)‖ := norm_add_le _ _
    _ ≤ ((C * Real.Gamma (A + 1 + 1)) * Q ^ (β + (A + 1) + 1)) +
        ‖mellin ((Ioi (1 : ℝ)).indicator P.g) ((P.k : ℂ) - s)‖ := by
      rw [norm_mul]
      exact add_le_add hF (mul_le_of_le_one_left (norm_nonneg _) hε)
    _ ≤ ((C * Real.Gamma (A + 1 + 1)) * Q ^ (β + (A + 1) + 1)) +
        ((C * Real.Gamma (A + 1 + 1)) * Q ^ (β + (A + 1) + 1)) := add_le_add le_rfl hG
    _ = _ := by
      rw [show A + 1 + 1 = A + 2 by ring, show β + (A + 1) + 1 = β + A + 2 by ring]
      ring

/-- The corresponding completed transform bound on a compact disk. -/
theorem norm_strongFEPair_lambda_le (P : WeakFEPair ℂ) (hP : IsStrongFEPair P)
    (hk : P.k = 2) (hε : ‖P.ε‖ ≤ 1) {s : ℂ} {A Q C β : ℝ}
    (hA : 0 ≤ A) (hs : ‖s‖ ≤ A) (hQ : 0 < Q) (hC : 0 ≤ C)
    (hf : ∀ t : ℝ, 1 ≤ t → ‖P.f t‖ ≤ C * Q ^ β * Real.exp (-(Q⁻¹ * t)))
    (hg : ∀ t : ℝ, 1 ≤ t → ‖P.g t‖ ≤ C * Q ^ β * Real.exp (-(Q⁻¹ * t))) :
    ‖P.Λ s‖ ≤ (2 * C * Real.Gamma (A + 2)) * Q ^ (β + A + 2) :=
  norm_strongFEPair_lambda_le_of_abs_re P hP hk hε hA ((Complex.abs_re_le_norm s).trans hs) hQ hC hf hg

/-- The reciprocal archimedean factor is uniformly bounded on complex compact
disks. After normalizing the completed transforms, the same polynomial level
bound still holds. -/
theorem compactGrowth_of_strongFEPair_expBounds {ι : Type*}
    (P : ι → WeakFEPair ℂ) (hP : ∀ i, IsStrongFEPair (P i))
    (hk : ∀ i, (P i).k = 2) (hε : ∀ i, ‖(P i).ε‖ ≤ 1)
    (Q : ι → ℝ) (hQ : ∀ i, 0 < Q i) {C β : ℝ} (hC : 0 ≤ C)
    (hf : ∀ i t, (1 : ℝ) ≤ t → ‖(P i).f t‖ ≤ C * (Q i) ^ β * Real.exp (-((Q i)⁻¹ * t)))
    (hg : ∀ i t, (1 : ℝ) ≤ t → ‖(P i).g t‖ ≤ C * (Q i) ^ β * Real.exp (-((Q i)⁻¹ * t))) :
    ∀ A : ℝ, 0 ≤ A → ∃ C' : ℝ, 0 ≤ C' ∧ ∀ i (s : ℂ), ‖s‖ ≤ A →
      ‖(P i).Λ s * (2 / Gammaℂ s)‖ ≤ C' * (Q i) ^ (β + A + 2) := by
  intro A hA
  let K : Set ℂ := Metric.closedBall 0 A
  have hγ : Continuous (fun s : ℂ => ‖(2 : ℂ) / Gammaℂ s‖) := by
    simp only [div_eq_mul_inv]
    exact (continuous_const.mul differentiable_Gammaℂ_inv.continuous).norm
  obtain ⟨G, hG⟩ := (show IsCompact K from isCompact_closedBall _ _).bddAbove_image hγ.continuousOn
  refine ⟨(2 * C * Real.Gamma (A + 2)) * max 0 G, by positivity, fun i s hs => ?_⟩
  have hsK : s ∈ K := by simpa only [K, Metric.mem_closedBall, dist_zero_right] using hs
  have hsG : ‖(2 : ℂ) / Gammaℂ s‖ ≤ max 0 G :=
    (hG ⟨s, hsK, rfl⟩).trans (le_max_right _ _)
  rw [norm_mul]
  calc
    _ ≤ (2 * C * Real.Gamma (A + 2)) * (Q i) ^ (β + A + 2) * max 0 G :=
      mul_le_mul
        (norm_strongFEPair_lambda_le (P i) (hP i) (hk i) (hε i) hA hs (hQ i) hC (hf i) (hg i))
        hsG (norm_nonneg _) (by have hQi := (hQ i).le; positivity)
    _ = _ := by ring

end

end AbcLFunctions

