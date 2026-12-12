import AbcLFunctions.KodairaTwistResidue
import AbcLFunctions.ResidueEulerLoss

/-! Bounds for the residue in (3.7) in terms of the Kodaira symbols above three. -/

namespace AbcLFunctions.TateLevelFrickeForms
noncomputable section

/-- Restoring the good Euler factors of the twist at the original I₀* primes
identifies its adjoint value at one. The total loss includes the density
factor of the original elliptic curve. -/
theorem residue_lower_iStarZero_value (F : TateLevelFrickeForms) (E : RationalCurve) :
    ‖F.incompleteAdjoint (twistAt E (iStarZeroTwist E : ℤ)) 1‖ /
        (1 + ((2 * curveAlgorithmicConductor E).primeFactors.card : ℝ))^4 ≤
      F.incompleteAdjointResidue E := by
  classical
  let S := (2 * curveAlgorithmicConductor E).primeFactors
  let P := (iStarZeroTwist E).primeFactors
  let roots (p : ℕ) : List ℂ := if p ∈ P then adjointRootsAboveThree E p else []
  have hsub : P ⊆ S := Nat.primeFactors_mono
    ((iStarZeroTwist_squarefree_dvd E).2.trans (dvd_mul_left _ 2))
    (mul_ne_zero (by decide) (curveAlgorithmicConductor_ne_zero E))
  have he : F.restoredAdjointValue E roots =
      F.incompleteAdjoint (twistAt E (iStarZeroTwist E : ℤ)) 1 := by
    rw [F.incompleteAdjoint_iStarZeroTwist E (by norm_num : 0 < (1:ℂ).re)]
    unfold restoredAdjointValue
    congr 1
    change (∏ p ∈ S, symmetricSquareEulerFactor roots p 1) = _
    rw [← Finset.prod_subset hsub (fun p _ hp => by
      simp [symmetricSquareEulerFactor, roots, hp])]
    apply Finset.prod_congr rfl
    intro p hp
    change p ∈ P at hp
    simp [symmetricSquareEulerFactor, roots, hp]
  rw [← he]
  apply F.residue_lower_restored_div_card E
  · intro p _
    by_cases hp : p ∈ P <;> simp [roots, hp, (adjointRootsAboveThree_bounds E p).1]
  · intro p _ a ha
    by_cases hp : p ∈ P
    · exact (adjointRootsAboveThree_bounds E p).2 a (by simpa [roots, hp] using ha)
    · simp [roots, hp] at ha

/-- The conductor power in the universal lower bound can be taken on the
product of p² at bad primes p > 3 whose Kodaira symbol is not I₀*. -/
theorem residue_lower_adjointAboveThree_div_card (F : TateLevelFrickeForms) :
    ∃ c : ℝ, 0 < c ∧ ∀ E : RationalCurve,
      c / ((adjointConductorAboveThree E : ℝ)^(36/5:ℝ) *
        (1 + ((2 * curveAlgorithmicConductor E).primeFactors.card : ℝ))^4) ≤
        F.incompleteAdjointResidue E := by
  obtain ⟨a, ha, H⟩ := F.incompleteAdjoint_lower_power_36_5
  let B : ℝ := 2^8 * 3^5
  have hB : 0 < B := by norm_num [B]
  refine ⟨a / B^(36/5:ℝ), by positivity, fun E => ?_⟩
  let G := twistAt E (iStarZeroTwist E : ℤ)
  let Q : ℝ := adjointConductorAboveThree E
  let D := 1 + ((2 * curveAlgorithmicConductor E).primeFactors.card : ℝ)
  have hQ : 0 < Q := Nat.cast_pos.mpr (adjointConductorAboveThree_pos E)
  have hN : 0 < (curveAlgorithmicConductor G : ℝ) := Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero G))
  have hNG : (curveAlgorithmicConductor G : ℝ) ≤ B*Q := by
    dsimp only [G, B, Q]
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (by decide) (adjointConductorAboveThree_pos E))
      (iStarZeroTwist_conductor_dvd E)
  have hD : 0 < D := by dsimp [D]; positivity
  calc
    _ = a / (B*Q)^(36/5:ℝ) / D^4 := by
      change a / B^(36/5:ℝ) / (Q^(36/5:ℝ)*D^4) = _
      rw [Real.mul_rpow hB.le hQ.le, div_div, div_div, mul_assoc]
    _ ≤ (F.incompleteAdjoint G 1).re / D^4 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (div_le_div_of_nonneg_left ha.le (Real.rpow_pos_of_pos hN _)
        (Real.rpow_le_rpow hN.le hNG (by norm_num))).trans (H G)
    _ ≤ ‖F.incompleteAdjoint G 1‖ / D^4 :=
      div_le_div_of_nonneg_right (Complex.re_le_norm _) (by positivity)
    _ ≤ _ := F.residue_lower_iStarZero_value E

/-- For each exponent δ the estimate of (3.7) holds uniformly even when the
tabulated conductor grows, provided it is at most A N^(δ/16). -/
theorem residue_lower_of_adjointAboveThree_le_rpow (F : TateLevelFrickeForms)
    {δ A : ℝ} (hδ : 0 < δ) (hA : 0 < A) :
    ∃ c : ℝ, 0 < c ∧ ∀ E : RationalCurve,
      (adjointConductorAboveThree E : ℝ) ≤ A * (curveAlgorithmicConductor E : ℝ)^(δ/16) →
      c * (curveAlgorithmicConductor E : ℝ)^(-δ) ≤ F.incompleteAdjointResidue E := by
  let B : ℝ := 2^8 * 3^5
  have hB : 0 < B := by norm_num [B]
  obtain ⟨b, hb, hrep⟩ := F.residue_lower_of_36_5_lt (δ := 8) (by norm_num)
  obtain ⟨a, ha, hlocal⟩ := F.incompleteAdjointResidue_iStarZeroTwist_lower (half_pos hδ)
  refine ⟨(b*(B*A)^(-(8:ℝ)))*a, by positivity, fun E hQ => ?_⟩
  let G := twistAt E (iStarZeroTwist E : ℤ)
  let N : ℝ := curveAlgorithmicConductor E
  let M : ℝ := curveAlgorithmicConductor G
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero E))
  have hM : 0 < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero G))
  have hMG : M ≤ B*(adjointConductorAboveThree E : ℝ) := by
    dsimp only [M, B, G]
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (by decide) (adjointConductorAboveThree_pos E))
      (iStarZeroTwist_conductor_dvd E)
  have hMP : M ≤ B*A*N^(δ/16) := by
    rw [mul_assoc]
    exact hMG.trans (mul_le_mul_of_nonneg_left hQ hB.le)
  have htw := iStarZeroTwist_squarefree_dvd E
  have hd : 0 < (iStarZeroTwist E : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero htw.1.ne_zero)
  have hdN : (iStarZeroTwist E : ℝ) ≤ N := by
    dsimp only [N]
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero E)) htw.2
  have hbase : b * (B*A*N^(δ/16))^(-(8:ℝ)) ≤ F.incompleteAdjointResidue G :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hM hMP (by norm_num)) hb.le).trans (hrep G)
  have hdel := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hd hdN
    (neg_nonpos.mpr (half_pos hδ).le)) ha.le
  calc
    _ = (b*(B*A*N^(δ/16))^(-(8:ℝ))) * (a*N^(-(δ/2))) := by
      rw [Real.mul_rpow (mul_pos hB hA).le (Real.rpow_nonneg hN.le _), ← Real.rpow_mul hN.le,
        show δ/16 * (-(8:ℝ)) = -(δ/2) by ring,
        show -δ = -(δ/2) + -(δ/2) by ring, Real.rpow_add hN]
      ring
    _ ≤ _ := (mul_le_mul hbase hdel (by positivity) (F.incompleteAdjointResidue_pos G).le).trans (hlocal E)

end
end AbcLFunctions.TateLevelFrickeForms
