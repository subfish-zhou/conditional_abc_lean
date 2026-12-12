import AbcLFunctions.WatkinsEulerTransfer
import AbcLFunctions.IncompleteResiduePower

/-! Explicit finite Euler-factor loss in (3.7), including the density factor. -/

namespace AbcLFunctions
noncomputable section

/-- For distinct integers at least two, the smallest product with k factors
is obtained at 2, …, k+1. Its value is 1/(k+1). -/
theorem finite_density_lower (S : Finset ℕ) (hS : ∀ n ∈ S, 2 ≤ n) :
    (1+(S.card:ℝ))⁻¹ ≤ ∏ n ∈ S, (1-(n:ℝ)⁻¹) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert p S hp ih =>
    have h₂ := hS p (Finset.mem_insert_self ..)
    have hs : ∀ n ∈ S, 2 ≤ n := fun n hn => hS n (Finset.mem_insert_of_mem hn)
    have hsub : S ⊆ Finset.Ico 2 p := fun n hn => Finset.mem_Ico.mpr ⟨hs n hn,hp n hn⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hcard
    have hk : S.card+2 ≤ p := by omega
    have hk' : (S.card:ℝ)+2 ≤ p := by exact_mod_cast hk
    have hp₀ : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    have hk₀ : (0:ℝ) < 1+S.card := by positivity
    have hfactor : 0 ≤ 1-(p:ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))
    have hn : p ∉ S := fun h => (hp p h).false
    rw [Finset.card_insert_of_notMem hn,Finset.prod_insert hn,Nat.cast_add_one]
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih hs) hfactor)
    have hk₁ : 0 < 1+((S.card:ℝ)+1) := by positivity
    field_simp
    linarith

namespace TateLevelFrickeForms

/-- Restoring the full Euler product and taking the finite local density costs at
most (1 + ω(2N))⁴, uniformly over all ramified degree-three rows. -/
theorem residue_lower_restored_div_card (F : TateLevelFrickeForms) (E : RationalCurve)
    (roots : ℕ → List ℂ)
    (hdeg : ∀ p ∈ (2*curveAlgorithmicConductor E).primeFactors, (roots p).length ≤ 3)
    (hroot : ∀ p ∈ (2*curveAlgorithmicConductor E).primeFactors, ∀ a ∈ roots p, ‖a‖ ≤ 1) :
    ‖F.restoredAdjointValue E roots‖ / (1+((2*curveAlgorithmicConductor E).primeFactors.card:ℝ))^4 ≤
      F.incompleteAdjointResidue E := by
  let S := (2*curveAlgorithmicConductor E).primeFactors
  have h₂ (p : ℕ) (hp : p ∈ S) : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have hpos (p : ℕ) (hp : p ∈ S) : 0 ≤ 1-(p:ℝ)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (one_le_two.trans (h₂ p hp))))
  rw [F.incompleteAdjointResidue_eq_restored E roots hroot,div_eq_mul_inv,← inv_pow]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  change (1+(S.card:ℝ))⁻¹^4 ≤ ∏ p ∈ S, _
  apply (pow_le_pow_left₀ (by positivity) (finite_density_lower S h₂) 4).trans
  rw [← Finset.prod_pow]
  apply Finset.prod_le_prod₀ (fun p hp => pow_nonneg (hpos p hp) 4)
  intro p hp
  rw [pow_succ,mul_comm]
  exact mul_le_mul_of_nonneg_left (adjointInverseFactor_lower (h₂ p hp) (hdeg p hp) (hroot p hp))
    (hpos p hp)

/-- Pointwise transfer of Watkins's published constant. In its application
Q is the complete symmetric-square conductor and the value bound is used
for Q ≥ 142. The transfer itself only requires the indicated inequality. -/
theorem residue_lower_of_watkins_value (F : TateLevelFrickeForms) (E : RationalCurve)
    (roots : ℕ → List ℂ)
    (hdeg : ∀ p ∈ (2*curveAlgorithmicConductor E).primeFactors, (roots p).length ≤ 3)
    (hroot : ∀ p ∈ (2*curveAlgorithmicConductor E).primeFactors, ∀ a ∈ roots p, ‖a‖ ≤ 1)
    (L : ℂ → ℂ) (hc : ContinuousAt L 1)
    (he : ∀ x : ℝ, 1 < x → L (x:ℂ) = ∏' p : Nat.Primes, symmetricSquareEulerFactor
      (actualAdjointRoots (I := F.bsdInvariants) E roots) p (x:ℂ))
    (Q : ℕ) (hW : 0.033/Real.log (Q:ℝ) ≤ ‖L 1‖) :
    0.033 / (Real.log (Q:ℝ)*(1+((2*curveAlgorithmicConductor E).primeFactors.card:ℝ))^4) ≤
      F.incompleteAdjointResidue E := by
  have h := F.residue_lower_restored_div_card E roots hdeg hroot
  rw [F.restoredAdjointValue_eq_of_global_euler E roots hroot L hc he] at h
  rw [← div_div]
  exact (div_le_div_of_nonneg_right hW (by positivity)).trans h

/-- Shifting to −3/4 and multiplying by the actual deleted-prime density
gives this bound for the residue of every rational elliptic curve. -/
theorem residue_lower_36_5_div_card (F : TateLevelFrickeForms) :
    ∃ c : ℝ, 0 < c ∧ ∀ E : RationalCurve,
      c / ((curveAlgorithmicConductor E:ℝ)^(36/5:ℝ) * (1+((2*curveAlgorithmicConductor E).primeFactors.card:ℝ))) ≤
        F.incompleteAdjointResidue E := by
  obtain ⟨c,hc,h⟩ := F.incompleteAdjoint_lower_power_36_5
  refine ⟨c,hc,fun E => ?_⟩
  let S := (2*curveAlgorithmicConductor E).primeFactors
  have hS := finite_density_lower S (fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  rw [← div_div,div_eq_mul_inv (c / _)]
  exact mul_le_mul (h E) hS (by positivity) (F.incompleteAdjoint_nonneg_at_one E)

theorem residue_lower_nine_div_card (F : TateLevelFrickeForms) :
    ∃ c : ℝ, 0 < c ∧ ∀ E : RationalCurve,
      c / ((curveAlgorithmicConductor E:ℝ)^9 * (1+((2*curveAlgorithmicConductor E).primeFactors.card:ℝ))) ≤
        F.incompleteAdjointResidue E := by
  obtain ⟨c, hc, H⟩ := F.residue_lower_36_5_div_card
  refine ⟨c, hc, fun E => le_trans ?_ (H E)⟩
  have hN : (1:ℝ) ≤ curveAlgorithmicConductor E :=
    Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (curveAlgorithmicConductor_ne_zero E))
  apply div_le_div_of_nonneg_left hc.le (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa only [Real.rpow_ofNat] using Real.rpow_le_rpow_of_exponent_le hN (by norm_num : (36/5:ℝ) ≤ 9)

end TateLevelFrickeForms
end
end AbcLFunctions
