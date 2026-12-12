import AbcLFunctions.MartinWatkinsEuler

namespace AbcLFunctions
noncomputable section

private theorem small_factor_upper {p : ℕ} (hp : p.Prime) (roots : ℕ → List ℂ)
    (hd : (roots p).length ≤ 3) (hn : ∀ r ∈ roots p, ‖r‖ ≤ 1) :
    ‖symmetricSquareEulerFactor roots p 1‖ ≤ 8 := by
  have hhalf : (1/2 : ℝ) ≤ 1 - (p : ℝ)⁻¹ := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 2) (show (2:ℝ) ≤ p by exact_mod_cast hp.two_le)
    linarith
  have hlow := (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hhalf 3).trans
    (adjointInverseFactor_lower hp.two_le hd hn)
  have he := TateLevelFrickeForms.eulerFactor_norm_mul_inverse hp roots hn
  nlinarith [mul_le_mul_of_nonneg_left hlow (norm_nonneg (symmetricSquareEulerFactor roots p 1))]

/-- Uniform cost of restoring the omitted Euler factors at two and three.
Three inverse roots of modulus at most one at each place suffice. -/
theorem TateLevelFrickeForms.restoredAdjointValue_le_sixtyfour (F : TateLevelFrickeForms)
    (E : RationalCurve) (roots : ℕ → List ℂ)
    (ha : ∀ p ∈ (2 * curveAlgorithmicConductor E).primeFactors, 3 < p →
      roots p = adjointRootsAboveThree E p)
    (hs : ∀ p ∈ (2 * curveAlgorithmicConductor E).primeFactors, p ≤ 3 →
      (roots p).length ≤ 3 ∧ ∀ r ∈ roots p, ‖r‖ ≤ 1) :
    ‖F.restoredAdjointValue E roots‖ ≤
      64 * ‖F.restoredAdjointValue E (adjointRootsAboveThree E)‖ := by
  classical
  let S := (2 * curveAlgorithmicConductor E).primeFactors
  let B := S.filter (· ≤ 3)
  let f (p : ℕ) := ‖symmetricSquareEulerFactor roots p 1‖
  let g (p : ℕ) := ‖symmetricSquareEulerFactor (adjointRootsAboveThree E) p 1‖
  have hlocal (p : ℕ) (hp : p ∈ S) : f p ≤ (if p ∈ B then 8 else 1) * g p := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    by_cases h : p ≤ 3
    · have hmem : p ∈ B := Finset.mem_filter.mpr ⟨hp,h⟩
      have hg : g p = 1 := by
        simp [g, symmetricSquareEulerFactor, adjointRootsAboveThree, hprime, Nat.not_lt.mpr h]
      rw [ite_eq_left hmem, hg, mul_one]
      exact small_factor_upper hprime roots (hs p hp h).1 (hs p hp h).2
    · have hmem : p ∉ B := fun hb => h (Finset.mem_filter.mp hb).2
      rw [ite_eq_right hmem, one_mul]
      exact le_of_eq (by simp only [f, g, symmetricSquareEulerFactor, ha p hp (Nat.lt_of_not_ge h)])
  have hB : B ⊆ ({2,3} : Finset ℕ) := by
    intro p hp
    obtain ⟨hm, hle⟩ := Finset.mem_filter.mp hp
    have := (Nat.prime_of_mem_primeFactors hm).two_le
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hc : B.card ≤ 2 := (Finset.card_le_card hB).trans (by decide)
  have hprod : (∏ p ∈ S, if p ∈ B then (8:ℝ) else 1) = 8^B.card := by
    rw [← Finset.prod_filter]
    have heq : S.filter (· ∈ B) = B :=
      Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (Finset.filter_subset _ _))
    rw [heq, Finset.prod_const]
  have hdecomp : (∏ p ∈ S, f p) ≤ 64 * ∏ p ∈ S, g p := by
    calc
      _ ≤ ∏ p ∈ S, ((if p ∈ B then 8 else 1) * g p) :=
        Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) hlocal
      _ = 8^B.card * ∏ p ∈ S, g p := by rw [Finset.prod_mul_distrib, hprod]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) hc).trans_eq (by norm_num)
  simp only [restoredAdjointValue, norm_mul, norm_prod]
  change _ * (∏ p ∈ S, f p) ≤ 64 * (_ * ∏ p ∈ S, g p)
  exact (mul_le_mul_of_nonneg_left hdecomp (norm_nonneg _)).trans_eq (by ring)

/-- Watkins's published bound, transferred from any continuous complete L-function
with the specified right-half-line Euler product. The conductor at 2 and 3 is
needed only through the two displayed conductor inequalities. -/
theorem watkinsLowerAboveThree_of_full_euler (F : TateLevelFrickeForms)
    (Q : RationalCurve → ℕ) (L : RationalCurve → ℂ → ℂ)
    (roots : RationalCurve → ℕ → List ℂ)
    (hQ : ∀ E, adjointConductorAboveThree E ≤ Q E ∧ Q E ≤ (curveAlgorithmicConductor E)^2)
    (ha : ∀ E p, p ∈ (2*curveAlgorithmicConductor E).primeFactors → 3 < p →
      roots E p = adjointRootsAboveThree E p)
    (hs : ∀ E p, p ∈ (2*curveAlgorithmicConductor E).primeFactors → p ≤ 3 →
      (roots E p).length ≤ 3 ∧ ∀ a ∈ roots E p, ‖a‖ ≤ 1)
    (hc : ∀ E, ContinuousAt (L E) 1)
    (he : ∀ E (x : ℝ), 1 < x → L E (x:ℂ) = ∏' p : Nat.Primes, symmetricSquareEulerFactor
      (actualAdjointRoots (I := F.bsdInvariants) E (roots E)) p (x:ℂ))
    (hW : ∀ E, 142 ≤ Q E → 0.033 / Real.log (Q E : ℝ) ≤ ‖L E 1‖) :
    WatkinsLowerAboveThree F := by
  refine ⟨0.033/64, by norm_num, fun E hlarge => ?_⟩
  have hq := hlarge.trans (hQ E).1
  have hq' : 1 < (Q E : ℝ) := by exact_mod_cast (show 1 < Q E from lt_of_lt_of_le (by decide : 1 < 142) hq)
  have hlog := Real.log_le_log (zero_lt_one.trans hq')
    (show (Q E : ℝ) ≤ (curveAlgorithmicConductor E : ℝ)^2 by exact_mod_cast (hQ E).2)
  have hn (p : ℕ) (hp : p ∈ (2*curveAlgorithmicConductor E).primeFactors) : ∀ a ∈ roots E p, ‖a‖ ≤ 1 := by
    by_cases h : p ≤ 3
    · exact (hs E p hp h).2
    · rw [ha E p hp (Nat.lt_of_not_ge h)]
      exact (adjointRootsAboveThree_bounds E p).2
  have hl := hW E hq
  rw [← F.restoredAdjointValue_eq_of_global_euler E (roots E) hn (L E) (hc E) (he E)] at hl
  have h := (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 0.033) (Real.log_pos hq') hlog).trans
    (hl.trans (F.restoredAdjointValue_le_sixtyfour E (roots E) (ha E) (hs E)))
  calc
    _ = (0.033 / Real.log ((curveAlgorithmicConductor E : ℝ)^2)) / 64 := by ring
    _ ≤ _ := (div_le_iff₀ (by norm_num : (0:ℝ) < 64)).mpr (by linarith only [h])

end
end AbcLFunctions
