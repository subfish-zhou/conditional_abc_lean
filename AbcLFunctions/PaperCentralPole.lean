import AbcLFunctions.RankinMeromorphic
import AbcLFunctions.FreyResidueLower
import Mathlib.Analysis.Meromorphic.Order

/-! The simple pole and its nonzero coefficient in Lemma 3.3. -/

namespace AbcLFunctions.TateLevelFrickeForms

open Filter Set
open scoped Topology

/-- On the central slice, the order of the scalar series at one is exactly minus one. -/
theorem paperCentralPole_order (F : TateLevelFrickeForms) (E : RationalCurve) :
    meromorphicOrderAt (F.paperDoubleDirichlet.Z E (1/2)) 1 = (-1 : ℤ) := by
  let D := F.paperDoubleDirichlet
  let ρ : ℂ := F.incompleteAdjointResidue E
  obtain ⟨H, hH, hZ⟩ := D.central_laurent E ρ (F.incompleteAdjointResidueClasses E).tendsto
  apply (meromorphicOrderAt_eq_int_iff (RankinSelberg.centralSlice_meromorphic D E 1)).2
  refine ⟨fun z => (z - 1) * H z + ρ, ?_, ?_, ?_⟩
  · exact ((analyticAt_id.sub analyticAt_const).mul (hH 1 (by simp))).add analyticAt_const
  · simpa [ρ] using (F.incompleteAdjointResidue_pos E).ne'
  · have h₀ : ∀ᶠ z : ℂ in 𝓝[≠] 1, z ≠ 0 := eventually_ne_nhdsWithin one_ne_zero
    have h₁ : ∀ᶠ z : ℂ in 𝓝[≠] 1, z ≠ 1 := self_mem_nhdsWithin
    filter_upwards [h₀, h₁] with z hz₀ hz₁
    rw [hZ z hz₀ hz₁]
    simp only [zpow_neg_one, smul_eq_mul]
    field_simp [sub_ne_zero.mpr hz₁]

/-- The coefficient of the pole is the incomplete symmetric-square value
times the product of local densities, with the normalization of (3.7). -/
theorem paperCentralPole_residue (F : TateLevelFrickeForms) (E : RationalCurve) :
    Tendsto (fun w : ℂ => (w - 1) * F.paperDoubleDirichlet.Z E (1/2) w) (𝓝[≠] 1)
      (𝓝 ((∏ p ∈ (2 * curveAlgorithmicConductor E).primeFactors, (1 - (p : ℂ)⁻¹)) *
        F.incompleteAdjoint E 1)) := by
  have h := (F.incompleteAdjointResidueClasses E).tendsto
  convert h using 2
  unfold incompleteAdjointResidue
  push_cast
  rw [show ((F.incompleteAdjoint E 1).re : ℂ) = F.incompleteAdjoint E 1 from
    Complex.ext rfl (F.incompleteAdjoint_real_at_one E).symm]
  exact mul_comm _ _

/-- Holomorphy off the pole in the open half-plane of Lemma 3.3. -/
theorem paperCentralPole_analytic (F : TateLevelFrickeForms) (E : RationalCurve) :
    AnalyticOnNhd ℂ (F.paperDoubleDirichlet.Z E (1/2)) {w | 0 < w.re ∧ w ≠ 1} := by
  let D := F.paperDoubleDirichlet
  let ρ : ℂ := F.incompleteAdjointResidue E
  obtain ⟨H,hH,hZ⟩ := D.central_laurent E ρ (F.incompleteAdjointResidueClasses E).tendsto
  intro w ⟨hw,hw₁⟩
  have hw₀ : w ≠ 0 := fun he => by simp [he] at hw
  apply ((hH w hw₀).add (analyticAt_const.div (analyticAt_id.sub analyticAt_const)
    (sub_ne_zero.mpr hw₁))).congr
  filter_upwards [isOpen_ne.mem_nhds hw₀, isOpen_ne.mem_nhds hw₁] with z hz₀ hz₁
  exact (hZ z hz₀ hz₁).symm

/-- Polynomial growth at large height throughout each closed vertical strip
in the open right half-plane. Both constants are allowed to depend on the curve and strip. -/
theorem paperCentralPole_strip (F : TateLevelFrickeForms) (E : RationalCurve)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ w : ℂ, w.re ∈ Icc a b → 1 ≤ |w.im| →
      ‖F.paperDoubleDirichlet.Z E (1/2) w‖ ≤ C * (1 + |w.im|)^k := by
  let K : Set (ℝ × ℝ) := ({0} : Set ℝ) ×ˢ Icc (a-1/2) (b-1/2)
  obtain ⟨C,hC,k,hG⟩ := F.paperSectors.clearedAverage_growth E K
    (isCompact_singleton.prod isCompact_Icc) (subset_univ _)
  have hb := ha.trans_le hab
  refine ⟨C * (b+2)^k, by positivity, k, fun w hw ht => ?_⟩
  let z : ℂ × ℂ := (1/2,w)
  have hz : z ∈ Continuation.tube K := by
    exact ⟨by norm_num [z, Continuation.centeredReal], sub_le_sub_right hw.1 _,
      sub_le_sub_right hw.2 _⟩
  have h₀ : 1 ≤ ‖w‖ := ht.trans (Complex.abs_im_le_norm _)
  have h₁ : 1 ≤ ‖w-1‖ := ht.trans (by simpa using Complex.abs_im_le_norm (w-1))
  have hp : 1 ≤ ‖LocalFactors.polarFactor z‖ := by
    dsimp only [z]
    rw [central_polarFactor, norm_mul, norm_pow, norm_pow]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h₀) (one_le_pow₀ h₁)
  have hzbound : ‖z‖ ≤ b + 1 + |w.im| := by
    apply max_le
    · change ‖(1/2 : ℂ)‖ ≤ _
      norm_num [norm_div]
      linarith [abs_nonneg w.im]
    · calc
        ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im _
        _ ≤ b + 1 + |w.im| := by rw [abs_of_nonneg (ha.le.trans hw.1)]; linarith [hw.2]
  have hscale : 1 + ‖z‖ ≤ (b+2)*(1+|w.im|) := by
    nlinarith [mul_nonneg hb.le (abs_nonneg w.im), abs_nonneg w.im]
  calc
    _ ≤ ‖F.paperSectors.clearedAverage E z‖ := by
      rw [F.paperSectors.clearedAverage_eq E z (norm_pos_iff.mp (zero_lt_one.trans_le hp)), norm_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) hp
    _ ≤ C * (1+‖z‖)^k := hG z hz
    _ ≤ C * ((b+2)*(1+|w.im|))^k := by gcongr
    _ = _ := by rw [mul_pow, mul_assoc]

end AbcLFunctions.TateLevelFrickeForms
