import AbcLFunctions.ResidueEstimate
import Mathlib.Topology.Order.IntermediateValue

/-! Removing the specified finite Euler factors from the analytic symmetric-square function. -/

open Set
open scoped ComplexConjugate

namespace AbcLFunctions

noncomputable section

private def adjointDeletionPath (p : ℕ) (roots : List ℂ) (x : ℝ) : ℂ :=
  (roots.map fun z => 1 - (x : ℂ) * z / (p : ℂ)).prod

private theorem adjointDeletionPath_conj (p : ℕ) {roots : List ℂ}
    (hconj : (roots.map conj).Perm roots) (x : ℝ) :
    conj (adjointDeletionPath p roots x) = adjointDeletionPath p roots x := by
  unfold adjointDeletionPath
  rw [map_list_prod]
  simpa only [List.map_map, Function.comp_def, map_sub, map_one, map_div₀,
    map_mul, Complex.conj_ofReal, map_natCast] using
    (hconj.map (fun z => 1 - (x : ℂ) * z / (p : ℂ))).prod_eq

private theorem adjointDeletionPath_ne_zero {p : ℕ} (hp : p.Prime) {roots : List ℂ}
    (hroot : ∀ z ∈ roots, ‖z‖ ≤ 1) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    adjointDeletionPath p roots x ≠ 0 := by
  apply List.prod_ne_zero
  intro h
  obtain ⟨z, hz, hzero⟩ := List.mem_map.mp h
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp₁ : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hnorm : ‖(x : ℂ) * z / (p : ℂ)‖ < 1 := by
    rw [norm_div, norm_mul, Complex.norm_of_nonneg hx.1, Complex.norm_natCast]
    apply (div_lt_iff₀ hp₀).2
    exact (mul_le_mul hx.2 (hroot z hz) (norm_nonneg _) zero_le_one).trans_lt (by simpa using hp₁)
  have hEq := sub_eq_zero.mp hzero
  rw [← hEq, norm_one] at hnorm
  exact (lt_irrefl (1 : ℝ)) hnorm

/-- At the center used in (3.7) the local deletion polynomial is positive and
equals the product of absolute values. Conjugation stability suffices for the
reality assertion, including factors with repeated roots. -/
theorem adjointInverseFactor_eq_complexDeletion {p : ℕ} (hp : p.Prime) {roots : List ℂ}
    (hconj : (roots.map conj).Perm roots) (hroot : ∀ z ∈ roots, ‖z‖ ≤ 1) :
    (adjointInverseFactor p roots : ℂ) = (roots.map fun z => 1 - z / (p : ℂ)).prod := by
  let F := adjointDeletionPath p roots
  have hFcont : Continuous F := by
    apply continuous_list_prod roots
    intro z _
    fun_prop
  have hRe (x : ℝ) : (F x).im = 0 :=
    Complex.conj_eq_iff_im.mp (adjointDeletionPath_conj p hconj x)
  have hF₀ : (F 0).re = 1 := by simp [F, adjointDeletionPath]
  have hpos : 0 < (F 1).re := by
    by_contra! h
    obtain ⟨x, hx, hEq⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
      (Complex.continuous_re.comp hFcont).continuousOn ⟨h, by change 0 ≤ (F 0).re; rw [hF₀]; norm_num⟩
    exact adjointDeletionPath_ne_zero hp hroot hx (Complex.ext hEq (hRe x))
  have hreal : ((F 1).re : ℂ) = F 1 := Complex.ext rfl (hRe 1).symm
  have hnorm : adjointInverseFactor p roots = ‖F 1‖ := by
    rw [adjointInverseFactor]
    change _ = ‖(roots.map fun z => 1 - (1 : ℂ) * z / (p : ℂ)).prod‖
    simp
  have hF₁ : F 1 = (roots.map fun z => 1 - z / (p : ℂ)).prod := by simp [F, adjointDeletionPath]
  rw [← hF₁, hnorm, ← hreal, Complex.norm_of_nonneg hpos.le]

/-- The axis function in (3.9) formed from a full symmetric-square continuation
and its inverse Euler roots. The dilation by two uses the unitary normalization. -/
def symmetricSquareResidueAxis (N : ℕ) (L : ℂ → ℂ) (roots : ℕ → List ℂ) (s : ℂ) : ℂ :=
  L (2 * s) * ∏ p ∈ (2 * N).primeFactors,
    (1 - (p : ℂ)⁻¹) * ((roots p).map fun z => 1 - z * (p : ℂ) ^ (-(2 * s))).prod

/-- Evaluating the genuine axis expression recovers the real quantity used in
the uniform residue estimate (3.7). -/
theorem symmetricSquareResidueAxis_center (N : ℕ) (L : ℂ → ℂ) (roots : ℕ → List ℂ) (V : ℝ)
    (hL : L 1 = (V : ℂ))
    (hconj : ∀ p ∈ (2 * N).primeFactors, ((roots p).map conj).Perm (roots p))
    (hroot : ∀ p ∈ (2 * N).primeFactors, ∀ z ∈ roots p, ‖z‖ ≤ 1) :
    symmetricSquareResidueAxis N L roots (1 / 2) =
      ((V * ∏ p ∈ (2 * N).primeFactors, (1 - (p : ℝ)⁻¹) * adjointInverseFactor p (roots p) : ℝ) : ℂ) := by
  unfold symmetricSquareResidueAxis
  rw [show (2 : ℂ) * (1 / 2) = 1 by norm_num, hL, Complex.ofReal_mul, Complex.ofReal_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_inv, Complex.ofReal_natCast,
    adjointInverseFactor_eq_complexDeletion (Nat.prime_of_mem_primeFactors hp) (hconj p hp) (hroot p hp)]
  simp only [Complex.cpow_neg_one, div_eq_mul_inv]

end

end AbcLFunctions
