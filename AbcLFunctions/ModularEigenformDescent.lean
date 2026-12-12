import TauCeti.NumberTheory.ModularForms.Newforms.Coefficient
import TauCeti.NumberTheory.ModularForms.Newforms.Decomposition
import TauCeti.NumberTheory.ModularForms.TrivialNebentypus

/-! Passage from the coefficient relations of a weight-two form on Γ₀(N) to
a primitive form at a divisor of N, as needed for FLT residual modularity. -/

namespace AbcLFunctions

open HeckeRing.GL2 CongruenceSubgroup UpperHalfPlane
open scoped MatrixGroups ModularForm

/-- A normalized Γ₀(N) cusp form with the coprime multiplicativity and good
prime-power recursion in FLT's `CuspForm.IsNormalizedEigenform` has the good
prime coefficients of a trivial-nebentypus newform of divisor level. -/
theorem exists_newform_of_gammaZero_coefficient_relations {N : ℕ} [NeZero N]
    (f : CuspForm (Gamma0 N) 2) (h₁ : (qExpansion 1 f).coeff 1 = 1)
    (hmul : ∀ m n : ℕ, m.Coprime n →
      (qExpansion 1 f).coeff (m * n) = (qExpansion 1 f).coeff m * (qExpansion 1 f).coeff n)
    (hpow : ∀ p r : ℕ, p.Prime → ¬ p ∣ N →
      (qExpansion 1 f).coeff (p ^ (r + 2)) =
        (qExpansion 1 f).coeff p * (qExpansion 1 f).coeff (p ^ (r + 1)) -
          p * (qExpansion 1 f).coeff (p ^ r)) :
    ∃ (M : ℕ) (_ : NeZero M) (_ : M ∣ N) (g : Newform M 2), g.χ = 1 ∧
      ∀ p : ℕ, p.Prime → ¬ p ∣ N →
        (qExpansion 1 g.toCuspForm).coeff p = (qExpansion 1 f).coeff p := by
  let F := (TauCeti.cuspFormCharSpaceOneEquiv N 2).symm f
  have hcoe : (F.val : ℍ → ℂ) = (f : ℍ → ℂ) := rfl
  have hnorm : (qExpansion 1 F.val).coeff 1 = 1 := h₁
  have hF : F.val ≠ 0 := by
    intro h
    rw [h] at hnorm
    change (qExpansion 1 (0 : ℍ → ℂ)).coeff 1 = 1 at hnorm
    rw [qExpansion_zero, map_zero] at hnorm
    exact zero_ne_one hnorm
  obtain ⟨e, he, _⟩ :=
    EigenformAwayFromLevel.exists_toCuspForm_eq_and_χ_eq_of_qExpansion_coeff_mul_of_prime_pow_add_two
      F.property hF hmul (fun p hp hpN r => by
        rw [hcoe]
        simpa using hpow p r hp (hp.coprime_iff_not_dvd.mp hpN))
  have henorm : (qExpansion 1 e.toCuspForm).coeff 1 = 1 := he ▸ hnorm
  obtain ⟨M, hM, hd, g, hχ, hg⟩ :=
    Newform.exists_newform_comp_unitsMap_eq_and_eigenvalue_eq_of_forall_heckeTCuspNat_eq_smul
      F.property hF (fun p hp hpN => he ▸ e.heckeTCuspNat_eq_eigenvalue_smul hp hpN)
  refine ⟨M, hM, hd, g, ?_, ?_⟩
  · apply MonoidHom.ext
    intro u
    obtain ⟨v, rfl⟩ := ZMod.unitsMap_surjective hd u
    exact DFunLike.congr_fun hχ v
  · intro p hp hpN
    have hc := hp.coprime_iff_not_dvd.mpr hpN
    have hec := e.qExpansion_coeff_eq_eigenvalue henorm ⟨p, hp.pos⟩ hc
    rw [he, hcoe] at hec
    exact (g.toEigenformAwayFromLevel.qExpansion_coeff_eq_eigenvalue g.isNorm
      ⟨p, hp.pos⟩ (hc.coprime_dvd_right hd)).trans
        ((hg p hp hc).trans hec.symm)

end AbcLFunctions
