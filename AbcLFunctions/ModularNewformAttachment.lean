import AbcLFunctions.ModularCoefficientMatching
import TauCeti.NumberTheory.ModularForms.Newforms.Fricke
import TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform
import TauCeti.NumberTheory.ModularForms.TrivialNebentypus

namespace AbcLFunctions
open HeckeRing.GL2 TauCeti UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm
noncomputable section

local instance (E : RationalCurve) : NeZero (curveAlgorithmicConductor E) :=
  ⟨curveAlgorithmicConductor_ne_zero E⟩

private def newformGammaZero {N : ℕ} [NeZero N] (f : Newform N 2)
    (hχ : f.χ = 1) : Gamma0WeightTwo N :=
  cuspFormCharSpaceOneEquiv N 2 ⟨f.toCuspForm, hχ ▸ f.mem_charSpace⟩

private theorem newformGammaZero_qExpansion {N : ℕ} [NeZero N] (f : Newform N 2) (hχ : f.χ = 1) :
    qExpansion 1 (newformGammaZero f hχ) = qExpansion 1 f.toCuspForm := rfl

private theorem newformGammaZero_coe {N : ℕ} [NeZero N] (f : Newform N 2) (hχ : f.χ = 1) :
    (newformGammaZero f hχ : ℍ → ℂ) = (f.toCuspForm : ℍ → ℂ) := rfl

private theorem unitCharacter_prime {N p : ℕ} (hp : p.Prime) :
    (MulChar.ofUnitHom (1 : (ZMod N)ˣ →* ℂˣ) : DirichletCharacter ℂ N) (p : ZMod N) =
      if p ∣ N then 0 else 1 := by
  classical
  by_cases hd : p ∣ N
  · rw [ite_eq_left hd]
    exact MulChar.map_nonunit _ (fun hu => hp.coprime_iff_not_dvd.mp ((ZMod.isUnit_iff_coprime _ _).mp hu) hd)
  · rw [ite_eq_right hd]
    have hu : IsUnit (p : ZMod N) := (ZMod.isUnit_iff_coprime _ _).mpr (hp.coprime_iff_not_dvd.mpr hd)
    rw [← hu.unit_spec, MulChar.ofUnitHom_coe]
    rfl

/-- The full Hecke recurrence for a weight-two newform of trivial character.
The coefficient of the second term detects whether the prime divides the level. -/
theorem newform_primePower_recurrence {M : ℕ} [NeZero M] (f : Newform M 2) (hχ : f.χ = 1)
    {p : ℕ} (hp : p.Prime) (j : ℕ) :
    (qExpansion 1 f.toCuspForm).coeff (p ^ (j + 2)) =
      (qExpansion 1 f.toCuspForm).coeff p * (qExpansion 1 f.toCuspForm).coeff (p ^ (j + 1)) -
      (if p ∣ M then 0 else (p : ℂ)) * (qExpansion 1 f.toCuspForm).coeff (p ^ j) := by
  have h := f.toEigenform.qExpansion_coeff_prime_pow_add_two f.toEigenform_qExpansion_coeff_one hp j
  rw [Newform.toEigenform_toCuspForm, Newform.toEigenform_χ, hχ, unitCharacter_prime hp] at h
  split_ifs at h ⊢ <;> simpa using h

/-- For a candidate newform, matching the prime coefficients and the set of
primes dividing the level already gives the full elliptic Fourier expansion. -/
theorem newform_coeff_eq_of_prime_support (E : RationalCurve) {M : ℕ} [NeZero M]
    (f : Newform M 2) (hχ : f.χ = 1)
    (hPrime : ∀ p, p.Prime → (qExpansion 1 f.toCuspForm).coeff p = (E.val.LFunction p : ℂ))
    (hDiv : ∀ p, p.Prime → (p ∣ M ↔ p ∣ curveAlgorithmicConductor E)) :
    ∀ n, (qExpansion 1 f.toCuspForm).coeff n = (E.val.LFunction n : ℂ) := by
  apply qExpansion_eq_of_prime_coefficients E (newformGammaZero f hχ) f.isNorm _ hPrime
  · intro p hp j
    simpa only [newformGammaZero_qExpansion, ← hDiv p hp] using
      newform_primePower_recurrence f hχ hp j
  · intro m n hmn
    simpa only [newformGammaZero_qExpansion, Newform.toEigenform_toCuspForm] using
      f.toEigenform.qExpansion_coeff_mul f.toEigenform_qExpansion_coeff_one hmn

/-- At the arithmetic Tate level, all Fourier coefficients and the Fricke
eigenvalue follow from a trivial-nebentypus weight-two newform whose prime
coefficients equal the elliptic coefficients at every prime. -/
def TateLevelFrickeForms.ofNewformsAtPrimes
    (hMod : ∀ E : RationalCurve, ∃ f : Newform (curveAlgorithmicConductor E) 2,
      f.χ = 1 ∧ ∀ p, p.Prime → (qExpansion 1 f.toCuspForm).coeff p = (E.val.LFunction p : ℂ)) :
    TateLevelFrickeForms := by
  classical
  choose f hχ hp using hMod
  refine ⟨fun E => newformGammaZero (f E) (hχ E), fun E => (f E).frickeSign (hχ E),
    fun E => newform_coeff_eq_of_prime_support E (f E) (hχ E) (hp E) (fun _ _ => Iff.rfl), ?_⟩
  intro E
  rw [newformGammaZero_coe]
  have h := congrArg
    (fun g : CuspForm ((Gamma1 (curveAlgorithmicConductor E)).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2 =>
      (g : ℍ → ℂ))
    ((f E).normalizedFrickeOperatorCusp_eq_frickeSign_smul (hχ E))
  simpa only [coe_normalizedFrickeOperatorCusp, atkinLehnerNormalizer_def, sub_self,
    zpow_zero, one_smul, FunLike.coe_smul] using h

/-- The exact signature of PaperLib's conductor-level modularity theorem, including bad primes. -/
abbrev ConductorLevelModularity : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    ∃ (_ : NeZero (Ideal.absNorm (E.algorithmicConductor ℤ)))
      (f : Newform (Ideal.absNorm (E.algorithmicConductor ℤ)) 2),
      f.χ = 1 ∧ ∀ n : ℕ, (qExpansion 1 f.toCuspForm).coeff n = (E.LFunction n : ℂ)

/-- The form used in the double Dirichlet series, with the paper's Fricke normalization. -/
def TateLevelFrickeForms.ofConductorLevelModularity (h : ConductorLevelModularity) :
    TateLevelFrickeForms :=
  ofNewformsAtPrimes (by
    intro E
    let _ : E.val.IsElliptic := E.property
    obtain ⟨_, f, hχ, hf⟩ := h E.val
    exact ⟨f, hχ, fun p _ ↦ hf p⟩)

end
end AbcLFunctions

