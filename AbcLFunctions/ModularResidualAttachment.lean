import AbcLFunctions.ModularAdditivePrimes
import TauCeti.NumberTheory.ModularForms.Newforms.OrthogonalBasis
import Mathlib.RingTheory.Algebraic.Integral

/-! Lifting elliptic coefficient congruences in unbounded residue characteristic. -/

namespace AbcLFunctions

open Filter HeckeRing.GL2 UpperHalfPlane

/-- The coefficient has an integral lift whose reduction is the specified integer.
This is the coefficient congruence used in the FLT residual-modularity predicate. -/
def ResidualCoefficientEq (I : Ideal (integralClosure ℤ ℂ)) (z : ℂ) (a : ℤ) : Prop :=
  ∃ b : integralClosure ℤ ℂ, (b : ℂ) = z ∧ b - a ∈ I

/-- A fixed complex number and an integer that agree modulo proper ideals above
unbounded rational primes are equal. The ideals need not belong to a fixed number field. -/
theorem eq_intCast_of_frequently_residualCoefficientEq {z : ℂ} {a : ℤ}
    (h : ∃ᶠ ℓ : ℕ in atTop, ℓ.Prime ∧ ∃ I : Ideal (integralClosure ℤ ℂ),
      I ≠ ⊤ ∧ (ℓ : integralClosure ℤ ℂ) ∈ I ∧ ResidualCoefficientEq I z a) :
    z = (a : ℂ) := by
  obtain ⟨_, _, _, _, _, b, hb, _⟩ := h.exists
  by_contra hne
  have hb' : b - (a : integralClosure ℤ ℂ) ≠ 0 := by
    intro hz
    exact hne (hb.symm.trans (congrArg (fun x : integralClosure ℤ ℂ => (x : ℂ))
      (sub_eq_zero.mp hz)))
  obtain ⟨d, hd, hdiv⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ)
    (b - (a : integralClosure ℤ ℂ))).exists_ne_zero_dvd (mem_nonZeroDivisors_of_ne_zero hb')
  obtain ⟨ℓ, ⟨hℓ, I, hI, hℓI, b', hb', hsub⟩, hlarge⟩ :=
    (h.and_eventually (eventually_gt_atTop d.natAbs)).exists
  have he : b' = b := Subtype.ext (hb'.trans hb.symm)
  subst b'
  have hdI := I.mem_of_dvd hdiv hsub
  have hc : IsCoprime (ℓ : ℤ) d := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact hℓ.coprime_iff_not_dvd.mpr (fun hld =>
      (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hld).not_gt hlarge)
  obtain ⟨u, v, huv⟩ := hc.map (algebraMap ℤ (integralClosure ℤ ℂ))
  apply hI
  apply I.eq_top_iff_one.mpr
  rw [← huv]
  exact I.add_mem (I.mul_mem_left u (by simpa using hℓI)) (I.mul_mem_left v hdI)

/-- Fixed-level finiteness extracts one newform. Each residual system can use a
different newform and ideal, and need only see the specified primes below its
own residue characteristic. -/
theorem exists_newform_of_residual_coefficients {N : ℕ} [NeZero N] (a : ℕ → ℤ) (S : Set ℕ)
    (h : ∃ᶠ ℓ : ℕ in atTop, ∃ f : Newform N 2, f.χ = 1 ∧ ℓ.Prime ∧
      ∃ I : Ideal (integralClosure ℤ ℂ), I ≠ ⊤ ∧ (ℓ : integralClosure ℤ ℂ) ∈ I ∧
        ∀ p ∈ S, p < ℓ → ResidualCoefficientEq I ((qExpansion 1 f.toCuspForm).coeff p) (a p)) :
    ∃ f : Newform N 2, f.χ = 1 ∧ ∀ p ∈ S, (qExpansion 1 f.toCuspForm).coeff p = (a p : ℂ) := by
  obtain ⟨f, hf⟩ := frequently_exists.mp h
  refine ⟨f, hf.exists.choose_spec.1, ?_⟩
  intro p hp
  apply eq_intCast_of_frequently_residualCoefficientEq
  apply (hf.and_eventually (eventually_gt_atTop p)).mono
  rintro ℓ ⟨⟨_, hℓ, I, hI, hℓI, hc⟩, hlarge⟩
  exact ⟨hℓ, I, hI, hℓI, hc p hp hlarge⟩

local instance (E : RationalCurve) : NeZero (curveAlgorithmicConductor E) :=
  ⟨curveAlgorithmicConductor_ne_zero E⟩

/-- Characteristic-zero conductor-level modularity follows from residual
coefficient systems on the new subspace at the Tate level in unbounded
characteristic. Only good and multiplicative primes enter the congruences. -/
theorem conductorLevelModularity_of_residual_coefficients
    (h : ∀ E : RationalCurve, ∃ᶠ ℓ : ℕ in atTop, ∃ f : Newform (curveAlgorithmicConductor E) 2,
      f.χ = 1 ∧ ℓ.Prime ∧ ∃ I : Ideal (integralClosure ℤ ℂ), I ≠ ⊤ ∧
        (ℓ : integralClosure ℤ ℂ) ∈ I ∧ ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ curveAlgorithmicConductor E →
          p < ℓ → ResidualCoefficientEq I ((qExpansion 1 f.toCuspForm).coeff p) (E.val.LFunction p)) :
    ConductorLevelModularity := by
  intro W hW
  let E : RationalCurve := ⟨W, hW⟩
  let S := {p : ℕ | p.Prime ∧ ¬ p ^ 2 ∣ curveAlgorithmicConductor E}
  obtain ⟨f, hχ, hf⟩ := exists_newform_of_residual_coefficients (N := curveAlgorithmicConductor E)
    E.val.LFunction S ((h E).mono (by
      rintro ℓ ⟨f, hχ, hℓ, I, hI, hℓI, hf⟩
      exact ⟨f, hχ, hℓ, I, hI, hℓI, fun p hp => hf p hp.1 hp.2⟩))
  refine ⟨inferInstanceAs (NeZero (curveAlgorithmicConductor E)), f, hχ, ?_⟩
  exact newform_coeff_eq_of_prime_support E f hχ
    (allPrimeCoefficientMatching E f hχ (fun p hp hs => hf p ⟨hp, hs⟩)) (fun _ _ => Iff.rfl)

end AbcLFunctions
