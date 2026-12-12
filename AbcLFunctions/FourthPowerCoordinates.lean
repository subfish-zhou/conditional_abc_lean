import AbcLFunctions.FourthPowerConductor

namespace AbcLFunctions
open Polynomial Matrix
noncomputable section
variable {K : Type*} [Field K]

private def squareCoefficients (h₂ : (2:K) ≠ 0) : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) where
  toFun v := ![v 2, 2*v 1, v 0]
  invFun w := ![w 2, w 1 / 2, w 0]
  left_inv v := by funext i; fin_cases i <;> simp [h₂]
  right_inv w := by funext i; fin_cases i <;> simp; field_simp [h₂]
  map_add' v w := by funext i; fin_cases i <;> simp [mul_add]
  map_smul' c v := by funext i; fin_cases i <;> simp [mul_left_comm]

private def squareChart (h₂ : (2:K) ≠ 0) : (Fin 3 → K) ≃ₗ[K] degreeLT K 3 :=
  (squareCoefficients h₂).trans (degreeLTEquiv K 3).symm

private theorem squareChart_explicit (h₂ : (2:K) ≠ 0) (v : Fin 3 → K) :
    (squareChart h₂ v : K[X]) = C (v 2) + C (2*v 1)*X + C (v 0)*X^2 := by
  change (∑ i : Fin 3, monomial (i:ℕ) ((squareCoefficients h₂ v) i)) = _
  simp [Fin.sum_univ_three, squareCoefficients, ← C_mul_X_pow_eq_monomial]

private theorem squareChart_homogenize (h₂ : (2:K) ≠ 0) (v : Fin 3 → K) :
    (squareChart h₂ v : K[X]).homogenize 2 =
      MvPolynomial.C (v 2) * MvPolynomial.X 1^2 +
      MvPolynomial.C (2*v 1) * (MvPolynomial.X 0 * MvPolynomial.X 1) +
      MvPolynomial.C (v 0) * MvPolynomial.X 0^2 := by
  rw [squareChart_explicit]
  simp only [homogenize_add, homogenize_C_mul, homogenize_C, homogenize_X (by decide : (2:ℕ) ≠ 0),
    homogenize_X_pow (by decide : (2:ℕ) ≤ 2), Nat.sub_self, show (2:ℕ)-1=1 by decide,
    pow_zero, mul_one, pow_one]

private theorem squareChart_intertwines (h₂ : (2:K) ≠ 0) (M : Matrix (Fin 2) (Fin 2) K)
    (v : Fin 3 → K) :
    binaryFormSubstitution M ((squareChart h₂ v : K[X]).homogenize 2) =
      (squareChart h₂ ((binarySymmetricSquare M) *ᵥ v) : K[X]).homogenize 2 := by
  simp [squareChart_homogenize, binaryFormSubstitution, binarySymmetricSquare,
    dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
  rw [show MvPolynomial.C (2:K) = (2 : MvPolynomial (Fin 2) K) from map_ofNat _ _]
  ring

private theorem squareChart_homogenize_injective (h₂ : (2:K) ≠ 0) :
    Function.Injective (fun v => (squareChart h₂ v : K[X]).homogenize 2) := by
  intro u v huv
  have hle (w : Fin 3 → K) : (squareChart h₂ w : K[X]).natDegree ≤ 2 := by
    by_cases hw : (squareChart h₂ w : K[X]) = 0
    · simp [hw]
    exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hw).mpr (mem_degreeLT.mp (squareChart h₂ w).property))
  have he := congrArg (MvPolynomial.aeval ![(X : K[X]),1]) huv
  rw [aeval_homogenize_X_one _ (hle u),aeval_homogenize_X_one _ (hle v)] at he
  exact (squareChart h₂).injective (Subtype.ext he)

/-- In characteristic different from two the quadratic polynomial coordinates
intertwine the same arbitrary inertia action as the matrix Sym² model. -/
def fixedSquareChartEquiv {G : Type*} [Group G] (ρ : G →* Matrix (Fin 2) (Fin 2) K)
    (I : Subgroup G) (h₂ : (2:K) ≠ 0) :
    Representation.invariants ((binarySymmetricSquareRepresentation ρ).comp I.subtype) ≃ₗ[K]
      fixedBinaryForms ρ I 2 := by
  let W := Representation.invariants ((binarySymmetricSquareRepresentation ρ).comp I.subtype)
  let e := squareChart h₂
  have hmem (v : Fin 3 → K) : v ∈ W ↔ (e v : K[X]) ∈ fixedBinaryForms ρ I 2 := by
    constructor
    · intro hv
      refine ⟨(e v).property, fun g hg => ?_⟩
      have h := (Representation.mem_invariants _ v).mp hv (⟨g,hg⟩ : I)
      change binarySymmetricSquare (ρ g) *ᵥ v = v at h
      rw [squareChart_intertwines, h]
    · intro hv
      apply (Representation.mem_invariants _ v).mpr
      intro g
      change binarySymmetricSquare (ρ g.val) *ᵥ v = v
      apply squareChart_homogenize_injective h₂
      exact (squareChart_intertwines h₂ (ρ g.val) v).symm.trans (hv.2 g.val g.property)
  let f := ((degreeLT K 3).subtype.comp (e.toLinearMap.comp W.subtype)).codRestrict
    (fixedBinaryForms ρ I 2) (fun v => (hmem v).mp v.property)
  apply LinearEquiv.ofBijective f
  constructor
  · intro x y hxy
    exact Subtype.ext (e.injective (Subtype.ext (congrArg (fun t : fixedBinaryForms ρ I 2 => (t : K[X])) hxy)))
  · intro p
    let P : degreeLT K 3 := ⟨p.val,p.property.1⟩
    have he : e (e.symm P) = P := e.apply_symm_apply _
    have hv := (hmem (e.symm P)).mpr (by rw [he]; exact p.property)
    exact ⟨⟨_,hv⟩,Subtype.ext (congrArg (fun t : degreeLT K 3 => (t:K[X])) he)⟩

theorem AdjointLocalArtinAction.squareExponent_eq_adjointExponent (A : AdjointLocalArtinAction)
    (h₂ : letI := A.coefficientField; (2 : A.coefficients) ≠ 0) :
    A.symmetricPowerExponent 2 = A.adjointExponent := by
  let := A.coefficientField
  let := A.groupInstance
  unfold symmetricPowerExponent adjointExponent weightedArtinDefect
  apply Finset.sum_congr rfl
  intro i _
  rw [inertiaDefect, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    (fixedSquareChartEquiv A.action (A.ramification i) h₂).finrank_eq]

/-- Reuse the local exponents already identified for the adjoint conductor. -/
def WatkinsFourthPowerEulerInputs.ofAdjointArtinConductors {Q Q₄ : ℕ} {V : ℝ}
    {D : AdjointLData (Q : ℝ) V} (H : WatkinsFourthPowerEulerInputs D)
    (hQ : Q ≠ 0) (hconductor : H.conductor = Q₄)
    (A : Nat.Primes → AdjointLocalArtinAction)
    (hchar : ∀ p, letI := (A p).coefficientField; (2 : (A p).coefficients) ≠ 0)
    (h₂ : ∀ p : Nat.Primes, (Q.factorization p : ℝ) = (A p).adjointExponent)
    (h₄ : ∀ p : Nat.Primes, (Q₄.factorization p : ℝ) = (A p).symmetricPowerExponent 4) :
    WatkinsFourthPowerEulerData D :=
  H.ofLocalArtinConductors hQ hconductor A
    (fun p => (h₂ p).trans ((A p).squareExponent_eq_adjointExponent (hchar p)).symm) h₄

end
end AbcLFunctions
