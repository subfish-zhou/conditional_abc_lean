import AbcLFunctions.PaperMain

/-! The central residue with all primes dividing 2N deleted. -/
namespace AbcLFunctions

open Filter Set
open scoped Topology ComplexConjugate ComplexOrder
noncomputable section

namespace TateLevelFrickeForms

private def omittedFactors (F : TateLevelFrickeForms) (E : RationalCurve) :
    AdjointRamifiedFactors F.bsdInvariants E where
  root := fun _ => []
  local_cases := fun _ _ _ => Or.inl rfl

/-- The right-half-plane continuation of the symmetric-square Euler product
appearing in the residue, with all factors at primes dividing 2N omitted. -/
def incompleteAdjoint (F : TateLevelFrickeForms) (E : RationalCurve) : ℂ → ℂ :=
  actualAdjointRight F.paperDoubleDirichlet F E (F.conductor_dvd_twice E)
    (fun _ => []) (F.omittedFactors E).bad_norm

theorem incompleteAdjoint_analytic (F : TateLevelFrickeForms) (E : RationalCurve) :
    AnalyticOnNhd ℂ (F.incompleteAdjoint E) {s : ℂ | 0 < s.re} :=
  (actualAdjointRight_spec F.paperDoubleDirichlet F E (F.conductor_dvd_twice E)
    (fun _ => []) (F.omittedFactors E).bad_norm).1

theorem incompleteAdjoint_hasProd (F : TateLevelFrickeForms) (E : RationalCurve) {s : ℂ}
    (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => symmetricSquareEulerFactor
      (actualAdjointRoots (I := F.bsdInvariants) E (fun _ => [])) p s) (F.incompleteAdjoint E s) := by
  let R := F.omittedFactors E
  obtain ⟨B,hB⟩ := (actualAdjointRight_spec F.paperDoubleDirichlet F E (F.conductor_dvd_twice E)
    (fun _ => []) R.bad_norm).2
  have h := symmetricSquareEulerProduct_eq_of_far_right _ R.degree_le R.root_norm
    (F.incompleteAdjoint E) (fun z (hz : 1 < z.re) => F.incompleteAdjoint_analytic E z (show 0 < z.re from zero_lt_one.trans hz)) hB s hs
  rw [h]
  exact (multipliable_symmetricSquareEulerFactor _ R.degree_le R.root_norm hs).hasProd

theorem incompleteAdjoint_real_at_one (F : TateLevelFrickeForms) (E : RationalCurve) :
    (F.incompleteAdjoint E 1).im = 0 := by
  let R := F.omittedFactors E
  apply adjointEulerProduct_real_at_one _ ((F.incompleteAdjoint_analytic E 1 (by norm_num)).continuousAt)
    _ R.degree_le R.root_norm _ (fun z hz => (F.incompleteAdjoint_hasProd E hz).tprod_eq.symm)
  intro p hp
  by_cases hc : p.Coprime (2 * F.bsdInvariants.conductor E)
  · let I := F.bsdInvariants
    have hab := I.dirichletInputs.satake_product E p hp hc
    have ha := (I.dirichletInputs.satake_norm E p hp hc).1
    let α := I.dirichletInputs.alpha E p
    let β := I.dirichletInputs.beta E p
    have hprod : α * conj α = 1 := by rw [Complex.mul_conj', ha]; norm_num
    have hn : α ≠ 0 := fun h => by simp [h] at hprod
    have he : conj α = β := mul_left_cancel₀ hn (hprod.trans hab.symm)
    have he' : conj β = α := by rw [← he, Complex.conj_conj]
    change ((actualAdjointRoots (I := I) E (fun _ => []) p).map conj).Perm (actualAdjointRoots (I := I) E (fun _ => []) p)
    rw [actualAdjointRoots_at_unomitted E _ hc]
    change ([1, α^2, β^2].map conj).Perm [1, α^2, β^2]
    simp only [List.map_cons, List.map_nil, map_one, map_pow, he, he']
    exact List.Perm.cons _ (List.Perm.swap _ _ _)
  · simp [actualAdjointRoots, R, omittedFactors, hc]

/-- The residue in (3.7), expressed using only the incomplete product. -/
def incompleteAdjointResidue (F : TateLevelFrickeForms) (E : RationalCurve) : ℝ :=
  (F.incompleteAdjoint E 1).re *
    ∏ p ∈ (2 * F.bsdInvariants.conductor E).primeFactors, (1 - (p : ℝ)⁻¹)

private theorem incompleteAxis_eq (F : TateLevelFrickeForms) (E : RationalCurve) (s : ℂ) :
    symmetricSquareResidueAxis (F.bsdInvariants.conductor E) (F.incompleteAdjoint E)
      (actualAdjointRoots (I := F.bsdInvariants) E (fun _ => [])) s =
      F.incompleteAdjoint E (2*s) *
        ∏ p ∈ (2 * F.bsdInvariants.conductor E).primeFactors, (1 - (p : ℂ)⁻¹) := by
  unfold symmetricSquareResidueAxis
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have h := Nat.mem_primeFactors.mp hp
  have hc := mt h.1.coprime_iff_not_dvd.mp (not_not_intro h.2.1)
  simp [actualAdjointRoots, hc]

/-- The classwise central residue on every rational curve follows from its
modular forms and the incomplete product alone. -/
def incompleteAdjointResidueClasses (F : TateLevelFrickeForms) (E : RationalCurve) :
    CentralResidueClassData F.paperDoubleDirichlet E (F.incompleteAdjointResidue E : ℂ) := by
  let I := F.bsdInvariants
  let R := F.omittedFactors E
  let T := LocalTwistClassData.ofCoprimeNormalizedFrickeTwist F F.coprimeNormalizedFrickeTwist
  let A := T.reflection curveAlgorithmicConductor_dvd_leastIntegralDiscriminant
    (fun E _ _ he => twistAt_algorithmicConductor_mul_sq_eq_of_sector_eq E (F.conductor_dvd_twice E) he) F.paperSectors
  let axis (s : ℂ) := F.incompleteAdjoint E (2*s) * ∏ p ∈ (2*I.conductor E).primeFactors, (1-(p:ℂ)⁻¹)
  have hcenter : axis (1/2) = (F.incompleteAdjointResidue E : ℂ) := by
    dsimp only [axis, incompleteAdjointResidue]
    rw [show (2:ℂ)*(1/2) = 1 by norm_num]
    push_cast
    rw [show ((F.incompleteAdjoint E 1).re : ℂ) = F.incompleteAdjoint E 1 from
      Complex.ext rfl (F.incompleteAdjoint_real_at_one E).symm]
  rw [← hcenter]
  let S := F.paperSectors
  let B := (S.right E).choose
  have hB := (S.right E).choose_spec
  refine CentralResidueClassData.ofActualSectors F.paperDoubleDirichlet E (F.conductor_dvd_twice E) (S.sector E)
    (fun C => ⟨S.cleared E C, S.entire E C, S.cleared_eq E C⟩) (B := max B 16)
    (fun C s w hs hw => hB C s w ((le_max_left _ _).trans_lt hs) ((le_max_left _ _).trans_lt hw))
    axis ?_ ?_ (A.factor E) (A.continuous E) (A.baseRootNumber E) (A.localCharacter E) (A.center E) (A.equation E)
  · intro s (hs : (1/4:ℝ) < s.re)
    have hpos : 0 < (2*s).re := by norm_num [Complex.mul_re]; linarith
    exact (((F.incompleteAdjoint_analytic E (2*s) hpos).differentiableAt.comp s
      (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => 2*z) s)).mul_const _).differentiableWithinAt
  · intro s hs
    have h16 := (le_max_right B 16).trans hs.le
    have hpos : 1 < (2*s).re := by norm_num [Complex.mul_re]; linarith
    rw [show axis s = _ from (F.incompleteAxis_eq E s).symm]
    exact adjoint_axis_eq_actual_series_of_hasProd E _ _ R.root_norm
      (fun p _ hc => actualAdjointRoots_at_unomitted E _ hc) h16 (F.incompleteAdjoint_hasProd E hpos)

/-- A full adjoint Euler product with the correct good factors gives the same
central residue as the incomplete product, independently of the omitted factors. -/
theorem incompleteAdjointResidue_eq (F : TateLevelFrickeForms) (E : RationalCurve)
    {Q V : ℝ} (D : AdjointLData Q V)
    (hroot : ∀ p, p.Prime → p.Coprime (2 * F.bsdInvariants.conductor E) →
      D.root p = [1,F.bsdInvariants.dirichletInputs.alpha E p ^ 2,F.bsdInvariants.dirichletInputs.beta E p ^ 2]) :
    F.incompleteAdjointResidue E = adjointCentralResidue (F.bsdInvariants.conductor E) D := by
  let T := LocalTwistClassData.ofCoprimeNormalizedFrickeTwist F F.coprimeNormalizedFrickeTwist
  let A := T.reflection curveAlgorithmicConductor_dvd_leastIntegralDiscriminant
    (fun E _ _ he => twistAt_algorithmicConductor_mul_sq_eq_of_sector_eq E (F.conductor_dvd_twice E) he) F.paperSectors
  let S := F.paperSectors
  have h := CentralResidueClassData.ofAdjointSectors F.paperDoubleDirichlet E (F.conductor_dvd_twice E) (S.sector E)
    (fun C => ⟨S.cleared E C, S.entire E C, S.cleared_eq E C⟩) (S.right E).choose_spec D hroot
    (A.factor E) (A.continuous E) (A.baseRootNumber E) (A.localCharacter E) (A.center E) (A.equation E)
  exact Complex.ofReal_injective (tendsto_nhds_unique (F.incompleteAdjointResidueClasses E).tendsto h.tendsto)

/-- Positivity from the unramified real Euler factors on the convergence
half-line persists as nonnegativity at its endpoint. -/
theorem incompleteAdjoint_nonneg_at_one (F : TateLevelFrickeForms) (E : RationalCurve) :
    0 ≤ (F.incompleteAdjoint E 1).re := by
  let R := F.omittedFactors E
  let roots := actualAdjointRoots (I := F.bsdInvariants) E R.root
  have hlocal (p : Nat.Primes) {x : ℝ} (hx : 1 < x) :
      0 ≤ symmetricSquareEulerFactor roots p (x:ℂ) := by
    let u := (p:ℝ)^(-x)
    have hu : u < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.property.one_lt) (by linarith)
    have hreal : (p:ℂ)^(-(x:ℂ)) = (u:ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (Nat.cast_nonneg _)]
    unfold symmetricSquareEulerFactor
    by_cases hc : (p:ℕ).Coprime (2*F.bsdInvariants.conductor E)
    · let I := F.bsdInvariants
      let α := I.dirichletInputs.alpha E p
      let β := I.dirichletInputs.beta E p
      have hab : α * β = 1 := I.dirichletInputs.satake_product E p p.property hc
      have ha : ‖α‖ = 1 := (I.dirichletInputs.satake_norm E p p.property hc).1
      have hprod : α * conj α = 1 := by rw [Complex.mul_conj', ha]; norm_num
      have hn : α ≠ 0 := fun h => by simp [h] at hprod
      have he : conj α = β := mul_left_cancel₀ hn (hprod.trans hab.symm)
      have he' : (1 - β^2 * (u:ℂ))⁻¹ = conj ((1 - α^2 * (u:ℂ))⁻¹) := by simp [he]
      change (0:ℂ) ≤ ((roots p).map _).prod
      have hr : roots p = [1,α^2,β^2] := actualAdjointRoots_at_unomitted E _ hc
      rw [hr, hreal]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_mul, he', Complex.mul_conj']
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
      exact Complex.zero_le_real.mpr (mul_nonneg (inv_nonneg.mpr (by linarith)) (sq_nonneg _))
    · simp [roots, actualAdjointRoots, hc, R, omittedFactors]
  have hx (x : ℝ) (h : 1 < x) : 0 ≤ (F.incompleteAdjoint E x).re :=
    (Complex.le_def.mp ((F.incompleteAdjoint_hasProd E (show 1 < (x:ℂ).re from h)).nonneg
      (fun p => hlocal p h))).1
  have hc : ContinuousAt (fun x : ℝ => (F.incompleteAdjoint E x).re) 1 :=
    Complex.continuous_re.continuousAt.comp
      (((F.incompleteAdjoint_analytic E ((1:ℝ):ℂ) (by norm_num)).continuousAt).comp Complex.continuous_ofReal.continuousAt)
  exact ge_of_tendsto (hc.continuousWithinAt (s := Ioi 1)) (eventually_mem_nhdsWithin.mono hx)

end TateLevelFrickeForms
end
end AbcLFunctions
