import AbcLFunctions.ActualResidueAssembly
import AbcLFunctions.AdjointEulerResidue
import AbcLFunctions.WatkinsQualitative

/-! Identify the actual classwise residue axis through the full adjoint Euler product. -/

open Filter Set
open scoped BigOperators ComplexConjugate Topology

namespace AbcLFunctions

noncomputable section

/-- The inverse local Euler factor, with the specified list of inverse roots. -/
def adjointEulerDeletion (root : ℕ → List ℂ) (p : ℕ) (u : ℂ) : ℂ :=
  ((root p).map fun z => 1 - z * (p : ℂ) ^ (-u)).prod

private theorem adjointEulerFactor_mul_deletion (root : ℕ → List ℂ) {p : ℕ}
    (hp : p.Prime) {u : ℂ} (hu : 0 < u.re) (hnorm : ∀ z ∈ root p, ‖z‖ ≤ 1) :
    symmetricSquareEulerFactor root p u * adjointEulerDeletion root p u = 1 := by
  have hpow : ‖(p : ℂ) ^ (-u)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (neg_lt_zero.mpr hu)
  have hne (z : ℂ) (hz : z ∈ root p) : 1 - z * (p : ℂ) ^ (-u) ≠ 0 := by
    have hlt : ‖z * (p : ℂ) ^ (-u)‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hnorm z hz)).trans_lt hpow
    intro h
    rw [← sub_eq_zero.mp h, norm_one] at hlt
    exact (lt_irrefl (1 : ℝ)) hlt
  unfold symmetricSquareEulerFactor adjointEulerDeletion
  generalize he : root p = l
  rw [he] at hne
  clear he hnorm
  induction l with
  | nil => simp
  | cons z l ih =>
    have h := ih (fun a ha => hne a (List.mem_cons_of_mem _ ha))
    have hz := hne z (List.mem_cons_self ..)
    simp only [List.map_cons, List.prod_cons]
    rw [mul_mul_mul_comm, inv_mul_cancel₀ hz, h, mul_one]

/-- Delete precisely the primes over twice the conductor from an absolutely
convergent Euler product. The argument works for any finite list of roots. -/
theorem adjoint_delete_finite_eulerFactors (root : ℕ → List ℂ) (hn : ∀ p, p.Prime → ∀ z ∈ root p, ‖z‖ ≤ 1)
    {v : ℂ}
    {N : ℕ} (hN : 0 < N) {u : ℂ} (hu : 1 < u.re)
    (hfull : HasProd (fun p : Nat.Primes => symmetricSquareEulerFactor root p u) v) :
    v * (∏ p ∈ (2 * N).primeFactors, adjointEulerDeletion root p u) =
      ∏' p : Nat.Primes, if (p : ℕ).Coprime (2 * N) then symmetricSquareEulerFactor root p u else 1 := by
  classical
  let S := (2 * N).primeFactors
  let T : Finset Nat.Primes := S.subtype Nat.Prime
  let d (p : Nat.Primes) := if p ∈ T then adjointEulerDeletion root p u else 1
  have hd : HasProd d (∏ p ∈ T, d p) :=
    hasProd_prod_of_ne_finset_one (fun p hp => ite_eq_right hp)
  have hdEq : (∏ p ∈ T, d p) = ∏ p ∈ S, adjointEulerDeletion root p u := by
    calc
      _ = ∏ p ∈ T, adjointEulerDeletion root p u := Finset.prod_congr rfl (fun p hp => ite_eq_left hp)
      _ = _ := Finset.prod_subtype_of_mem (fun p => adjointEulerDeletion root p u)
        (fun p hp => Nat.prime_of_mem_primeFactors hp)
  rw [hdEq] at hd
  have hprod := hfull.mul hd
  have hpoint (p : Nat.Primes) : symmetricSquareEulerFactor root p u * d p =
      if (p : ℕ).Coprime (2 * N) then symmetricSquareEulerFactor root p u else 1 := by
    have hmem : p ∈ T ↔ (p : ℕ) ∣ 2 * N := by
      have hsub : (p : Subtype Nat.Prime) ∈ S.subtype Nat.Prime ↔ (p : ℕ) ∈ S :=
        Finset.mem_subtype
      exact hsub.trans (by
        simp [S, Nat.mem_primeFactors, p.property, Nat.ne_of_gt (Nat.mul_pos (by decide : 0 < 2) hN)])
    simp only [d]
    by_cases hp : (p : ℕ).Coprime (2 * N)
    · have hnot : p ∉ T := fun h => (p.property.coprime_iff_not_dvd.mp hp) (hmem.mp h)
      rw [ite_eq_right hnot, mul_one, ite_eq_left hp]
    · have hyes : p ∈ T := hmem.mpr (of_not_not (fun h => hp (p.property.coprime_iff_not_dvd.mpr h)))
      rw [ite_eq_left hyes, ite_eq_right hp]
      exact adjointEulerFactor_mul_deletion root p.property (zero_lt_one.trans hu) (hn p p.property)
  have hfun : (fun p : Nat.Primes => symmetricSquareEulerFactor root p u * d p) =
      fun p : Nat.Primes => if (p : ℕ).Coprime (2 * N) then symmetricSquareEulerFactor root p u else 1 :=
    funext hpoint
  change HasProd (fun p : Nat.Primes => symmetricSquareEulerFactor root p u * d p)
    (v * ∏ p ∈ S, adjointEulerDeletion root p u) at hprod
  rw [hfun] at hprod
  exact hprod.tprod_eq.symm

private theorem differentiable_adjointEulerDeletion (root : ℕ → List ℂ) {p : ℕ} (hp : p.Prime) :
    Differentiable ℂ (fun s : ℂ => adjointEulerDeletion root p (2 * s)) := by
  unfold adjointEulerDeletion
  have hp₀ : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hd (z : ℂ) : Differentiable ℂ (fun s : ℂ => 1 - z * (p : ℂ) ^ (-(2 * s))) := by
    have hpow := (show Differentiable ℂ (fun s : ℂ => -(2 * s)) by fun_prop).const_cpow (Or.inl hp₀)
    exact (differentiable_const (c := (1 : ℂ))).sub (hpow.const_mul z)
  induction root p with
  | nil => simpa only [List.map_nil, List.prod_nil] using differentiable_const (c := (1 : ℂ))
  | cons z l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (hd z).mul ih

/-- The axis built from the full adjoint continuation and its specified finite
Euler deletions is entire. -/
theorem differentiable_symmetricSquareResidueAxis_of_entire (L : ℂ → ℂ) (hL : Differentiable ℂ L)
    (root : ℕ → List ℂ) (N : ℕ) :
    Differentiable ℂ (symmetricSquareResidueAxis N L root) := by
  unfold symmetricSquareResidueAxis
  refine (hL.comp (by fun_prop : Differentiable ℂ (fun s : ℂ => 2 * s))).mul ?_
  apply Differentiable.fun_finsetProd
  intro p hp
  exact (differentiable_adjointEulerDeletion root (Nat.prime_of_mem_primeFactors hp)).const_mul _

theorem differentiable_symmetricSquareResidueAxis {Q V : ℝ} (D : AdjointLData Q V) (N : ℕ) :
    Differentiable ℂ (symmetricSquareResidueAxis N D.L D.root) :=
  differentiable_symmetricSquareResidueAxis_of_entire D.L D.entire D.root N

/-- On the Dirichlet half-plane, the analytic axis is the coefficient sum
already identified by the row calculation. The constant is the residue of
the incomplete zeta factor, evaluated at its pole. -/
theorem adjoint_axis_eq_actual_series_of_hasProd {I : CurveInvariants} (E : RationalCurve)
    (L : ℂ → ℂ) (root : ℕ → List ℂ) (hn : ∀ p, p.Prime → ∀ z ∈ root p, ‖z‖ ≤ 1)
    (hroot : ∀ p, p.Prime → p.Coprime (2 * I.conductor E) →
      root p = [1, I.dirichletInputs.alpha E p ^ 2, I.dirichletInputs.beta E p ^ 2])
    {s : ℂ} (hs : 16 ≤ s.re)
    (hprodL : HasProd (fun p : Nat.Primes => symmetricSquareEulerFactor root p (2*s)) (L (2*s))) :
    symmetricSquareResidueAxis (I.conductor E) L root s =
      (∏ p ∈ (2 * I.conductor E).primeFactors, (1 - (p : ℂ)⁻¹)) *
        DirichletSide.symmetricSquareAxisSeries (I.dirichletInputs.alpha E) (I.dirichletInputs.beta E)
          (residueClassModulus I E) s := by
  classical
  let N := I.conductor E
  let P := I.dirichletInputs
  let m := residueClassModulus I E
  have hSat (p : ℕ) (hp : p.Prime) (hm : p.Coprime m) :
      P.alpha E p * P.beta E p = 1 ∧ ‖P.alpha E p‖ = 1 ∧ ‖P.beta E p‖ = 1 := by
    have h := (DirichletSide.coprime_residueClassModulus_iff E p).mp hm
    exact ⟨P.satake_product E p hp h, P.satake_norm E p hp h⟩
  have hseries := DirichletSide.symmetricSquareAxisSeries_eq_eulerProduct (P.alpha E) (P.beta E) m
    (s := s) (by linarith) hSat (DirichletSide.summable_norm_symmetricSquareAxisSummand _ _ hSat hs)
  have hu : 1 < (2 * s).re := by norm_num [Complex.mul_re]; linarith
  have hdel := adjoint_delete_finite_eulerFactors root hn (I.conductor_pos E) hu hprodL
  simp_rw [show ∀ p : ℕ, p.Coprime m ↔ p.Coprime (2 * N) from DirichletSide.coprime_residueClassModulus_iff E] at hseries
  have hp (p : Nat.Primes) (hcp : (p : ℕ).Coprime (2 * N)) :
      symmetricSquareEulerFactor root p (2 * s) =
        (symmetricSquareDenominator (P.alpha E p) (P.beta E p) ((p : ℂ) ^ (-(2 * s))))⁻¹ := by
    unfold symmetricSquareEulerFactor symmetricSquareDenominator
    rw [hroot p p.property hcp]
    simp only [P, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_mul, mul_inv_rev]
    ac_rfl
  have hprod : (∏' p : Nat.Primes, if (p : ℕ).Coprime (2 * N) then symmetricSquareEulerFactor root p (2 * s) else 1) =
      DirichletSide.symmetricSquareAxisSeries (P.alpha E) (P.beta E) m s := by
    rw [hseries]
    apply tprod_congr
    intro p
    by_cases h : (p : ℕ).Coprime (2 * N)
    · simp only [ite_eq_left h, hp p h]
    · simp only [ite_eq_right h]
  rw [hprod] at hdel
  unfold symmetricSquareResidueAxis
  rw [Finset.prod_mul_distrib, ← hdel]
  change L (2 * s) * _ = _ * (L (2 * s) * (∏ p ∈ (2 * N).primeFactors, adjointEulerDeletion root p (2 * s)))
  simp only [adjointEulerDeletion, N]
  ac_rfl

theorem adjoint_axis_eq_actual_series {I : CurveInvariants} (E : RationalCurve)
    {Q V : ℝ} (D : AdjointLData Q V)
    (hroot : ∀ p, p.Prime → p.Coprime (2 * I.conductor E) →
      D.root p = [1, I.dirichletInputs.alpha E p ^ 2, I.dirichletInputs.beta E p ^ 2])
    {s : ℂ} (hs : 16 ≤ s.re) :
    symmetricSquareResidueAxis (I.conductor E) D.L D.root s =
      (∏ p ∈ (2 * I.conductor E).primeFactors, (1 - (p : ℂ)⁻¹)) *
        DirichletSide.symmetricSquareAxisSeries (I.dirichletInputs.alpha E) (I.dirichletInputs.beta E)
          (residueClassModulus I E) s := by
  apply adjoint_axis_eq_actual_series_of_hasProd E D.L D.root D.local_root_norm hroot hs
  exact D.eulerProduct _ (by norm_num [Complex.mul_re]; linarith)

private theorem adjointRoots_conjugation {Q V : ℝ} (D : AdjointLData Q V) {p : ℕ} (hp : p.Prime) :
    ((D.root p).map conj).Perm (D.root p) := by
  rcases D.local_root_cases p hp with he | ⟨a, _, he⟩ | ⟨α, β, hab, hα, he⟩
  · simp [he]
  · simp [he]
  · have hprod : α * conj α = 1 := by rw [Complex.mul_conj', hα]; norm_num
    have hα₀ : α ≠ 0 := fun h => by simp [h] at hab
    have hβ : conj α = β := mul_left_cancel₀ hα₀ (hprod.trans hab.symm)
    have hα' : conj β = α := by rw [← hβ, Complex.conj_conj]
    rw [he]
    simp only [List.map_cons, List.map_nil, map_one, map_pow, hβ, hα']
    exact List.Perm.cons _ (List.Perm.swap _ _ _)

/-- The real central residue is determined by the analytic adjoint value and
the inverse roots at the omitted primes. -/
def adjointCentralResidue (N : ℕ) {Q V : ℝ} (D : AdjointLData Q V) : ℝ :=
  V * ∏ p ∈ (2 * N).primeFactors, (1 - (p : ℝ)⁻¹) * adjointInverseFactor p (D.root p)

theorem adjoint_axis_center (N : ℕ) {Q V : ℝ} (D : AdjointLData Q V) :
    symmetricSquareResidueAxis N D.L D.root (1 / 2) = (adjointCentralResidue N D : ℂ) :=
  symmetricSquareResidueAxis_center N D.L D.root V D.centralValue
    (fun _ hp => adjointRoots_conjugation D (Nat.prime_of_mem_primeFactors hp))
    (fun p hp => D.local_root_norm p (Nat.prime_of_mem_primeFactors hp))

/-- Assemble the actual sector residue with the canonical real adjoint residue.
The axis function and its right-hand identity come from the full adjoint Euler product. -/
def CentralResidueClassData.ofAdjointSectors {I : CurveInvariants} (D : DoubleDirichlet I)
    (E : RationalCurve) (hN : curveAlgorithmicConductor E ∣ 2 * I.conductor E)
    (Z : CurveResidueSector I E → ℂ → ℂ → ℂ)
    (hreg : ∀ C, ∃ H : ℂ × ℂ → ℂ, Differentiable ℂ H ∧ ∀ z, LocalFactors.polarFactor z ≠ 0 →
      H z = LocalFactors.polarFactor z * Z C z.1 z.2) {B : ℝ}
    (hcols : ∀ C (s w : ℂ), B < s.re → B < w.re →
      Z C s w = ellipticColumnSum I.dirichletInputs E (ellipticColumnSectorWeight E C) (s,w))
    {Q V : ℝ} (A : AdjointLData Q V)
    (hroot : ∀ p, p.Prime → p.Coprime (2 * I.conductor E) →
      A.root p = [1, I.dirichletInputs.alpha E p ^ 2, I.dirichletInputs.beta E p ^ 2])
    (b : CurveResidueSector I E → ℂ → ℂ)
    (hb : ∀ C, ContinuousAt (b C) (1 / 2 : ℂ))
    (e : ℤˣ → ℝ) (χ : CurveResidueClasses I E → ℕ → ℝ)
    (he : ∀ C, b C (1 / 2) =
      (rootNumberByClass ((2 * I.conductor E).primeFactors)
        (integerUnitSquareClass (residueClassModulus I E))
        (modFourSquareClassChar (four_dvd_residueClassModulus I E)) e
        (residueTwistConductor I E) χ C : ℂ))
    (hfe : ∀ C (z : ℂ × ℂ), 0 < z.1.re → z.1.re < 1 → LocalFactors.polarFactor z ≠ 0 →
      Z C z.1 z.2 = b C z.1 * Z C (LocalFactors.reflectA z).1 (LocalFactors.reflectA z).2) :
    CentralResidueClassData D E (adjointCentralResidue (I.conductor E) A : ℂ) := by
  rw [← adjoint_axis_center (I.conductor E) A]
  exact CentralResidueClassData.ofActualSectors D E hN Z hreg (B := max B 16)
    (fun C s w hs hw => hcols C s w ((le_max_left _ _).trans_lt hs) ((le_max_left _ _).trans_lt hw))
    (symmetricSquareResidueAxis (I.conductor E) A.L A.root)
    (differentiable_symmetricSquareResidueAxis A (I.conductor E)).differentiableOn
    (fun s hs => adjoint_axis_eq_actual_series E A hroot ((le_max_right _ _).trans hs.le)) b hb e χ he hfe

end

end AbcLFunctions
