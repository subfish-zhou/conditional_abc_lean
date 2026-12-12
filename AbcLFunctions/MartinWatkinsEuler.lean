import AbcLFunctions.KodairaTwistRepresentative
import AbcLFunctions.WatkinsNumericalMain

/-! Unitary inverse roots in the Martin–Watkins table for the symmetric square,
specialized to primes above three. Only factors omitted from the elliptic
double Dirichlet series need to be restored. -/

namespace AbcLFunctions
noncomputable section

private theorem exists_trace_root (E : RationalCurve) (p : Nat.Primes) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z * starRingEnd ℂ z = 1 ∧
      (Real.sqrt (p : ℕ) : ℂ) * (z + starRingEnd ℂ z) = (E.val.LFunction p : ℂ) := by
  obtain ⟨a, b, hab, ha, _, ht, rfl⟩ := satake_pair_of_hasse (Nat.cast_pos.mpr p.property.pos)
    (rationalLFunction_prime_sq_le_of_hasse finiteFieldHasseBound E p.property)
  exact ⟨a, ha, hab, by simpa only [Complex.ofReal_intCast] using ht⟩

/-- Rows of the unitary symmetric-square Euler table, including a good
quadratic-twist representative for scalar inertia. -/
inductive SymmetricSquareEulerRow where
  | trace (E : RationalCurve)
  | multiplicative
  | positive
  | negative
  | empty

def SymmetricSquareEulerRow.roots (p : Nat.Primes) : SymmetricSquareEulerRow → List ℂ
  | .trace E =>
    let z := (exists_trace_root E p).choose
    [1, z^2, (starRingEnd ℂ z)^2]
  | .multiplicative => [(p.val : ℂ)⁻¹]
  | .positive => [1]
  | .negative => [-1]
  | .empty => []

theorem SymmetricSquareEulerRow.trace_roots (E : RationalCurve) (p : Nat.Primes) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ (Real.sqrt (p : ℕ) : ℂ) * (z + starRingEnd ℂ z) =
      (E.val.LFunction p : ℂ) ∧ (.trace E : SymmetricSquareEulerRow).roots p =
        [1, z^2, (starRingEnd ℂ z)^2] :=
  ⟨_, (exists_trace_root E p).choose_spec.1, (exists_trace_root E p).choose_spec.2.2, rfl⟩

theorem SymmetricSquareEulerRow.bounds (r : SymmetricSquareEulerRow) (p : Nat.Primes) :
    (r.roots p).length ≤ 3 ∧ ∀ a ∈ r.roots p, ‖a‖ ≤ 1 := by
  cases r with
  | trace E =>
    obtain ⟨z, hz, _, h⟩ := trace_roots E p
    rw [h]
    simp [norm_pow, hz]
  | multiplicative =>
    have hp : 1 ≤ (p.val : ℝ) := by exact_mod_cast p.property.one_lt.le
    simpa [roots, norm_inv, Complex.norm_natCast] using inv_le_one_of_one_le₀ hp
  | positive | negative | empty => simp [roots]

/-- Martin–Watkins §3.2–3.3, at p ≥ 5. Cyclic inertia of order 3 or 6
has abelian decomposition group when p ≡ 1 mod 3, and order 4 uses mod 4.
In degree two the single unitary root in these cases is respectively 1 or −1. -/
def symmetricSquareRowAboveThree (E : RationalCurve) (p : Nat.Primes) : SymmetricSquareEulerRow :=
  match rationalKodairaSymbol E p with
  | .I 0 => .trace E
  | .IStar 0 => .trace (twistAt E (p.val : ℤ))
  | .I (_+1) | .IStar (_+1) => .multiplicative
  | .III | .IIIStar => if p.val % 4 = 1 then .positive else .negative
  | .II | .IV | .IIStar | .IVStar => if p.val % 3 = 1 then .positive else .negative

/-- Supply the tabulated omitted factors above three and leave the omitted
factors at two and three out of the product. -/
def adjointRootsAboveThree (E : RationalCurve) (p : ℕ) : List ℂ :=
  if hp : p.Prime then
    if 3 < p then (symmetricSquareRowAboveThree E ⟨p, hp⟩).roots ⟨p, hp⟩ else []
  else []

theorem adjointRootsAboveThree_bounds (E : RationalCurve) (p : ℕ) :
    (adjointRootsAboveThree E p).length ≤ 3 ∧ ∀ a ∈ adjointRootsAboveThree E p, ‖a‖ ≤ 1 := by
  by_cases hp : p.Prime
  · by_cases h : 3 < p
    · simpa [adjointRootsAboveThree, hp, h] using
        (symmetricSquareRowAboveThree E ⟨p,hp⟩).bounds ⟨p,hp⟩
    · simp [adjointRootsAboveThree, hp, h]
  · simp [adjointRootsAboveThree, hp]

/-- Actual Euler factor for the multiplicative row at the point used in Lemma 3.3. -/
theorem multiplicativeRow_eulerFactor_one (p : Nat.Primes) (roots : ℕ → List ℂ)
    (h : roots p = SymmetricSquareEulerRow.multiplicative.roots p) :
    symmetricSquareEulerFactor roots p 1 = (1 - (p.val : ℂ)⁻¹ ^ 2)⁻¹ := by
  simp [symmetricSquareEulerFactor, h, SymmetricSquareEulerRow.roots, Complex.cpow_neg_one, pow_two]

/-- The only numerical input in the large branch, with the small-prime
factors omitted. The constant in this version may be any positive constant. -/
def WatkinsLowerAboveThree (F : TateLevelFrickeForms) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ E : RationalCurve, 142 ≤ adjointConductorAboveThree E →
    a / Real.log ((curveAlgorithmicConductor E : ℝ)^2) ≤
      ‖F.restoredAdjointValue E (adjointRootsAboveThree E)‖

/-- Any eventual logarithmic lower bound suffices. Twisting at the I₀*
primes handles the whole complement of the large-conductor range. -/
theorem TateLevelFrickeForms.residue_lower_of_eventual_watkins_above_three
    (F : TateLevelFrickeForms) (B : ℕ) {a : ℝ} (ha : 0 < a)
    (hW : ∀ E : RationalCurve, B ≤ adjointConductorAboveThree E →
      a / Real.log ((curveAlgorithmicConductor E : ℝ)^2) ≤
        ‖F.restoredAdjointValue E (adjointRootsAboveThree E)‖)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ E : RationalCurve,
      c * (curveAlgorithmicConductor E : ℝ)^(-δ) ≤ F.incompleteAdjointResidue E := by
  let U := {E : RationalCurve // max 142 B ≤ adjointConductorAboveThree E}
  let N (i : U) := curveAlgorithmicConductor i.val
  have hlarge (i : U) := hW i.val ((le_max_right 142 B).trans i.property)
  have hN (i : U) : 142 ≤ (N i)^2 := ((le_max_left 142 B).trans i.property).trans
    (Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero _)) _)
      (adjointConductorAboveThree_dvd i.val))
  have hlog (i : U) : 0 < Real.log ((N i : ℝ)^2) :=
    Real.log_pos (by exact_mod_cast (show 1 < (N i)^2 from lt_of_lt_of_le (by decide : 1 < 142) (hN i)))
  let D : SymmetricSquareLocalData N (fun i => F.incompleteAdjointResidue i.val) :=
    { adjConductor := fun i => (N i)^2, adjConductor_le := fun _ => le_rfl
      adjValue := fun i => ‖F.restoredAdjointValue i.val (adjointRootsAboveThree i.val)‖
      adjValue_pos := fun i => (div_pos ha (hlog i)).trans_le (hlarge i)
      watkinsBound := ⟨a, ha, fun i _ => by simpa [N] using hlarge i⟩
      inverseRoots := fun i => adjointRootsAboveThree i.val
      local_degree := fun i p _ => (adjointRootsAboveThree_bounds i.val p).1
      local_unit := fun i p _ => (adjointRootsAboveThree_bounds i.val p).2
      residue_eq := fun i => F.incompleteAdjointResidue_eq_restored _ _
        (fun p _ => (adjointRootsAboveThree_bounds i.val p).2) }
  obtain ⟨c, hc, h⟩ := D.uniform_lower_of_small_bound
    ⟨1, zero_lt_one, fun i hi => False.elim ((Nat.not_lt.mpr (hN i)) hi)⟩
    (fun i => Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero i.val)) δ hδ
  obtain ⟨b, hb, hs⟩ := F.residue_lower_bounded_adjointAboveThree (max 142 B) hδ
  refine ⟨min c b, lt_min hc hb, fun E => ?_⟩
  by_cases hl : max 142 B ≤ adjointConductorAboveThree E
  · exact (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)).trans (h ⟨E,hl⟩)
  · exact (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)).trans
      (hs E (Nat.le_of_not_ge hl))

theorem TateLevelFrickeForms.residue_lower_of_watkins_above_three
    (F : TateLevelFrickeForms) (hW : WatkinsLowerAboveThree F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ E : RationalCurve,
      c * (curveAlgorithmicConductor E : ℝ)^(-δ) ≤ F.incompleteAdjointResidue E := by
  obtain ⟨a,ha,h⟩ := hW
  exact F.residue_lower_of_eventual_watkins_above_three 142 ha h hδ

theorem theorem3_1_of_watkins_above_three (F : TateLevelFrickeForms) (hW : WatkinsLowerAboveThree F)
    (hLin : Hypothesis12 F.paperDoubleDirichlet) :
    HasUniformTwistBounds curveAlgorithmicConductor (fun E d => F.bsdInvariants.centralValue (twistAt E d)) := by
  let M : FirstMomentInputs F.paperDoubleDirichlet := .ofFrickeForms F.bsdFrickeForms
    curveAlgorithmicConductor_dvd_leastIntegralDiscriminant F.incompleteAdjointResidue
    F.incompleteAdjointResidueClasses (F.paperSectors.centralFiniteOrder F.conductor_dvd_twice)
  have h := fun δ hδ => F.residue_lower_of_watkins_above_three hW (δ := δ) hδ
  have hN (E : RationalCurve) : F.bsdInvariants.conductor E = curveAlgorithmicConductor E := rfl
  simpa only [HasUniformTwistBounds, id_eq, hN, mul_zero, zero_add] using
    theorem3_1_for_family_with_loss_of_residue_lower M id h (θ := 0) hLin

theorem theorem1_3_of_watkins_above_three (F : TateLevelFrickeForms) (hW : WatkinsLowerAboveThree F)
    (hBSD : F.Hypothesis11) (hLin : Hypothesis12 F.paperDoubleDirichlet) : AbcConjecture := by
  apply theorem1_3_of_incompleteAdjoint_lower F _ hBSD hLin
  intro δ hδ
  obtain ⟨c, hc, h⟩ := F.residue_lower_of_watkins_above_three hW hδ
  exact ⟨c, hc, fun t _ => h (freyCurve t)⟩

end
end AbcLFunctions
