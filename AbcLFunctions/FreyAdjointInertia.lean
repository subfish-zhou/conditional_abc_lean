import AbcLFunctions.FreySmallAdjoint

/-! The support of the symmetric-square conductor at primes of elliptic exponent one. -/

namespace AbcLFunctions
open Matrix
noncomputable section

variable {K G : Type*} [Field K] [Group G]

private theorem inertiaDefect_eq_zero_iff_trivial {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (ρ : Representation K G V) (H : Subgroup G) :
    inertiaDefect ρ H = 0 ↔ ∀ g : H, ∀ v : V, ρ g v = v := by
  let W := Representation.invariants (ρ.comp H.subtype)
  change Module.finrank K V - Module.finrank K W = 0 ↔ _
  constructor
  · intro he g v
    have htop : W = ⊤ := Submodule.eq_top_of_finrank_eq
      (le_antisymm (Submodule.finrank_le W) (Nat.sub_eq_zero_iff_le.mp he))
    have hv : v ∈ W := htop.symm ▸ Submodule.mem_top
    exact (Representation.mem_invariants _ v).mp hv g
  · intro h
    have htop : W = ⊤ := top_unique fun v _ => (Representation.mem_invariants _ v).mpr
      fun g => h g v
    rw [htop, finrank_top, Nat.sub_self]

/-- A two-dimensional inertia action with a one-dimensional fixed space has a
nontrivial symmetric square. This uses only that the kernel of the symmetric
square consists of the two scalar signs. -/
theorem binarySymmetricSquare_inertiaDefect_pos_of_one
    (ρ : G →* Matrix (Fin 2) (Fin 2) K) (H : Subgroup G)
    (h : inertiaDefect (binaryRepresentation ρ) H = 1) :
    0 < inertiaDefect (binarySymmetricSquareRepresentation ρ) H := by
  by_contra! hzero
  have hsym := (inertiaDefect_eq_zero_iff_trivial _ _).mp (Nat.eq_zero_of_le_zero hzero)
  let W := Representation.invariants ((binaryRepresentation ρ).comp H.subtype)
  have hdim : Module.finrank K W = 1 := by
    change Module.finrank K (Fin 2 → K) - Module.finrank K W = 1 at h
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    omega
  have hW : W ≠ ⊥ := fun he => (by decide : (0:ℕ) ≠ 1)
    ((Submodule.finrank_eq_zero.mpr he).symm.trans hdim)
  obtain ⟨v,hv,hv₀⟩ := W.ne_bot_iff.mp hW
  have htriv : inertiaDefect (binaryRepresentation ρ) H = 0 := by
    apply (inertiaDefect_eq_zero_iff_trivial _ _).mpr
    intro g x
    have he : binarySymmetricSquare (ρ g) = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_one]
      exact LinearMap.ext (hsym g)
    have hid : ρ g = 1 := by
      rcases (binarySymmetricSquare_eq_one_iff _).mp he with hi | hn
      · exact hi
      · by_contra hne
        have hfix := (Representation.mem_invariants _ v).mp hv g
        change ρ g *ᵥ v = v at hfix
        rw [hn, Matrix.neg_mulVec, Matrix.one_mulVec] at hfix
        have htwo : (2 : K) ≠ 0 := by
          intro h₂
          have hsign : (-1 : K) = 1 := by linear_combination -h₂
          apply hne
          rw [hn]
          ext i j
          by_cases hij : i = j <;> simp [Matrix.one_apply, hij, hsign]
        apply hv₀
        funext i
        have hi := congrFun hfix i
        change -(v i) = v i at hi
        exact (mul_eq_zero.mp (show 2 * v i = 0 by linear_combination -hi)).resolve_left htwo
    change ρ g *ᵥ x = x
    rw [hid, Matrix.one_mulVec]
  omega

/-- The initial lower ramification group is full inertia, has weight one,
and contains every other group in the Artin sum. -/
def AdjointLocalArtinAction.HasFullInertiaLayer (A : AdjointLocalArtinAction) : Prop :=
  letI := A.groupInstance
  ∃ i ∈ A.layers, A.weight i = 1 ∧ ∀ j ∈ A.layers, A.ramification j ≤ A.ramification i

theorem AdjointLocalArtinAction.one_le_adjointExponent_of_elliptic_one
    (A : AdjointLocalArtinAction) (hl : A.HasFullInertiaLayer)
    (he : A.ellipticExponent = 1) : 1 ≤ A.adjointExponent := by
  let := A.coefficientField
  let := A.groupInstance
  obtain ⟨i,hi,hw,hsub⟩ := hl
  have bound {V : Type} [AddCommGroup V] [Module A.coefficients V]
      (ρ : Representation A.coefficients A.group V) :
      (inertiaDefect ρ (A.ramification i) : ℝ) ≤
        weightedArtinDefect ρ A.layers A.ramification A.weight := by
    unfold weightedArtinDefect
    simpa only [hw,one_mul] using Finset.single_le_sum
      (f := fun j => A.weight j * (inertiaDefect ρ (A.ramification j) : ℝ))
      (fun j hj => mul_nonneg (A.weight_nonneg j hj) (Nat.cast_nonneg _)) hi
  let ρ := binaryRepresentation A.action
  have hle := bound ρ
  change _ ≤ A.ellipticExponent at hle
  rw [he] at hle
  have hpos : inertiaDefect ρ (A.ramification i) ≠ 0 := by
    intro hz
    have htriv := (inertiaDefect_eq_zero_iff_trivial _ _).mp hz
    have hall (j) (hj : j ∈ A.layers) : inertiaDefect ρ (A.ramification j) = 0 :=
      (inertiaDefect_eq_zero_iff_trivial _ _).mpr fun g => htriv ⟨g,hsub j hj g.property⟩
    have hsum : A.ellipticExponent = 0 := Finset.sum_eq_zero fun j hj => by
      change A.weight j * (inertiaDefect ρ (A.ramification j) : ℝ) = 0
      rw [hall j hj, Nat.cast_zero, mul_zero]
    linarith
  have hd : inertiaDefect ρ (A.ramification i) = 1 := by
    have hn : inertiaDefect ρ (A.ramification i) ≤ 1 := by exact_mod_cast hle
    omega
  have hs := binarySymmetricSquare_inertiaDefect_pos_of_one A.action _ hd
  exact (show (1:ℝ) ≤ (inertiaDefect (binarySymmetricSquareRepresentation A.action)
      (A.ramification i) : ℝ) by exact_mod_cast hs).trans (bound _)

/-- At odd primes the Frey conductor is squarefree. Its entire odd part
therefore occurs in the symmetric-square conductor. -/
theorem frey_conductor_dvd_two_pow_mul_adjoint (t : AbcTriple)
    (A : CurveArtinConductors (freyCurve t))
    (hI : ∀ p : Nat.Primes, p.val ≠ 2 → p.val ∣ t.a*t.b*t.c →
      (A.localAction p).HasFullInertiaLayer) :
    curveAlgorithmicConductor (freyCurve t) ∣ 2^12*A.conductor := by
  apply (Nat.factorization_prime_le_iff_dvd (curveAlgorithmicConductor_ne_zero _)
    (mul_ne_zero (by decide) A.conductor_ne_zero)).mp
  intro p hp
  rw [Nat.factorization_mul (by decide : (2:ℕ)^12 ≠ 0) A.conductor_ne_zero, Finsupp.add_apply]
  by_cases hp₂ : p = 2
  · subst p
    rw [Nat.factorization_pow_self Nat.prime_two,curveAlgorithmicConductor_factorization _ Nat.prime_two]
    have h := freyTwist_ogg_at_two_le t (d := 1) (by decide) (by simp)
    rw [freyTwist_one] at h
    omega
  · rw [freyCurve_algorithmicConductor_factorization_odd t hp hp₂]
    split_ifs with hd
    · let v : Nat.Primes := ⟨p,hp⟩
      have he : (A.localAction v).ellipticExponent = 1 := by
        rw [← A.elliptic_eq v]
        change ((curveAlgorithmicConductor (freyCurve t)).factorization p : ℝ) = 1
        rw [freyCurve_algorithmicConductor_factorization_odd t hp hp₂, ite_eq_left hd, Nat.cast_one]
      have h := (A.localAction v).one_le_adjointExponent_of_elliptic_one (hI v hp₂ hd) he
      rw [← A.exponent_eq v] at h
      have ha : 1 ≤ A.exponent p := by exact_mod_cast h
      rw [A.conductor_factorization]
      change 1 ≤ _ + A.exponent p
      omega
    · simp

/-- The small-conductor branch only requires the defining full-inertia
layer of the Artin sum; no identification of a Tate basis is needed. -/
theorem frey_residue_lower_small_adjoint_of_inertia (F : TateLevelFrickeForms) :
    ∃ c : ℝ, 0 < c ∧ ∀ (t : AbcTriple) (A : CurveArtinConductors (freyCurve t)),
      (∀ p : Nat.Primes, p.val ≠ 2 → p.val ∣ t.a*t.b*t.c →
        (A.localAction p).HasFullInertiaLayer) →
      A.conductor < 142 → c ≤ F.incompleteAdjointResidue (freyCurve t) := by
  obtain ⟨c,hc,h⟩ := F.residue_lower_bounded_by_sturm (2^12*141)
  refine ⟨c,hc,fun t A hI hQ => h _ ?_⟩
  exact (Nat.le_of_dvd (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero A.conductor_ne_zero))
    (frey_conductor_dvd_two_pow_mul_adjoint t A hI)).trans (Nat.mul_le_mul_left _ (by omega))

end
end AbcLFunctions
