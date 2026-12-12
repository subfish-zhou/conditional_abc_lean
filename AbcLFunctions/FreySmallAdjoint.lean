import AbcLFunctions.SteinbergSymmetricPowers
import AbcLFunctions.SturmResidue

namespace AbcLFunctions
open Matrix
noncomputable section

/-- An adapted inertia basis at a multiplicative prime, exhibiting a
nontrivial transvection in the layer of weight one. -/
def AdjointLocalArtinAction.HasSteinbergLayer (A : AdjointLocalArtinAction) : Prop :=
  letI := A.coefficientField
  letI := A.groupInstance
  ∃ i ∈ A.layers, A.weight i = 1 ∧
    (∀ g ∈ A.ramification i, A.action g 0 1 = 0 ∧ A.action g 1 1 = 1) ∧
      ∃ g ∈ A.ramification i, ∃ u : A.coefficients, u ≠ 0 ∧ A.action g = !![1,0;u,1]

theorem AdjointLocalArtinAction.two_le_adjointExponent_of_steinberg
    (A : AdjointLocalArtinAction) (hchar : letI := A.coefficientField; CharZero A.coefficients)
    (h : A.HasSteinbergLayer) : 2 ≤ A.adjointExponent := by
  let := A.coefficientField
  let := A.groupInstance
  let := hchar
  obtain ⟨i,hi,hw,hline,htrans⟩ := h
  rw [← A.squareExponent_eq_adjointExponent (by norm_num), symmetricPowerExponent]
  have hf := symmetricPower_tameDefect_of_transvection A.action (A.ramification i) hline htrans 2
  have hs := Finset.single_le_sum (f := fun j => A.weight j *
    ((2+1 - Module.finrank A.coefficients (fixedBinaryForms A.action (A.ramification j) 2) : ℕ) : ℝ))
    (fun j hj => mul_nonneg (A.weight_nonneg j hj) (Nat.cast_nonneg _)) hi
  simpa only [hf,hw,one_mul,Nat.cast_ofNat] using hs

/-- The square of the Frey conductor divides the adjoint conductor up to
the absolute two-adic correction, assuming Steinberg layers at odd bad primes. -/
theorem frey_conductor_sq_dvd_two_pow_mul_adjoint (t : AbcTriple)
    (A : CurveArtinConductors (freyCurve t))
    (hs : ∀ p : Nat.Primes, p.val ≠ 2 → p.val ∣ t.a*t.b*t.c →
      (letI := (A.localAction p).coefficientField; CharZero (A.localAction p).coefficients) ∧
        (A.localAction p).HasSteinbergLayer) :
    curveAlgorithmicConductor (freyCurve t)^2 ∣ 2^24*A.conductor := by
  have hN := curveAlgorithmicConductor_ne_zero (freyCurve t)
  apply (Nat.factorization_prime_le_iff_dvd (pow_ne_zero 2 hN)
    (mul_ne_zero (by decide) A.conductor_ne_zero)).mp
  intro p hp
  rw [Nat.factorization_pow, Finsupp.smul_apply,smul_eq_mul,
    Nat.factorization_mul (by decide : (2:ℕ)^24 ≠ 0) A.conductor_ne_zero,Finsupp.add_apply]
  by_cases hp₂ : p = 2
  · subst p
    rw [Nat.factorization_pow_self Nat.prime_two,curveAlgorithmicConductor_factorization _ Nat.prime_two]
    have h := freyTwist_ogg_at_two_le t (d := 1) (by decide) (by simp)
    rw [freyTwist_one] at h
    omega
  · rw [freyCurve_algorithmicConductor_factorization_odd t hp hp₂]
    split_ifs with hd
    · let v : Nat.Primes := ⟨p,hp⟩
      obtain ⟨hchar,hlayer⟩ := hs v hp₂ hd
      have hh := (A.localAction v).two_le_adjointExponent_of_steinberg hchar hlayer
      rw [← A.exponent_eq v] at hh
      have h₂ : 2 ≤ A.exponent p := by exact_mod_cast hh
      rw [A.conductor_factorization]
      change 2*1 ≤ _ + A.exponent p
      omega
    · simp

/-- The small symmetric-square conductor branch for the actual incomplete
Frey residue, uniformly using Sturm at a bounded elliptic level. -/
theorem frey_residue_lower_small_adjoint_of_steinberg (F : TateLevelFrickeForms) :
    ∃ c : ℝ, 0 < c ∧ ∀ (t : AbcTriple) (A : CurveArtinConductors (freyCurve t)),
      (∀ p : Nat.Primes, p.val ≠ 2 → p.val ∣ t.a*t.b*t.c →
        (letI := (A.localAction p).coefficientField; CharZero (A.localAction p).coefficients) ∧
          (A.localAction p).HasSteinbergLayer) →
      A.conductor < 142 → c ≤ F.incompleteAdjointResidue (freyCurve t) := by
  obtain ⟨c,hc,h⟩ := F.residue_lower_bounded_by_sturm (2^12*12)
  refine ⟨c,hc,fun t A hs hQ => h _ ?_⟩
  have hb := Nat.le_of_dvd (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero A.conductor_ne_zero))
    (frey_conductor_sq_dvd_two_pow_mul_adjoint t A hs)
  apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
  exact hb.trans ((Nat.mul_le_mul_left _ (show A.conductor ≤ 144 by omega)).trans_eq (by decide))

end
end AbcLFunctions
