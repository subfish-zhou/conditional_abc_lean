import AbcLFunctions.WatkinsRamifiedInterval
import AbcLFunctions.FreyWatkinsThreshold
import AbcLFunctions.FreyEffectiveEndpoints
import AbcLFunctions.FreyPaperMain

namespace AbcLFunctions
open Complex Set
open scoped ComplexConjugate
noncomputable section

/-- The completed fourth-power product and its Euler factors. Only degree and
individual root bounds are imposed on the omitted factors. -/
structure WatkinsGoodPrimeCompletion (I : CurveInvariants) (E : RationalCurve) (Q : ℝ) (L : ℂ → ℂ) where
  completion : WatkinsCompletionData Q L
  badRoots : ℕ → List ℂ
  bad : ∀ p, p.Prime → ¬p.Coprime (2*I.conductor E) →
    (badRoots p).length ≤ 5 ∧ ∀ r ∈ badRoots p, ‖r‖ ≤ 1
  agrees : ∃ B : ℝ, ∀ z : ℂ, B < z.re → completion.fourth z = ∏' p : Nat.Primes,
    symmetricSquareEulerFactor (actualFourthPowerRoots I E badRoots) p z

abbrev FreyWatkinsCompletion {F : TateLevelFrickeForms} {t : AbcTriple} (A : FreyAdjointReflection F t) :=
  WatkinsGoodPrimeCompletion F.bsdInvariants (freyCurve t) (A.artin.conductor:ℝ) A.symmetricSquare.adjointData.L

theorem actualFourthPowerRoot_rows {F : TateLevelFrickeForms} {S : ActualSectorContinuations F.bsdInvariants}
    {E : RationalCurve} (A : CurveSymmetricSquareInput F S E) (bad : ℕ → List ℂ)
    (hbad : ∀ p, p.Prime → ¬p.Coprime (2*F.bsdInvariants.conductor E) →
      (bad p).length ≤ 5 ∧ ∀ a ∈ bad p, ‖a‖ ≤ 1) (p : ℕ) (hp : p.Prime) :
    let R := actualFourthPowerRoots F.bsdInvariants E bad p
    R.length ≤ 5 ∧ (∀ a ∈ R, ‖a‖ ≤ 1) ∧ (p.Coprime (2*F.bsdInvariants.conductor E) →
      WatkinsAuxiliaryLocalData (A.adjointData.root p) R) := by
  dsimp only
  by_cases hc : p.Coprime (2*F.bsdInvariants.conductor E)
  · let α := F.bsdInvariants.dirichletInputs.alpha E p
    let β := F.bsdInvariants.dirichletInputs.beta E p
    have hab : α * β = 1 := F.bsdInvariants.dirichletInputs.satake_product E p hp hc
    have hα : ‖α‖ = 1 := (F.bsdInvariants.dirichletInputs.satake_norm E p hp hc).1
    have hβ : ‖β‖ = 1 := (F.bsdInvariants.dirichletInputs.satake_norm E p hp hc).2
    have hprod : α * conj α = 1 := by rw [Complex.mul_conj', hα]; norm_num
    have hα₀ : α ≠ 0 := fun h => by simp [h] at hab
    have hcβ : conj α = β := mul_left_cancel₀ hα₀ (hprod.trans hab.symm)
    change (actualFourthPowerRoots _ _ _ _).length ≤ 5 ∧ _
    simp only [actualFourthPowerRoots, ite_eq_left hc, A.adjointData_root hc]
    change [1, α^2, β^2, (α^2)^2, (β^2)^2].length ≤ 5 ∧ _
    refine ⟨by simp, ?_, fun _ => WatkinsAuxiliaryLocalData.unramified (α^2) (by simp [norm_pow,hα]) ?_ ?_⟩
    · intro a ha
      change a ∈ [1, α^2, β^2, (α^2)^2, (β^2)^2] at ha
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp only [norm_one, norm_pow, hα, hβ, one_pow, le_refl]
    · change [1, α^2, β^2] = _
      simp only [map_pow,hcβ]
    · change [1, α^2, β^2, (α^2)^2, (β^2)^2] = _
      simp only [map_pow,hcβ]
  · simp only [actualFourthPowerRoots,IsEmpty.forall_iff, hc, and_true]
    exact hbad p hp hc

/-- In the unbounded, nonintegral-j Frey family, the logarithmic residue
bound follows from the adjoint and fourth-power completions and full inertia
at odd multiplicative primes, without any joint ramified Euler trace input. -/
theorem TateLevelFrickeForms.frey_residue_lower_of_good_prime_watkins (F : TateLevelFrickeForms)
    (A : ∀ t : {t : AbcTriple // ¬IsIntegral ℤ (freyJ t)}, FreyAdjointReflection F t.val)
    (hI : ∀ t, ∀ p : Nat.Primes, p.val ≠ 2 → p.val ∣ t.val.a*t.val.b*t.val.c →
      ((A t).artin.localAction p).HasFullInertiaLayer)
    (H₄ : ∃ M : ℕ, ∀ t, M ≤ (A t).artin.conductor → Nonempty (FreyWatkinsCompletion (A t))) :
    F.EventualFreyResidueLower := by
  classical
  let T := {t : AbcTriple // ¬ IsIntegral ℤ (freyJ t)}
  let N (t : T) := curveAlgorithmicConductor (freyCurve t.val)
  let Q (t : T) := (A t).artin.conductor
  have hNQ (t : T) : N t ≤ 256*Q t := by
    have h := frey_conductor_dvd_of_odd_bad_support t.val (A t).artin.conductor_ne_zero
      (fun p hp h₂ hd => frey_odd_bad_dvd_adjoint t.val (A t).artin hp h₂ hd (hI t ⟨p,hp⟩ h₂ hd))
    exact Nat.le_of_dvd (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (A t).artin.conductor_ne_zero)) h
  obtain ⟨B,hB⟩ := watkins_interval_of_good_primes 512 (by norm_num)
  obtain ⟨K,hK⟩ := exists_nat_gt B
  obtain ⟨M,hM⟩ := H₄
  let L := max 142 (max M K)
  let U := {t : T // L ≤ Q t}
  have hlarge (i : U) : 142 ≤ Q i.val := (le_max_left ..).trans i.property
  let V (i : U) := ((A i.val).symmetricSquare.continuation 1).re
  let D (i : U) : AdjointLData (Q i.val : ℝ) (V i) := (A i.val).symmetricSquare.adjointData
  let R : SymmetricSquareLocalData (fun i : U => N i.val) (fun i => F.incompleteAdjointResidue (freyCurve i.val.val)) :=
    { adjConductor := fun i => Q i.val, adjValue := V, inverseRoots := fun i => (D i).root
      adjConductor_le := fun i => (A i.val).artin.conductor_le_square
      adjValue_pos := fun i => (D i).value_pos
      local_degree := fun i p hp => (D i).local_degree p (Nat.prime_of_mem_primeFactors hp)
      local_unit := fun i p hp => (D i).local_root_norm p (Nat.prime_of_mem_primeFactors hp)
      residue_eq := fun i => F.incompleteAdjointResidue_eq _ (D i) (fun _ _ h => (A i.val).symmetricSquare.adjointData_root h)
      watkinsBound := by
        obtain ⟨c,hc,h⟩ := adjoint_log_lower_of_functionalEquation
        refine ⟨c,hc,fun i hi => h (by exact_mod_cast hi) (D i).value_pos ⟨D i,?_⟩⟩
        intro x hx
        apply (D i).watkins_product_nonzero (by exact_mod_cast hi) hx
        let E := freyCurve i.val.val
        let m := 2*N i.val
        have hq := i.property
        have hMK : max M K ≤ Q i.val := (le_max_right ..).trans hq
        obtain ⟨H⟩ := hM i.val ((le_max_left ..).trans hMK)
        let roots := actualFourthPowerRoots F.bsdInvariants E H.badRoots
        have rows := actualFourthPowerRoot_rows (A i.val).symmetricSquare H.badRoots H.bad
        obtain ⟨b,hb⟩ := H.agrees
        have he := fourthPower_hasProd_of_farRight (fun p hp => (rows p hp).1) (fun p hp => (rows p hp).2.1)
          H.completion.analytic_fourth hb
        have hm : m ≠ 0 := mul_ne_zero (by decide) (curveAlgorithmicConductor_ne_zero E)
        have hbound : (m:ℝ) ≤ 512*(Q i.val:ℝ) := by
          exact_mod_cast (show m ≤ 512*Q i.val by dsimp only [m]; have := hNQ i.val; omega)
        apply hB (hK.le.trans (by exact_mod_cast (le_max_right M K).trans hMK)) (D i) H.completion m hm hbound
          roots (fun p hp => (rows p hp).1) (fun p hp => (rows p hp).2.1) (fun y hy => he (y:ℂ) hy) _ x hx
        intro p hp hpm k
        have hcop := hp.coprime_iff_not_dvd.mpr (fun hd => hpm (Nat.mem_primeFactors.mpr ⟨hp,hd,hm⟩))
        exact ((rows p hp).2.2 hcop).trace_nonneg k }
  intro δ hδ
  have hsmall : ∃ c : ℝ, 0<c ∧ ∀ i, R.adjConductor i < 142 → c ≤ R.adjValue i :=
    ⟨1,zero_lt_one,fun i hi => False.elim ((Nat.not_lt.mpr (hlarge i)) hi)⟩
  obtain ⟨c,hc,h⟩ := R.uniform_lower_of_small_bound hsmall (fun i => Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero _)) δ hδ
  refine ⟨256*L,c,hc,fun t hj hn => ?_⟩
  let j : T := ⟨t,hj⟩
  have hl : L ≤ Q j := by
    have h' := hNQ j
    change 256*L < N j at hn
    omega
  exact h ⟨j,hl⟩

end
end AbcLFunctions
