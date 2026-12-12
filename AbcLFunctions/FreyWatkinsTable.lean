import AbcLFunctions.MartinWatkinsEuler
import AbcLFunctions.FreyConductorExact

namespace AbcLFunctions
open WeierstrassCurve
noncomputable section

/-- At every odd prime dividing abc the Frey model has Kodaira type Iₙ with n > 0. -/
theorem freyKodaira_at_odd_bad (t : AbcTriple) (p : Nat.Primes) (hodd : p.val ≠ 2)
    (hbad : p.val ∣ t.a*t.b*t.c) :
    ∃ n : ℕ, rationalKodairaSymbol (freyCurve t) p = .I (n+1) := by
  let E := freyCurve t
  let R := Localization.AtPrime (integerPrimePlace p.val p.property).asIdeal
  let : E.val.IsElliptic := E.property
  have hv := freyCurve_algorithmicConductor_factorization_odd t p.property hodd
  rw [ite_eq_left hbad, curveAlgorithmicConductor_factorization _ p.property] at hv
  change E.val.algorithmicOggExponent R = 1 at hv
  exact (exists_reductionSymbol_eq_I_add_one_iff (R := R) E.val).mpr
    ((algorithmicOggExponent_eq_one_iff (R := R) E.val).mp hv)

private theorem frey_bad_prime_iff (t : AbcTriple) (p : Nat.Primes) (hodd : p.val ≠ 2) :
    p.val ∣ curveAlgorithmicConductor (freyCurve t) ↔ p.val ∣ t.a*t.b*t.c := by
  rw [p.property.dvd_iff_one_le_factorization (curveAlgorithmicConductor_ne_zero _),
    freyCurve_algorithmicConductor_factorization_odd t p.property hodd]
  split_ifs <;> simp_all

/-- The part of the tabulated symmetric-square conductor above three is the
square of the product of the primes above three dividing abc. -/
theorem frey_adjointConductorAboveThree (t : AbcTriple) :
    adjointConductorAboveThree (freyCurve t) =
      (∏ p ∈ (t.a*t.b*t.c).primeFactors.filter (3 < ·), p)^2 := by
  apply congrArg (fun s : Finset ℕ => (∏ p ∈ s, p)^2)
  ext p
  simp only [adjointBadPrimesAboveThree, Finset.mem_filter]
  constructor
  · rintro ⟨hp, hgt, _⟩
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hbad := (frey_bad_prime_iff t ⟨p,hprime⟩ (show p ≠ 2 by omega)).mp (Nat.dvd_of_mem_primeFactors hp)
    exact ⟨Nat.mem_primeFactors.mpr ⟨hprime, hbad,
      (Nat.mul_pos (Nat.mul_pos t.a_pos t.b_pos) t.c_pos).ne'⟩, hgt⟩
  · rintro ⟨hp, hgt⟩
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hbad := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨n, hn⟩ := freyKodaira_at_odd_bad t ⟨p,hprime⟩ (show p ≠ 2 by omega) hbad
    refine ⟨Nat.mem_primeFactors.mpr ⟨hprime,
      (frey_bad_prime_iff t ⟨p,hprime⟩ (show p ≠ 2 by omega)).mpr hbad, curveAlgorithmicConductor_ne_zero _⟩,
      hgt, fun _ => ?_⟩
    rw [hn]
    exact fun h => by cases h

/-- At every omitted p > 3 the Frey table has the single unitary inverse root 1/p. -/
theorem frey_tabulated_adjoint_roots (t : AbcTriple) {p : ℕ}
    (hp : p ∈ (2 * curveAlgorithmicConductor (freyCurve t)).primeFactors) (hgt : 3 < p) :
    adjointRootsAboveThree (freyCurve t) p = [(p:ℂ)⁻¹] := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hdiv := (hprime.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp)).resolve_left
    (fun h => (by omega : p ≠ 2) ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp h))
  obtain ⟨n, hn⟩ := freyKodaira_at_odd_bad t ⟨p,hprime⟩ (show p ≠ 2 by omega)
    ((frey_bad_prime_iff t ⟨p,hprime⟩ (show p ≠ 2 by omega)).mp hdiv)
  simp [adjointRootsAboveThree, hprime, hgt, symmetricSquareRowAboveThree, hn,
    SymmetricSquareEulerRow.roots]

/-- The small branch of the symmetric-square conductor table lies below an
explicit elliptic level. This uses only Tate's algorithm on the Frey model. -/
theorem frey_conductor_le_8448_of_small_adjoint (t : AbcTriple)
    (hs : adjointConductorAboveThree (freyCurve t) < 142) :
    curveAlgorithmicConductor (freyCurve t) ≤ 8448 := by
  let S := (t.a*t.b*t.c).primeFactors.filter (3 < ·)
  let P := ∏ p ∈ S, p
  have hP : 0 < P := Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  rw [frey_adjointConductorAboveThree] at hs
  change P^2 < 142 at hs
  have hsmall : P ≤ 11 := by
    by_contra! h
    exact (Nat.not_le_of_lt hs) ((by decide : 142 ≤ 12^2).trans (Nat.pow_le_pow_left h 2))
  have hd : curveAlgorithmicConductor (freyCurve t) ∣ 2^8*(3*P) := by
    apply frey_conductor_dvd_of_odd_bad_support t (Nat.mul_pos (by decide) hP).ne'
    intro p hprime hodd hbad
    by_cases h3 : p = 3
    · subst p
      exact dvd_mul_right ..
    · apply dvd_mul_of_dvd_right _ 3
      apply Finset.dvd_prod_of_mem id
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime,hbad,
        (Nat.mul_pos (Nat.mul_pos t.a_pos t.b_pos) t.c_pos).ne'⟩,
        by have := hprime.two_le; omega⟩
  exact (Nat.le_of_dvd (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) hP)) hd).trans
    (by omega)

/-- Explicit value of the Euler product restored above three on a Frey curve. -/
theorem TateLevelFrickeForms.frey_restoredAdjointValue_above_three (F : TateLevelFrickeForms)
    (t : AbcTriple) :
    F.restoredAdjointValue (freyCurve t) (adjointRootsAboveThree (freyCurve t)) =
      F.incompleteAdjoint (freyCurve t) 1 *
        ∏ p ∈ (2 * curveAlgorithmicConductor (freyCurve t)).primeFactors.filter (3 < ·),
          (1-(p:ℂ)⁻¹^2)⁻¹ := by
  rw [restoredAdjointValue, Finset.prod_filter]
  apply congrArg (fun z : ℂ => F.incompleteAdjoint (freyCurve t) 1 * z)
  apply Finset.prod_congr rfl
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  by_cases hgt : 3 < p
  · rw [ite_eq_left hgt]
    exact multiplicativeRow_eulerFactor_one ⟨p,hprime⟩ _ (frey_tabulated_adjoint_roots t hp hgt)
  · simp [adjointRootsAboveThree, hprime, hgt, symmetricSquareEulerFactor]

private def multiplicativeCorrection (n : ℕ) : ℝ :=
  (n : ℝ)^2 / (((n : ℝ)-1)*((n : ℝ)+1))

private theorem multiplicativeCorrection_one_le {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ multiplicativeCorrection n := by
  have h : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  apply (le_div_iff₀ (mul_pos (sub_pos.mpr h) (by positivity))).mpr
  nlinarith

private theorem norm_multiplicativeCorrection {n : ℕ} (hn : 2 ≤ n) :
    ‖(1-(n:ℂ)⁻¹^2)⁻¹‖ = multiplicativeCorrection n := by
  have h : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hc : (1-(n:ℂ)⁻¹^2)⁻¹ = (((1-(n:ℝ)⁻¹^2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have hr : 1-(n:ℝ)⁻¹^2 = (((n:ℝ)-1)*((n:ℝ)+1))/(n:ℝ)^2 := by
    field_simp
    ring
  rw [hc, Complex.norm_real, Real.norm_eq_abs, hr, inv_div]
  exact abs_of_nonneg (zero_le_one.trans (multiplicativeCorrection_one_le hn))

/-- Telescoping over all integers from five gives a uniform bound for the
product over any subset of the primes occurring in the Frey table. -/
private theorem correction_product_le (S : Finset ℕ) (hS : ∀ n ∈ S, 5 ≤ n) :
    (∏ n ∈ S, multiplicativeCorrection n) ≤ 5/4 := by
  have htel (k : ℕ) : (∏ n ∈ Finset.Icc 5 (k+4), multiplicativeCorrection n) =
      (5*((k:ℝ)+4))/(4*((k:ℝ)+5)) := by
    induction k with
    | zero => norm_num [Finset.Icc_eq_empty_of_lt (by decide : 4 < 5)]
    | succ k ih =>
      rw [show k.succ+4 = k+4+1 by omega, Finset.prod_Icc_succ_top (by omega), ih]
      unfold multiplicativeCorrection
      push_cast
      ring_nf
      field_simp
      ring
  let M := S.sup id
  have hs : S ⊆ Finset.Icc 5 (M+4) := fun n hn =>
    Finset.mem_Icc.mpr ⟨hS n hn, (Finset.le_sup (f := id) hn).trans (Nat.le_add_right M 4)⟩
  calc
    _ ≤ ∏ n ∈ Finset.Icc 5 (M+4), multiplicativeCorrection n :=
      Finset.prod_le_prod_of_subset_of_one_le₀ hs
        (fun n hn => zero_le_one.trans (multiplicativeCorrection_one_le (by have := hS n hn; omega)))
        (fun n hn _ => multiplicativeCorrection_one_le (by have := (Finset.mem_Icc.mp hn).1; omega))
    _ = _ := htel M
    _ ≤ 5/4 := by apply (div_le_iff₀ (by positivity)).mpr; linarith

/-- Restoring all tabulated Frey factors at p > 3 changes the norm at one
by a factor between one and five fourths, uniformly in the triple. -/
theorem TateLevelFrickeForms.frey_restoredAdjointValue_bounds (F : TateLevelFrickeForms) (t : AbcTriple) :
    let E := freyCurve t
    let V := ‖F.restoredAdjointValue E (adjointRootsAboveThree E)‖
    ‖F.incompleteAdjoint E 1‖ ≤ V ∧ V ≤ (5/4)*‖F.incompleteAdjoint E 1‖ := by
  let S := (2*curveAlgorithmicConductor (freyCurve t)).primeFactors.filter (3 < ·)
  have hp (p : ℕ) (h : p ∈ S) : 5 ≤ p := by
    obtain ⟨hm, hg⟩ := Finset.mem_filter.mp h
    have hprime := Nat.prime_of_mem_primeFactors hm
    have h4 : p ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ hprime)
    omega
  dsimp only
  rw [F.frey_restoredAdjointValue_above_three t, norm_mul, norm_prod]
  change _ ≤ _ * (∏ p ∈ S, _) ∧ _ ≤ _
  have heq := Finset.prod_congr (s₁ := S) (s₂ := S) rfl
    (fun p h => norm_multiplicativeCorrection (n := p) (by have := hp p h; omega))
  rw [heq]
  constructor
  · apply le_mul_of_one_le_right (norm_nonneg _)
    exact Finset.one_le_prod₀ fun p h => multiplicativeCorrection_one_le (by have := hp p h; omega)
  · rw [mul_comm (5/4 : ℝ)]
    exact mul_le_mul_of_nonneg_left (correction_product_le S hp) (norm_nonneg _)

end
end AbcLFunctions

