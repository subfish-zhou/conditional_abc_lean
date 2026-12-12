import AbcLFunctions.FreyIntegralJ
import TauCeti.AlgebraicGeometry.EllipticCurve.FreyCurve.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! The 2-adic valuation of the Frey j-invariant and its obstruction to
obtaining a semistable integral model by a quadratic twist. -/

namespace AbcLFunctions

open WeierstrassCurve

private theorem freyNumerator_odd (t : AbcTriple) :
    ¬ 2 ∣ t.a ^ 2 + t.a * t.b + t.b ^ 2 := by
  have hab : ¬ (2 ∣ t.a ∧ 2 ∣ t.b) := fun h =>
    Nat.prime_two.not_dvd_one (t.coprime_ab.gcd_eq_one ▸ Nat.dvd_gcd h.1 h.2)
  have ha : t.a % 2 = 0 ∨ t.a % 2 = 1 := by omega
  have hb : t.b % 2 = 0 ∨ t.b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · omega
  all_goals
    rw [Nat.dvd_iff_mod_eq_zero]
    simp [pow_two, Nat.add_mod, Nat.mul_mod, ha, hb]

/-- For a primitive positive triple, the numerator of j has 2-adic valuation eight. -/
theorem freyJ_padicValRat_two (t : AbcTriple) :
    padicValRat 2 (freyJ t) = 8 - 2 * (multiplicity 2 (t.a * t.b * t.c) : ℤ) := by
  let n := t.a ^ 2 + t.a * t.b + t.b ^ 2
  let m := t.a * t.b * t.c
  have ha := t.a_pos
  have hb := t.b_pos
  have hc := t.c_pos
  have hn : 0 < n := by dsimp [n]; positivity
  have hm : 0 < m := by dsimp [m]; positivity
  have hj : freyJ t = (2 : ℚ) ^ 8 * (n : ℚ) ^ 3 / (m : ℚ) ^ 2 := by
    let _ := (freyCurve t).property
    unfold freyJ
    rw [j_eq]
    change (freyModel t.a t.b).Δ⁻¹ * (freyModel t.a t.b).c₄ ^ 3 = _
    rw [freyModel_discriminant]
    unfold n m
    push_cast
    rw [← t.add_eq]
    push_cast
    simp only [freyModel, c₄, b₂, b₄]
    field_simp
    ring
  rw [hj, padicValRat.div (by positivity) (by positivity), padicValRat.mul (by positivity) (by positivity)]
  simp only [padicValRat.pow, padicValRat.of_nat, Nat.cast_ofNat,
    multiplicity_eq_zero_of_not_dvd (freyNumerator_odd t), Nat.cast_zero, mul_zero, add_zero, n, m]
  norm_num [show padicValRat 2 (2 : ℚ) = 1 from padicValRat.self (by decide)]

theorem quadraticTwist_j_eq (E : RationalCurve) (d : ℤ) (hd : d ≠ 0) :
    letI := E.property
    letI := (quadraticTwist E d hd).property
    (quadraticTwist E d hd).val.j = E.val.j := by
  let _ := E.property
  let _ := (quadraticTwist E d hd).property
  have hc : (twistModel E.val d).c₄ = (d : ℚ)^2 * E.val.c₄ := by
    simp only [twistModel, c₄, b₂, b₄]
    ring
  rw [j_eq, j_eq]
  change (twistModel E.val d).Δ⁻¹ * (twistModel E.val d).c₄ ^ 3 = _
  rw [twistModel_discriminant, hc]
  have h : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  field_simp

/-- In residue characteristic two, an even c₄ on an integral equation
is divisible by sixteen. -/
theorem sixteen_dvd_c₄_of_even (W : WeierstrassCurve ℤ) (h : 2 ∣ W.c₄) : 16 ∣ W.c₄ := by
  have h₁ : 2 ∣ W.a₁ := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd W.c₄ 2).mpr h
    rw [c₄, b₂] at hz
    push_cast at hz
    rw [show (4 : ZMod 2) = 0 by decide, show (24 : ZMod 2) = 0 by decide] at hz
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd W.a₁ 2).mp (by simpa using hz)
  obtain ⟨k,hk⟩ := h₁
  refine ⟨(k^2 + W.a₂)^2 - 3*(W.a₄ + k*W.a₃), ?_⟩
  rw [c₄, b₂, b₄, hk]
  ring

/-- A semistable integral equation at two cannot have j-valuation strictly between 0 and 12.
The hypothesis is exactly the local divisibility test used by FLT's IsSemistableModel. -/
theorem integralModel_twoAdicJ_gap (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hsemi : 2 ∣ W.Δ → ¬ 2 ∣ W.c₄) :
    let j := (W.c₄ : ℚ)^3 / (W.Δ : ℚ)
    ¬ (0 < padicValRat 2 j ∧ padicValRat 2 j < 12) := by
  intro j hj
  by_cases hc : W.c₄ = 0
  · simp [j, hc] at hj
  have hΔq : (W.Δ : ℚ) ≠ 0 := by exact_mod_cast hΔ
  have hcq : (W.c₄ : ℚ) ≠ 0 := by exact_mod_cast hc
  have he : padicValRat 2 j =
      3 * (multiplicity (2 : ℤ) W.c₄ : ℤ) - (multiplicity (2 : ℤ) W.Δ : ℤ) := by
    dsimp [j]
    rw [padicValRat.div (pow_ne_zero _ hcq) hΔq, padicValRat.pow,
      padicValRat.of_int_multiplicity, padicValRat.of_int_multiplicity]
    norm_num
  rw [he] at hj
  by_cases hd : 2 ∣ W.c₄
  · have hdΔ : ¬ 2 ∣ W.Δ := fun h => hsemi h hd
    rw [multiplicity_eq_zero_of_not_dvd hdΔ] at hj
    have hfin : FiniteMultiplicity (2 : ℤ) W.c₄ := padicValRat.finite_int_prime_iff.mpr hc
    have hv : 4 ≤ multiplicity (2 : ℤ) W.c₄ :=
      hfin.le_multiplicity_of_pow_dvd (by simpa using sixteen_dvd_c₄_of_even W hd)
    omega
  · rw [multiplicity_eq_zero_of_not_dvd hd] at hj
    omega

/-- No globally integral model with this j-invariant can be semistable at two
when the 2-adic valuation of the primitive product is one, two, or three. -/
theorem frey_no_semistable_at_two_of_small_valuation (t : AbcTriple)
    (hk₁ : 1 ≤ multiplicity 2 (t.a*t.b*t.c)) (hk₃ : multiplicity 2 (t.a*t.b*t.c) ≤ 3)
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hj : (W.c₄ : ℚ)^3 / (W.Δ : ℚ) = freyJ t) :
    ¬ (2 ∣ W.Δ → ¬ 2 ∣ W.c₄) := by
  intro hsemi
  have hgap := integralModel_twoAdicJ_gap W hΔ hsemi
  dsimp only at hgap
  rw [hj, freyJ_padicValRat_two] at hgap
  omega

/-- The normalized Frey equation is good at 2 when the even entry has
valuation four, and its discriminant is even with odd c₄ at larger valuations. -/
theorem normalizedFreyModel_at_two (α β : ℤ) :
    ¬ 2 ∣ (TauCeti.freyCurveModel α β).c₄ ∧
      (2 ∣ (TauCeti.freyCurveModel α β).Δ ↔ 2 ∣ β) := by
  have hA : ¬ 2 ∣ 4 * α - 1 := by omega
  have hC : ¬ 2 ∣ 4 * α - 1 + 16 * β := by omega
  constructor
  · rw [TauCeti.freyCurveModel_c₄]
    intro h
    have h' : 2 ∣ (4*α-1)^2 := by
      have h₁ : 2 ∣ (4*α-1)*(16*β) := ⟨(4*α-1)*(8*β), by ring⟩
      have h₂ : 2 ∣ (16*β)^2 := ⟨128*β^2, by ring⟩
      exact (dvd_add_left h₁).mp ((dvd_add_left h₂).mp h)
    exact hA ((Int.prime_two.dvd_of_dvd_pow h'))
  · rw [TauCeti.freyCurveModel_Δ]
    simp [pow_two, Int.prime_two.dvd_mul, hA, hC]

end AbcLFunctions
