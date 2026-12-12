import AbcLFunctions.FreyTwoAdicJ
import AbcLFunctions.SquarefreeTwistResidue
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Reduction.Conductor
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.GlobalExistence

/-! Squarefree-conductor representatives of Frey curves for Lemma 3.3. -/

namespace AbcLFunctions
open WeierstrassCurve
noncomputable section

private theorem squarefree_absNorm_int {I : Ideal ℤ} (h : Squarefree I) :
    Squarefree (Ideal.absNorm I) := by
  intro n hn
  let J : Ideal ℤ := Ideal.span {(n : ℤ)}
  have hd : J * J ∣ I := by
    rw [← Int.ideal_span_absNorm_eq_self I, Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_dvd_span_singleton_iff_dvd]
    exact_mod_cast hn
  have hu := h J hd
  simpa [J, Ideal.isUnit_iff, Ideal.span_singleton_eq_top, Int.isUnit_iff_natAbs_eq] using hu

private theorem sixteen_dvd_entry (t : AbcTriple) (h : 16 ∣ t.a*t.b*t.c) :
    16 ∣ t.a ∨ 16 ∣ t.b ∨ 16 ∣ t.c := by
  have odd_of_pair {a b : ℕ} (hc : a.Coprime b) (ha : 2 ∣ a) : ¬ 2 ∣ b :=
    fun hb => Nat.prime_two.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd ha hb)
  have hpow : 2^4 ∣ t.a*t.b*t.c := h
  by_cases ha : 2 ∣ t.a
  · have hb := odd_of_pair t.coprime_ab ha
    have hc := odd_of_pair t.coprime_ac ha
    exact Or.inl (Nat.prime_two.prime.pow_dvd_of_dvd_mul_right 4 hb
      (Nat.prime_two.prime.pow_dvd_of_dvd_mul_right 4 hc hpow))
  by_cases hb : 2 ∣ t.b
  · have hc := odd_of_pair t.coprime_bc hb
    exact Or.inr (Or.inl (Nat.prime_two.prime.pow_dvd_of_dvd_mul_left 4 ha
      (Nat.prime_two.prime.pow_dvd_of_dvd_mul_right 4 hc hpow)))
  exact Or.inr (Or.inr (Nat.prime_two.prime.pow_dvd_of_dvd_mul_left 4
    (fun hd => (Nat.prime_two.dvd_mul.mp hd).elim ha hb) hpow))

private theorem sign_normalization {X Y : ℤ} (hXY : IsCoprime X Y) (hY : 16 ∣ Y) :
    ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ 4 ∣ d*X+1 ∧ 16 ∣ d*Y ∧ IsCoprime (d*X) (d*Y) := by
  have hx : ¬ 2 ∣ X := fun h => Int.prime_two.not_dvd_one
    (hXY.isUnit_of_dvd' h ((show (2:ℤ) ∣ 16 by decide).trans hY)).dvd
  by_cases h₄ : 4 ∣ X+1
  · exact ⟨1, Or.inl rfl, by simpa, by simpa, by simpa⟩
  · exact ⟨-1, Or.inr rfl, by simp; omega, by simpa, by simpa using hXY.neg_left.neg_right⟩

private def translateX (r : ℚ) : VariableChange ℚ := ⟨1,r,0,0⟩

private theorem translated_frey (a b d : ℚ) :
    translateX (d*a) • twistModel (freyModel a b) d = freyModel (-(d*(a+b))) (d*a) ∧
    translateX (-(d*b)) • twistModel (freyModel a b) d = freyModel (d*b) (-(d*(a+b))) ∧
    translateX 0 • twistModel (freyModel a b) d = freyModel (d*a) (d*b) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;>
    simp [translateX, variableChange_def, twistModel, freyModel, b₂, b₄, b₆] <;> ring

/-- If sixteen divides the product of the primitive triple, the twist needed to
obtain a semistable representative can be chosen from the two signs. -/
theorem frey_exists_squarefree_conductor_sign (t : AbcTriple) (h16 : 16 ∣ t.a*t.b*t.c) :
    ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ Squarefree (curveAlgorithmicConductor (twistAt (freyCurve t) d)) := by
  have rotate (d : ℤ) (hd : d ≠ 0) :
      let W := (twistAt (freyCurve t) d).val
      translateX (d*t.a) • W = freyModel (-(d*t.c)) (d*t.a) ∧
      translateX (-(d*t.b)) • W = freyModel (d*t.b) (-(d*t.c)) ∧
      translateX 0 • W = freyModel (d*t.a) (d*t.b) := by
    dsimp only
    rw [twistAt_of_ne_zero _ hd]
    have h := translated_frey (t.a:ℚ) t.b d
    rw [← Nat.cast_add, t.add_eq] at h
    exact h
  have build (X Y : ℤ) (hc : IsCoprime X Y) (hY : 16 ∣ Y)
      (hcoord : ∀ d : ℤ, d ≠ 0 → ∃ r : ℚ, translateX r • (twistAt (freyCurve t) d).val =
        freyModel (d*X) (d*Y)) :
      ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ Squarefree (curveAlgorithmicConductor (twistAt (freyCurve t) d)) := by
    obtain ⟨d,hsign,hA,hB,hAB⟩ := sign_normalization hc hY
    have hd : d ≠ 0 := by rcases hsign with rfl | rfl <;> decide
    obtain ⟨r,he⟩ := hcoord d hd
    let E := twistAt (freyCurve t) d
    let W := (TauCeti.freyCurve (d*X) (d*Y)).baseChange ℚ
    have hW : translateX r • E.val = W := by
      rw [he]
      ext <;> simp [W, baseChange, freyModel, TauCeti.freyCurve]
    let _ : E.val.IsElliptic := E.property
    let _ : W.IsElliptic := hW ▸ inferInstanceAs (translateX r • E.val).IsElliptic
    have hsemi : IsSemistable ℤ W := TauCeti.isSemistable_freyCurve hA hB hAB
    have hsf := squarefree_absNorm_int ((isSemistable_iff_squarefree_algorithmicConductor W).mp hsemi)
    refine ⟨d, hsign, ?_⟩
    change Squarefree (Ideal.absNorm (E.val.algorithmicConductor ℤ))
    rw [← algorithmicConductor_smul ℤ (translateX r) E.val]
    simpa only [← hW] using hsf
  rcases sixteen_dvd_entry t h16 with ha | hb | hc
  · apply build (-(t.c:ℤ)) t.a t.coprime_ac.symm.isCoprime.neg_left (by exact_mod_cast ha)
    intro d hd
    exact ⟨_, by simpa using (rotate d hd).1⟩
  · apply build t.a t.b t.coprime_ab.isCoprime (by exact_mod_cast hb)
    intro d hd
    exact ⟨_, (rotate d hd).2.2⟩
  · apply build t.b (-(t.c:ℤ)) t.coprime_bc.isCoprime.neg_right (by simp; exact_mod_cast hc)
    intro d hd
    exact ⟨_, by simpa using (rotate d hd).2.1⟩

/-- In the three smaller positive dyadic valuations, every nonzero integral
quadratic twist has conductor divisible by four. -/
theorem four_dvd_frey_twist_conductor_of_small_valuation (t : AbcTriple)
    (h₁ : 1 ≤ multiplicity 2 (t.a*t.b*t.c)) (h₃ : multiplicity 2 (t.a*t.b*t.c) ≤ 3)
    {d : ℤ} (hd : d ≠ 0) : 4 ∣ curveAlgorithmicConductor (twistAt (freyCurve t) d) := by
  let E := quadraticTwist (freyCurve t) d hd
  let _ : E.val.IsElliptic := E.property
  obtain ⟨C,hmin⟩ := exists_isGlobalMinimal_smul ℤ E.val
  let V := C • E.val
  let _ : IsIntegral ℤ V := hmin.isIntegral
  let W := integralModel ℤ V
  have hΔ : (W.Δ : ℚ) = V.Δ := integralModel_Δ_eq ℤ V
  have h₄ : (W.c₄ : ℚ) = V.c₄ := integralModel_c₄_eq ℤ V
  have hΔ₀ : W.Δ ≠ 0 := fun he => V.Δ'.ne_zero (by simp [← hΔ, he])
  have hj : (W.c₄ : ℚ)^3/(W.Δ : ℚ) = freyJ t := by
    calc
      _ = V.j := by rw [h₄,hΔ,j_eq]; ring
      _ = E.val.j := variableChange_j E.val C
      _ = freyJ t := quadraticTwist_j_eq (freyCurve t) d hd
  have hg := frey_no_semistable_at_two_of_small_valuation t h₁ h₃ W hΔ₀ hj
  push Not at hg
  have h := (hmin.sq_dvd_absNorm_algorithmicConductor_iff (baseChange_integralModel_eq ℤ V)
    Nat.prime_two).mpr hg
  rw [algorithmicConductor_smul] at h
  rw [twistAt_of_ne_zero _ hd]
  exact h

/-- Exact criterion for the squarefree-conductor twist argument on the Frey family. -/
theorem frey_has_squarefree_conductor_twist_iff (t : AbcTriple) :
    (∃ d : ℤ, d ≠ 0 ∧ Squarefree (curveAlgorithmicConductor (twistAt (freyCurve t) d))) ↔
      16 ∣ t.a*t.b*t.c := by
  constructor
  · rintro ⟨d,hd,hs⟩
    by_contra hn
    have h2 : 2 ∣ t.a*t.b*t.c := by
      simp only [Nat.prime_two.dvd_mul]
      have := t.add_eq
      omega
    have hfin : FiniteMultiplicity 2 (t.a*t.b*t.c) := Nat.finiteMultiplicity_iff.mpr
      ⟨by decide, mul_pos (mul_pos t.a_pos t.b_pos) t.c_pos⟩
    have hm := (dvd_iff_multiplicity_pos hfin).mpr h2
    have hsmall : multiplicity 2 (t.a*t.b*t.c) < 4 :=
      lt_of_not_ge (fun he => hn (hfin.pow_dvd_iff_le_multiplicity.mpr he))
    have h4 := four_dvd_frey_twist_conductor_of_small_valuation t hm (by omega) hd
    exact Nat.prime_two.not_isUnit (hs 2 h4)
  · intro h
    obtain ⟨d,hs,hN⟩ := frey_exists_squarefree_conductor_sign t h
    exact ⟨d, by rcases hs with rfl | rfl <;> decide, hN⟩

end
end AbcLFunctions
