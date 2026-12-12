import AbcLFunctions.QuadraticPointCount
import AbcLFunctions.WatkinsActualFourthRoots
import Mathlib.Algebra.CharP.CharAndCard
import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
import TauCeti.AlgebraicGeometry.EllipticCurve.Weierstrass

/-! The inert Euler rows for the two exceptional rational CM j-invariants
in Watkins's estimate. -/

namespace AbcLFunctions
open WeierstrassCurve IsLocalRing
noncomputable section

private theorem bijective_cube_of_card_mod_three {k : Type*} [Field k] [Fintype k]
    (hq : Fintype.card k % 3 = 2) : Function.Bijective (fun x : k => x^3) := by
  have hcop : (Nat.card kˣ).Coprime 3 := by
    rw [Nat.card_units, Nat.card_eq_fintype_card, Nat.coprime_comm,
      Nat.prime_three.coprime_iff_not_dvd]
    omega
  apply (Finite.surjective_iff_bijective).mp
  intro x
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  obtain ⟨u, hu⟩ := hcop.pow_left_bijective.surjective (Units.mk0 x hx)
  exact ⟨u, congrArg Units.val hu⟩

private theorem trace_zero_at_inert {k : Type*} [Field k] [Fintype k]
    (W : WeierstrassCurve k) [W.IsElliptic] (h₂ : (2:k) ≠ 0) (h₃ : (3:k) ≠ 0)
    (hinert : (W.c₄ = 0 ∧ Fintype.card k % 3 = 2) ∨
      (W.c₆ = 0 ∧ Fintype.card k % 4 = 3)) : W.frobeniusTrace = 0 := by
  classical
  let _ := invertibleOfNonzero h₂
  let _ := invertibleOfNonzero h₃
  let V := W.toShortNF • W
  let _ : V.IsShortNF := W.toShortNF_spec
  have hchar : ringChar k ≠ 2 := fun e => h₂ ((ringChar.spec k 2).mpr (by rw [e]))
  rw [← variableChange_frobeniusTrace W W.toShortNF]
  change V.frobeniusTrace = 0
  rw [V.frobeniusTrace_eq_card_point, short_trace_eq_neg_quadraticChar_sum V hchar, neg_eq_zero]
  rcases hinert with ⟨hc, hq⟩ | ⟨hc, hq⟩
  · have hc' : V.c₄ = 0 := by simp only [V, variableChange_c₄, hc, mul_zero]
    have h48 : (48:k) ≠ 0 := by
      rw [show (48:k) = 2^4 * 3 by ring]
      exact mul_ne_zero (pow_ne_zero _ h₂) h₃
    have ha := (mul_eq_zero.mp ((c₄_of_isShortNF V).symm.trans hc')).resolve_left (neg_ne_zero.mpr h48)
    simp only [ha, zero_mul, add_zero]
    let e := Equiv.ofBijective (fun x : k => x^3) (bijective_cube_of_card_mod_three hq)
    exact ((e.trans (Equiv.addRight V.a₆)).sum_comp (quadraticChar k)).trans (quadraticChar_sum_zero hchar)
  · have hc' : V.c₆ = 0 := by simp only [V, variableChange_c₆, hc, mul_zero]
    have h864 : (864:k) ≠ 0 := by
      rw [show (864:k) = 2^5 * 3^3 by ring]
      exact mul_ne_zero (pow_ne_zero _ h₂) (pow_ne_zero _ h₃)
    have ha := (mul_eq_zero.mp ((c₆_of_isShortNF V).symm.trans hc')).resolve_left (neg_ne_zero.mpr h864)
    simp only [ha, add_zero]
    apply quadraticChar_sum_comp_eq_zero_of_odd (fun h => FiniteField.isSquare_neg_one_iff.mp h hq)
    intro x
    ring

local instance (E : RationalCurve) : E.val.IsElliptic := E.property

/-- At every good inert prime above three, the actual elliptic coefficient
vanishes, for all quartic and sextic twists in the corresponding j-fibre. -/
theorem exceptionalCM_trace_at_inert (E : RationalCurve) (p : Nat.Primes)
    (hp : 3 < p.val) (hgood : ¬ p.val ∣ curveAlgorithmicConductor E)
    (h : (E.val.j = 0 ∧ p.val % 3 = 2) ∨ (E.val.j = 1728 ∧ p.val % 4 = 3)) :
    E.val.LFunction p.val = 0 := by
  obtain ⟨v, hv⟩ := rationalPlacePrime_cover p.val p.property
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let _ : Algebra ℚ K := IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion _ ℚ v
  let k := ResidueField R
  let V := (E.val.baseChange (v.adicCompletion ℚ)).minimal R
  let W := V.reduction R
  let _ : Fact p.val.Prime := ⟨p.property⟩
  have hc : Nat.card k = p.val := (rationalPlace_residue_card v).trans hv
  let _ : Finite k := Nat.finite_of_card_ne_zero (hc.symm ▸ p.property.ne_zero)
  let _ : Fintype k := Fintype.ofFinite k
  have hg := (rationalPlaceGoodAt_iff_not_dvd_curveAlgorithmicConductor E v).mpr (hv ▸ hgood)
  have hgV : V.HasGoodReduction R := by
    dsimp only [V, R]
    exact hg
  let _ : W.IsElliptic := (hasGoodReduction_iff_isElliptic_reduction R).mp hgV
  let _ : CharP k p.val := charP_of_card_eq_prime (Nat.card_eq_fintype_card.symm.trans hc)
  have hchar := ringChar.eq k p.val
  have nonzero (n : ℕ) (hn : 0 < n) (hnp : n < p.val) : (n:k) ≠ 0 := by
    intro hz
    have hd := (ringChar.spec k n).mp hz
    rw [hchar] at hd
    exact (Nat.not_le_of_lt hnp) (Nat.le_of_dvd hn hd)
  have hW : (W.c₄ = 0 ∧ Fintype.card k % 3 = 2) ∨ (W.c₆ = 0 ∧ Fintype.card k % 4 = 3) := by
    rw [← Nat.card_eq_fintype_card, hc]
    rcases h with ⟨hj, hq⟩ | ⟨hj, hq⟩
    · left
      refine ⟨?_, hq⟩
      have hc₄ : (integralModel R V).c₄ = 0 := by
        apply IsFractionRing.injective R K
        rw [integralModel_c₄_eq, map_zero]
        simp [V, minimal, variableChange_c₄, baseChange, (E.val.j_eq_zero_iff.mp hj)]
      simp [W, reduction, hc₄]
    · right
      refine ⟨?_, hq⟩
      have hc₆ : (integralModel R V).c₆ = 0 := by
        apply IsFractionRing.injective R K
        rw [integralModel_c₆_eq, map_zero]
        simp [V, minimal, variableChange_c₆, baseChange, (E.val.j_eq_1728_iff.mp hj)]
      simp [W, reduction, hc₆]
  have hz := trace_zero_at_inert W (nonzero 2 (by decide) (by omega))
    (nonzero 3 (by decide) hp) hW
  rw [W.frobeniusTrace_eq_card_point, hc] at hz
  rw [← hv, rationalLFunction_prime_of_goodReduction E v hg]
  dsimp only [W, V, R] at hz
  rw [hv]
  exact hz

/-- At an unomitted inert prime the adjoint and fourth symmetric power have
the displayed roots for every twist in the exceptional j-fibre. -/
theorem TateLevelFrickeForms.exceptionalCM_inert_roots (F : TateLevelFrickeForms)
    (E : RationalCurve) (p : Nat.Primes) (hp : 3 < p.val)
    (hc : p.val.Coprime (2 * curveAlgorithmicConductor E))
    (h : (E.val.j = 0 ∧ p.val % 3 = 2) ∨ (E.val.j = 1728 ∧ p.val % 4 = 3))
    (bad₂ bad₄ : ℕ → List ℂ) :
    actualAdjointRoots (I := F.bsdInvariants) E bad₂ p = [1, -1, -1] ∧
      actualFourthPowerRoots F.bsdInvariants E bad₄ p = [1, -1, -1, 1, 1] := by
  let P := F.bsdInvariants.dirichletInputs
  have hg := p.property.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_right.mp hc).2
  have ht := P.satake_trace E p p.property hc
  rw [exceptionalCM_trace_at_inert E p hp hg h, Int.cast_zero] at ht
  have hroot : (Real.sqrt (p : ℕ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr p.property.pos)).ne'
  have hsum := (mul_eq_zero.mp ht).resolve_left hroot
  have hab := P.satake_product E p p.property hc
  have hα : P.alpha E p ^ 2 = -1 := by linear_combination P.alpha E p * hsum - hab
  have hβ : P.beta E p ^ 2 = -1 := by linear_combination P.beta E p * hsum - hab
  have hcF : p.val.Coprime (2 * F.bsdInvariants.conductor E) := hc
  rw [actualAdjointRoots_at_unomitted E bad₂ hcF, actualFourthPowerRoots, ite_eq_left hcF]
  change [1, P.alpha E p ^ 2, P.beta E p ^ 2] = _ ∧
    [1, P.alpha E p ^ 2, P.beta E p ^ 2, (P.alpha E p ^ 2)^2, (P.beta E p ^ 2)^2] = _
  norm_num [hα, hβ]

end
end AbcLFunctions
