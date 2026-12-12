import AbcLFunctions.FreyTameConductor
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.SingularReduction

namespace AbcLFunctions
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open Classical
noncomputable section

variable (t : AbcTriple) (p : ℕ) [Fact p.Prime]

private abbrev padicFrey := ((freyCurve t).val.baseChange (PadicAlgCl p)).toAffine
private abbrev valuation := (PadicAlgCl.valued p).v

private instance freyIntegral : WeierstrassCurve.IsIntegral (padicAlgClIntegers p) (padicFrey t p) := by
  refine ⟨⟨0,(t.b : padicAlgClIntegers p)-t.a,0,-((t.a : padicAlgClIntegers p)*t.b),0⟩,?_⟩
  ext <;> simp [padicFrey,freyCurve,freyModel,WeierstrassCurve.baseChange]

private theorem frey_full_nonsingular_reduction (hp₂ : p ≠ 2) (hgood : ¬p ∣ t.a*t.b*t.c) :
    (padicFrey t p).nonsingularReduction (valuation p) = ⊤ := by
  let W := padicFrey t p
  let d := 16*(t.a*t.b*t.c)^2
  have hp := (Fact.out : p.Prime)
  have hpd : ¬p ∣ d := by
    intro h
    rcases hp.dvd_mul.mp h with h | h
    · have h' : p ∣ 2^4 := h
      exact hp₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h'))
    · exact hgood (hp.dvd_of_dvd_pow h)
  have hΔ : W.Δ = (d : PadicAlgCl p) := by
    change ((freyModel t.a t.b).map _).Δ = _
    rw [map_Δ,freyModel_discriminant]
    simp [d,←t.add_eq]
  have hd : ‖(d : PadicAlgCl p)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)),norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr hpd)
  apply nonsingularReduction_eq_top_of_Δ_notMem
  intro h
  have hm : (integralModel (padicAlgClIntegers p) W).Δ ∈ maximalIdeal (padicAlgClIntegers p) := Ideal.pow_le_self two_ne_zero h
  rw [Valuation.mem_maximalIdeal_iff] at hm
  change ‖algebraMap (padicAlgClIntegers p) (PadicAlgCl p) (integralModel (padicAlgClIntegers p) W).Δ‖ < 1 at hm
  rw [integralModel_Δ_eq,hΔ,hd] at hm
  exact lt_irrefl _ hm

private theorem frey_two_torsion_x_integral (P : (padicFrey t p).Point) (hP : 2 • P = 0) :
    valuation p P.xCoord ≤ 1 := by
  cases P with
  | zero => change valuation p (0 : PadicAlgCl p) ≤ 1; simp
  | some x y h =>
    have hy := (Point.some_add_self_eq_zero_iff h).mp (by simpa only [two_nsmul] using hP)
    have hy' : (2:PadicAlgCl p)*y=0 := by
      simpa [padicFrey,freyCurve,freyModel,WeierstrassCurve.baseChange,evalEval_polynomialY] using hy
    have hzero := (mul_eq_zero.mp hy').resolve_left (by norm_num)
    have he := (equation_iff ..).mp h.1
    simp [padicFrey,freyCurve,freyModel,WeierstrassCurve.baseChange,hzero] at he
    have hf : x*(x-t.a)*(x+t.b) = 0 := by linear_combination -he
    rcases mul_eq_zero.mp hf with h' | h'
    · rcases mul_eq_zero.mp h' with hx | hx
      · simp [hx]
      · rw [Point.xCoord_some,sub_eq_zero.mp hx]
        exact IsUltrametricDist.nnNorm_natCast_le_one _ _
    · have hx : x = -(t.b : PadicAlgCl p) := eq_neg_of_add_eq_zero_left h'
      rw [Point.xCoord_some,hx]
      change ‖-(t.b : PadicAlgCl p)‖₊ ≤ 1
      rw [nnNorm_neg]
      exact IsUltrametricDist.nnNorm_natCast_le_one _ _

private theorem frey_reduction_kernel_no_two_power (n : ℕ)
    (P : (padicFrey t p).nonsingularReduction (valuation p))
    (hP : (2^n : ℕ) • P = 0) (hred : (padicFrey t p).nonsingularReductionHom (valuation p) P = 0) : P = 0 := by
  induction n generalizing P with
  | zero => simpa using hP
  | succ n ih =>
    have hdouble : (2:ℕ) • P = 0 := ih _ (by simpa only [pow_succ,mul_smul] using hP)
      (by rw [map_nsmul, hred, nsmul_zero])
    rcases (nonsingularReductionHom_eq_zero_iff (valuation p) P).mp hred with hp₀ | hx
    · exact Subtype.ext hp₀
    · exact False.elim (hx.not_ge (frey_two_torsion_x_integral t p P.val (congrArg Subtype.val hdouble)))

private theorem frey_reduction_fixed_by_inertia (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (hg : padicDecompositionElement p g ∈ (padicAlgClIntegers p).inertiaSubgroup ℚ_[p])
    (P : (padicFrey t p).Point) :
    Point.reduction (valuation p) (Point.map g.toAlgHom P) = Point.reduction (valuation p) P := by
  let A := padicAlgClIntegers p
  have norm_g (z : PadicAlgCl p) : valuation p (g z) = valuation p z := by
    exact NNReal.eq ((spectralNorm_eq_of_equiv g z).symm)
  have hres (z : PadicAlgCl p) (hz : valuation p z ≤ 1) :
      residue A ⟨g z,show valuation p (g z) ≤ 1 from (norm_g z).trans_le hz⟩ = residue A ⟨z,hz⟩ := by
    exact (ValuationSubring.mem_inertiaSubgroup_iff _ _).mp hg ⟨z,hz⟩
  cases P with
  | zero => rfl
  | some x y hn =>
    rw [Point.map_some]
    by_cases hx : valuation p x ≤ 1
    · rw [Point.reduction_some_of_valuation_le_one _ _ ((norm_g x).symm ▸ hx),
        Point.reduction_some_of_valuation_le_one _ _ hx]
      simp only [AlgEquiv.coe_toAlgHom]
      rw [hres x hx,hres y (valuation_y_le_one_of_valuation_x_le_one (valuation p) hn.1 hx)]
    · rw [Point.reduction_some_of_one_lt _ _ (by simpa only [AlgEquiv.coe_toAlgHom,norm_g] using lt_of_not_ge hx),
        Point.reduction_some_of_one_lt _ _ (lt_of_not_ge hx)]

/-- At any odd prime of good reduction every absolute inertia element fixes every
geometric two-power torsion point of the Frey curve. -/
theorem frey_twoPower_torsion_unramified_of_good (hp₂ : p ≠ 2) (hgood : ¬p ∣ t.a*t.b*t.c)
    (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (hg : padicDecompositionElement p g ∈ (padicAlgClIntegers p).inertiaSubgroup ℚ_[p])
    (n : ℕ) (P : ((freyCurve t).val.baseChange (PadicAlgCl p)).toAffine.Point) (hP : (2^n:ℕ) • P = 0) :
    Point.map g.toAlgHom P = P := by
  let W := padicFrey t p
  let lift (x : W.Point) : W.nonsingularReduction (valuation p) :=
    ⟨x,frey_full_nonsingular_reduction t p hp₂ hgood ▸ AddSubgroup.mem_top x⟩
  let u := lift (Point.map g.toAlgHom P)
  let v := lift P
  let R := W.nonsingularReductionHom (valuation p)
  have hred : R u = R v := by
    apply (Projective.Point.toAffineAddEquiv _).symm.injective
    apply Projective.Point.ext
    simp only [Projective.Point.toAffineAddEquiv_symm_apply,nonsingularReductionHom_toProjective_point,R]
    exact frey_reduction_fixed_by_inertia t p g hg P
  have hzero : u-v=0 := frey_reduction_kernel_no_two_power t p n _ (by
    apply Subtype.ext
    change (2^n:ℕ) • (Point.map g.toAlgHom P-P) = 0
    rw [nsmul_sub,←map_nsmul,hP,map_zero,sub_zero]) (by rw [map_sub,sub_eq_zero]; exact hred)
  exact congrArg Subtype.val (sub_eq_zero.mp hzero)

/-- At an odd good prime the complete rational two-adic Tate symmetric square
is unramified. -/
theorem frey_symmetricSquare_unramified_of_good (hp₂ : p ≠ 2) (hgood : ¬p ∣ t.a*t.b*t.c) :
    FreyTateSymmetricSquareUnramified t p := by
  intro g hg v _
  let f : (padicFrey t p).Point →+ (padicFrey t p).Point := Point.map g.toAlgHom
  have hid : twoAdicTateLinearMap f = LinearMap.id := by
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    exact funext (fun j => frey_twoPower_torsion_unramified_of_good t p hp₂ hgood g hg j (s.val j)
      (twoAdicTateModule_killed s j))
  change twoAdicTateSymmetricMap f v = v
  simp [twoAdicTateSymmetricMap,hid,LinearMap.baseChange_id]

/-- The finite-dimensional tame Artin exponent vanishes at every odd good prime. -/
theorem freySymmetricSquareTameExponent_eq_zero_of_good (hp₂ : p ≠ 2) (hgood : ¬p ∣ t.a*t.b*t.c) :
    freySymmetricSquareTameExponent t p = 0 := by
  have h := frey_symmetricSquare_unramified_of_good t p hp₂ hgood
  have he : freySymmetricSquareInertiaInvariants t p = ⊤ := top_unique fun v _ g hg => h g hg v.val v.property
  unfold freySymmetricSquareTameExponent
  rw [he]
  exact Module.finrank_zero_of_subsingleton

/-- Precisely the odd primes dividing abc contribute to the tame part of the
symmetric-square conductor of the Frey curve. -/
theorem freySymmetricSquareTameExponent_pos_iff (hp₂ : p ≠ 2) :
    0 < freySymmetricSquareTameExponent t p ↔ p ∣ t.a*t.b*t.c := by
  refine ⟨fun h => by_contra (fun hn => h.ne' (freySymmetricSquareTameExponent_eq_zero_of_good t p hp₂ hn)),
    freySymmetricSquareTameExponent_pos t p hp₂⟩

end
end AbcLFunctions
