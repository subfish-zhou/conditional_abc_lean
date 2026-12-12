import AbcLFunctions.LocalSquareClassEuler
import AbcLFunctions.FrickeTwistFormOrder
import AbcLFunctions.FrickeTwistForm
import AbcLFunctions.WidthOneCentralSeries

namespace AbcLFunctions

open WeierstrassCurve DirichletSide UpperHalfPlane
open IsDedekindDomain.HeightOneSpectrum
open scoped MatrixGroups ModularForm

noncomputable section

/-- At a place where the discriminant is a local square, twisting preserves the full Euler factor. -/
theorem rationalPlacePolynomial_twistAt_of_isSquare (E : RationalCurve) {D : ℤ}
    (hD : D ≠ 0) (v : RationalEulerPlace) (hs : IsSquare (D : v.adicCompletion ℚ)) :
    rationalPlacePolynomial (twistAt E D) v = rationalPlacePolynomial E v := by
  let K := v.adicCompletion ℚ
  let R := v.adicCompletionIntegers ℚ
  let _ : Algebra ℚ K := instAlgebraAdicCompletion (NumberField.RingOfIntegers ℚ) ℚ v
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  let _ : E.val.IsElliptic := E.property
  rw [rationalPlacePolynomial_twistAt_eq_of_ratio_isSquare E hD one_ne_zero v
    (by simpa using hs), twistAt_of_ne_zero E one_ne_zero]
  change ((completedSquareTwist E.val (1 : ℤ)).baseChange K).localPolynomial R = _
  rw [baseChange, completedSquareTwist_map, Int.cast_one, map_one,
    completedSquareTwist_one _ (by norm_num), localPolynomial_smul_of_elliptic]
  rfl

private theorem padic_isSquare_at_two {D : ℤ} (h8 : D ≡ 1 [ZMOD 8])
    {p : ℕ} [Fact p.Prime] (hp : p = 2) : IsSquare (D : ℚ_[p]) := by
  subst p
  exact padicTwo_isSquare_intCast_of_eight_dvd_sub_one h8.symm.dvd

private theorem localSquare_and_character_one {D : ℤ} (h8 : D ≡ 1 [ZMOD 8])
    (hS : Squarefree D.natAbs) (v : RationalEulerPlace)
    (hodd : rationalPlacePrime v ≠ 2 → jacobiSym D (rationalPlacePrime v) = 1) :
    IsSquare (D : v.adicCompletion ℚ) ∧
      squarefreeJacobiChar D.natAbs (rationalPlacePrime v : ZMod D.natAbs) = 1 := by
  let p := rationalPlacePrime v
  let _ : Fact p.Prime := ⟨rationalPlacePrime_prime v⟩
  have h4 : D % 4 = 1 := h8.of_dvd (by decide : (4 : ℤ) ∣ 8)
  have hs : IsSquare (D : ℚ_[p]) := by
    by_cases ht : p = 2
    · exact padic_isSquare_at_two h8 ht
    · have hL : legendreSym p D = 1 := by
        rw [jacobiSym.legendreSym.to_jacobiSym]; exact hodd ht
      have hn : (D : ZMod p) ≠ 0 := fun h => by
        rw [(legendreSym.eq_zero_iff p D).mpr h] at hL
        exact zero_ne_one hL
      obtain ⟨u,hu⟩ := (legendreSym.eq_one_iff p hn).mp hL
      refine padic_isSquare_intCast_of_congr_square ht
        (fun h => hn ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h)) (k := (u.val : ℤ)) ?_
      apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
      simpa [pow_two] using hu.symm
  let _ : Algebra ℚ (v.adicCompletion ℚ) :=
    instAlgebraAdicCompletion (NumberField.RingOfIntegers ℚ) ℚ v
  let e := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).symm.toRingEquiv
  refine ⟨by simpa only [map_intCast] using hs.map e, ?_⟩
  rw [signedJacobi_prime h4 hS (rationalPlacePrime_prime v)]
  by_cases ht : rationalPlacePrime v = 2
  · have hZ : (D : ZMod 8) = 1 := by
      simpa using (ZMod.intCast_eq_intCast_iff _ _ 8).mpr h8
    simp [oddDiscriminantLocalSymbol,ht,hZ]
  · simp [oddDiscriminantLocalSymbol,ht,hodd ht]

/-- Exact equality on the whole plane in the classes splitting at two and all odd omitted primes. -/
theorem frickeTwistForm_eq_of_split_bad_places (F : TateLevelFrickeForms)
    (E : RationalCurve) {D : ℤ} (h8 : D ≡ 1 [ZMOD 8]) (hS : Squarefree D.natAbs)
    (hsplit : ∀ p ∈ (curveAlgorithmicConductor E).primeFactors, p ≠ 2 → jacobiSym D p = 1)
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] [Γ.HasDetOne] (hw : Γ.strictWidthInfty = 1)
    (g : CuspForm Γ 2) (hg : ∀ n : ℕ, (qExpansion 1 g).coeff n =
      squarefreeJacobiChar D.natAbs (n : ZMod D.natAbs) * (qExpansion 1 (F.form E)).coeff n) :
    F.bsdInvariants.lFunction (twistAt E D) = ModularForm.L (by decide : (0 : ℤ) < 2) g := by
  let I := F.bsdInvariants
  let M := 2 * I.conductor E
  let χ := squarefreeJacobiChar D.natAbs
  let W := twistAt E D
  have h4 : D % 4 = 1 := h8.of_dvd (by decide : (4 : ℤ) ∣ 8)
  have hD : D ≠ 0 := by omega
  have hM : M ≠ 0 := (Nat.mul_pos (by decide : 0 < 2) (I.conductor_pos E)).ne'
  have hid := characterTwist_eq_incomplete χ I E hD hS hM (dvd_mul_right 2 _)
    (rationalPlaceGoodAt_of_algorithmicConductor_dvd E (F.conductor_dvd_twice E)) (fun p hp hc => by
      have ht : p ≠ 2 := by rintro rfl; exact Nat.prime_two.coprime_iff_not_dvd.mp hc (dvd_mul_right 2 _)
      simpa only [χ,oddDiscriminantLocalSymbol,ite_eq_right ht] using signedJacobi_prime h4 hS hp)
    _ (CuspForm.differentiable_L (by decide : (0:ℤ)<2) g) (B := 2) (fun z hz => by
      have hq := CuspForm.LSeries_qExpansion_coeff_eq (by decide : (0:ℤ)<2) g (s := z) (by norm_num; exact hz)
      simpa only [χ,hw,Complex.ofReal_one,Complex.one_cpow,one_mul,hg,F.coeff_eq] using hq.symm)
  apply entire_eq_of_eq_rightHalfPlane (I.lFunction_entire W)
    (CuspForm.differentiable_L (by decide : (0:ℤ)<2) g) 2
  intro z hz
  have hfac : characterOmittedFactors χ E M z = rationalOmittedPolynomialProduct W M z := by
    apply Finset.prod_congr rfl
    intro v hv
    let p := rationalPlacePrime v
    have hp := rationalPlacePrime_prime v
    have hvM := Nat.dvd_of_mem_primeFactors (mem_rationalOmittedPlaces.mp hv)
    obtain ⟨hsq, hχ⟩ := localSquare_and_character_one h8 hS v (fun h => by
      have hN := (hp.dvd_mul.mp hvM).resolve_left
        (fun hh => h ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh))
      exact hsplit p (hp.mem_primeFactors hN (I.conductor_pos E).ne') h)
    rw [show rationalPlacePolynomial W v = _ from rationalPlacePolynomial_twistAt_of_isSquare E hD v hsq]
    simp only [χ, hχ, one_mul]
  have hval := congrFun hid z
  change _ * characterOmittedFactors χ E M z = I.lFunction W z * rationalOmittedPolynomialProduct W M z at hval
  rw [hfac] at hval
  exact mul_right_cancel₀ (rationalOmittedPolynomialProduct_ne_zero_of_hasse finiteFieldHasseBound W M
    (by linarith : 1 / 2 < z.re)) hval.symm

/-- The signed fundamental twist's actual central value, including every Euler factor,
in the residue classes splitting at all omitted places. -/
theorem twistAt_central_series_of_split_bad_places (F : TateLevelFrickeForms)
    (E : RationalCurve) {D : ℤ} (h8 : D ≡ 1 [ZMOD 8]) (hS : Squarefree D.natAbs)
    (hsplit : ∀ p ∈ (curveAlgorithmicConductor E).primeFactors, p ≠ 2 → jacobiSym D p = 1) :
    let N := curveAlgorithmicConductor E
    let d := D.natAbs
    let χ := squarefreeJacobiChar d
    F.bsdInvariants.lFunction (twistAt E D) 1 =
      (1 - F.eigenvalue E * χ (-(N : ZMod d))) * ∑' n : ℕ,
        χ (n : ZMod d) * (E.val.LFunction n : ℂ) / n *
          (Real.exp (-(2 * Real.pi / Real.sqrt (N * d ^ 2 : ℕ)) * n) : ℝ) := by
  dsimp only
  let N := curveAlgorithmicConductor E
  let d := D.natAbs
  let χ := squarefreeJacobiChar d
  let : NeZero N := ⟨curveAlgorithmicConductor_ne_zero E⟩
  let : NeZero d := ⟨hS.ne_zero⟩
  have hDtwo : ¬ (2 : ℤ) ∣ D := by
    have h := h8.of_dvd (by decide : (2 : ℤ) ∣ 8)
    change D % 2 = 1 % 2 at h
    omega
  have hodd : Odd d := Nat.odd_iff.mpr (by
    have : ¬2 ∣ D.natAbs := fun h => hDtwo (Int.natCast_dvd.mpr h)
    dsimp [d]; omega)
  have hcop : N.Coprime d := by
    apply Nat.coprime_of_dvd
    intro p hp hN hd
    by_cases htwo : p = 2
    · subst p
      exact hDtwo (Int.natCast_dvd.mpr hd)
    let _ : Fact p.Prime := ⟨hp⟩
    have hj := hsplit p (hp.mem_primeFactors hN (curveAlgorithmicConductor_ne_zero E)) htwo
    rw [← jacobiSym.legendreSym.to_jacobiSym, (legendreSym.eq_zero_iff p D).mpr
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hd))] at hj
    exact zero_ne_one hj
  obtain ⟨Γ,hΓ,dΓ,hw,g,hg,hgW⟩ := exists_quadraticTwist_frickeForm (N := N)
    hcop χ (squarefreeJacobiChar_isPrimitive hS hodd) (squarefreeJacobiChar_quadratic d)
    (F.form E) (F.eigenvalue E) (F.fricke_eq E)
  let := hΓ
  let := dΓ
  have hcoeff (n : ℕ) (hn : n ≠ 0) : ‖(qExpansion 1 g).coeff n‖ ≤ (n:ℝ)^3 := by
    rw [hg,F.coeff_eq,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
      (norm_rationalLFunction_le_cube E hn)
  rw [frickeTwistForm_eq_of_split_bad_places F E h8 hS hsplit hw g hg,
    widthOne_centralValue_eq_smoothed_series g hw _ hgW hcoeff]
  simp only [hg, F.coeff_eq, χ, d, N]

/-- For every coprime odd fundamental discriminant, the correction between the
actual central value and the smooth character sum is an explicit finite Euler quotient. -/
theorem twistAt_central_series_with_euler_ratio (F : TateLevelFrickeForms)
    (E : RationalCurve) {D : ℤ} (h4 : D % 4 = 1) (hS : Squarefree D.natAbs)
    (hc : D.natAbs.Coprime (2 * curveAlgorithmicConductor E)) :
    let N := curveAlgorithmicConductor E
    let d := D.natAbs
    let χ := squarefreeJacobiChar d
    let W := twistAt E D
    F.bsdInvariants.lFunction W 1 =
      (1 - F.eigenvalue E * χ (-(N : ZMod d))) *
      (∑' n : ℕ, χ (n : ZMod d) * (E.val.LFunction n : ℂ) / n *
        (Real.exp (-(2 * Real.pi / Real.sqrt (N * d ^ 2 : ℕ)) * n) : ℝ)) *
      (characterOmittedFactors χ E (2*N) 1 / rationalOmittedPolynomialProduct W (2*N) 1) := by
  dsimp only
  let N := curveAlgorithmicConductor E
  let d := D.natAbs
  let χ := squarefreeJacobiChar d
  let W := twistAt E D
  let I := F.bsdInvariants
  let : NeZero N := ⟨curveAlgorithmicConductor_ne_zero E⟩
  let : NeZero d := ⟨hS.ne_zero⟩
  have hcop : N.Coprime d := (Nat.coprime_mul_iff_right.mp hc).2.symm
  have hodd : Odd d := Nat.coprime_two_right.mp (Nat.coprime_mul_iff_right.mp hc).1
  obtain ⟨Γ,hΓ,dΓ,hw,g,hg,hgW⟩ := exists_quadraticTwist_frickeForm (N := N)
    hcop χ (squarefreeJacobiChar_isPrimitive hS hodd) (squarefreeJacobiChar_quadratic d)
    (F.form E) (F.eigenvalue E) (F.fricke_eq E)
  let := hΓ
  let := dΓ
  have hcoeff (n : ℕ) (hn : n ≠ 0) : ‖(qExpansion 1 g).coeff n‖ ≤ (n:ℝ)^3 := by
    rw [hg,F.coeff_eq,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
      (norm_rationalLFunction_le_cube E hn)
  have hD : D ≠ 0 := by omega
  have hM : 2*N ≠ 0 := mul_ne_zero (by decide) (NeZero.ne N)
  have hid := characterTwist_eq_incomplete χ I E hD hS hM (dvd_mul_right 2 _)
    (rationalPlaceGoodAt_of_algorithmicConductor_dvd E (F.conductor_dvd_twice E)) (fun p hp hpM => by
      have ht : p ≠ 2 := by rintro rfl; exact Nat.prime_two.coprime_iff_not_dvd.mp hpM (dvd_mul_right 2 _)
      simpa only [χ,oddDiscriminantLocalSymbol,ite_eq_right ht] using signedJacobi_prime h4 hS hp)
    _ (CuspForm.differentiable_L (by decide : (0:ℤ)<2) g) (B := 2) (fun z hz => by
      have hq := CuspForm.LSeries_qExpansion_coeff_eq (by decide : (0:ℤ)<2) g (s := z) (by norm_num; exact hz)
      simpa only [χ,hw,Complex.ofReal_one,Complex.one_cpow,one_mul,hg,F.coeff_eq] using hq.symm)
  have hval := congrFun hid 1
  have hquot : I.lFunction W 1 = ModularForm.L (by decide : (0:ℤ)<2) g 1 *
      (characterOmittedFactors χ E (2*N) 1 / rationalOmittedPolynomialProduct W (2*N) 1) := by
    rw [← mul_div_assoc,eq_div_iff (rationalOmittedPolynomialProduct_ne_zero_of_hasse
      finiteFieldHasseBound W (2*N) (z := 1) (by norm_num))]
    exact hval.symm
  rw [show F.bsdInvariants.lFunction (twistAt E D) 1 = _ from hquot,
    widthOne_centralValue_eq_smoothed_series g hw _ hgW hcoeff]
  simp only [hg, F.coeff_eq, χ, d, N, W]

/-- In every root-number-minus-one class the actual central value vanishes,
including nonsplit classes at the primes dividing twice the level. -/
theorem twistAt_central_zero_of_twist_eigenvalue_one (F : TateLevelFrickeForms)
    (E : RationalCurve) {D : ℤ} (h4 : D % 4 = 1) (hS : Squarefree D.natAbs)
    (hc : D.natAbs.Coprime (2 * curveAlgorithmicConductor E))
    (hη : F.eigenvalue E * squarefreeJacobiChar D.natAbs
      (-(curveAlgorithmicConductor E : ZMod D.natAbs)) = 1) :
    F.bsdInvariants.lFunction (twistAt E D) 1 = 0 := by
  simpa only [hη, sub_self, zero_mul] using
    twistAt_central_series_with_euler_ratio F E h4 hS hc

end
end AbcLFunctions
