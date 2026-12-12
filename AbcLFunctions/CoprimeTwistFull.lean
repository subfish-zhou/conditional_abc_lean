import AbcLFunctions.ReflectedEulerProducts
import AbcLFunctions.CoprimeEulerHalfPlane
import AbcLFunctions.CoprimeEulerReflection
import AbcLFunctions.CoprimeTwistExact
import AbcLFunctions.FreyDyadicTwistSign

namespace AbcLFunctions
open DirichletSide UpperHalfPlane
open scoped MatrixGroups ModularForm

/-- Reflection and the inverse-root bound identify the two removed Euler products,
including in classes where the twist is nonsplit at a prime dividing twice the level. -/
theorem omittedProducts_eq_of_reflection {q : ℕ} (χ : DirichletCharacter ℂ q)
    (E W : RationalCurve) (M : ℕ) (c : ℂ) (k : ℝ)
    (href : ∀ z : ℂ, 3/4 < z.re → z.re < 5/4 →
      characterOmittedFactors χ E M z * rationalOmittedPolynomialProduct W M (2-z) =
      c * Complex.exp ((k:ℂ)*(z-1)) * rationalOmittedPolynomialProduct W M z *
        characterOmittedFactors χ E M (2-z)) :
    characterOmittedFactors χ E M = rationalOmittedPolynomialProduct W M := by
  obtain ⟨lA,uA,hA,hAb⟩ := characterOmittedFactors_halfPlane_bounds χ E M
  obtain ⟨lB,uB,hB,hBb⟩ := rationalOmittedPolynomialProduct_halfPlane_bounds W M
  have hr {z : ℂ} (hz : 1 ≤ z.re) : 3/4 ≤ z.re := by linarith
  apply reflected_euler_products_eq (characterOmittedFactors_differentiable χ E M)
    (rationalOmittedPolynomialProduct_differentiable W M)
    (fun z hz => norm_pos_iff.mp (hA.trans_le (hAb z hz.le).1))
    (fun z hz => norm_pos_iff.mp (hB.trans_le (hBb z hz.le).1))
    _ _ (characterOmittedFactors_tendsto_one χ E M) (rationalOmittedPolynomialProduct_tendsto_one W M)
    c k href
  · refine ⟨uA / lB, fun z hz => ?_⟩
    rw [norm_div]
    exact div_le_div₀ ((norm_nonneg _).trans (hAb z (hr hz)).2) (hAb z (hr hz)).2 hB (hBb z (hr hz)).1
  · refine ⟨uB / lA, fun z hz => ?_⟩
    rw [norm_div]
    exact div_le_div₀ ((norm_nonneg _).trans (hBb z (hr hz)).2) (hBb z (hr hz)).2 hA (hAb z (hr hz)).1

private theorem reflected_parameters {B : ℂ → ℂ} (c : ℂ) (k : ℝ)
    (hn : ∀ z : ℂ, 3/4 ≤ z.re → B z ≠ 0)
    (he : ∀ z : ℂ, B z * B (2-z) = c * Complex.exp ((k:ℂ)*(z-1)) * B z * B (2-z)) :
    c = 1 ∧ k = 0 := by
  have ident (z : ℂ) (hz : 3/4 ≤ z.re) (hu : z.re ≤ 5/4) :
      c * Complex.exp ((k:ℂ)*(z-1)) = 1 := by
    have hw : 3/4 ≤ (2-z).re := by rw [Complex.sub_re]; norm_num; linarith
    apply mul_right_cancel₀ (mul_ne_zero (hn z hz) (hn (2-z) hw))
    rw [one_mul, ← mul_assoc]
    exact (he z).symm
  have hc : c = 1 := by simpa using ident 1 (by norm_num) (by norm_num)
  refine ⟨hc,?_⟩
  let x : ℝ := 9/8
  have hu := congrArg norm (ident (x : ℂ) (by norm_num [x]) (by norm_num [x]))
  rw [hc,one_mul,norm_one,Complex.norm_exp,← Real.exp_zero,Real.exp_eq_exp] at hu
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,Complex.one_re,
    zero_mul,sub_zero] at hu
  dsimp [x] at hu
  linarith

/-- For any coprime odd fundamental twist the complete finite products match
as functions of the complex variable. -/
theorem coprime_twist_omitted_products_eq (F : TateLevelFrickeForms) (E : RationalCurve)
    {D : ℤ} (h4 : D % 4 = 1) (hS : Squarefree D.natAbs)
    (hc : D.natAbs.Coprime (2*curveAlgorithmicConductor E)) :
    characterOmittedFactors (squarefreeJacobiChar D.natAbs) E (2*curveAlgorithmicConductor E) =
      rationalOmittedPolynomialProduct (twistAt E D) (2*curveAlgorithmicConductor E) :=
  omittedProducts_eq_of_reflection _ _ _ _ _ _ (fun z _ _ => coprime_euler_reflection F E h4 hS hc z)

/-- The exact conductor and Fricke eigenvalue, including nonsplit classes at bad primes. -/
theorem coprime_twist_conductor_and_eigenvalue (F : TateLevelFrickeForms) (E : RationalCurve)
    {D : ℤ} (h4 : D % 4 = 1) (hS : Squarefree D.natAbs)
    (hc : D.natAbs.Coprime (2*curveAlgorithmicConductor E)) :
    let N := curveAlgorithmicConductor E
    let d := D.natAbs
    let W := twistAt E D
    curveAlgorithmicConductor W = N*d^2 ∧
      F.eigenvalue W = F.eigenvalue E * squarefreeJacobiChar d (-(N:ZMod d)) := by
  let N := curveAlgorithmicConductor E
  let W := twistAt E D
  let d := D.natAbs
  let M := N*d^2
  let Q := curveAlgorithmicConductor W
  let χ := squarefreeJacobiChar d
  let B := rationalOmittedPolynomialProduct W (2*N)
  let c := F.eigenvalue E * χ (-(N:ZMod d)) / F.eigenvalue W
  let k := Real.log M - Real.log Q
  have heq := coprime_twist_omitted_products_eq F E h4 hS hc
  have he (z : ℂ) : B z * B (2-z) = c * Complex.exp ((k:ℂ)*(z-1))*B z*B (2-z) := by
    have h := coprime_euler_reflection F E h4 hS hc z
    rw [heq] at h
    exact h
  obtain ⟨hroot,hlevel⟩ := reflected_parameters c k (fun z hz =>
    rationalOmittedPolynomialProduct_ne_zero_of_hasse finiteFieldHasseBound W (2*N)
      (show 1/2 < z.re by linarith)) he
  have hM : 0 < M := Nat.mul_pos (Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero E))
    (pow_pos (Nat.pos_of_ne_zero hS.ne_zero) 2)
  have hQ : 0 < Q := Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero W)
  have hlog : Real.log (M:ℝ) = Real.log (Q:ℝ) := sub_eq_zero.mp hlevel
  have hnat := congrArg Real.exp hlog
  rw [Real.exp_log (Nat.cast_pos.mpr hM),Real.exp_log (Nat.cast_pos.mpr hQ)] at hnat
  have hev : ‖F.eigenvalue W‖ = 1 := F.bsdFrickeForms.norm_eigenvalue W
  refine ⟨?_,((div_eq_one_iff_eq (norm_ne_zero_iff.mp (hev.trans_ne one_ne_zero))).mp hroot).symm⟩
  exact_mod_cast hnat.symm

/-- The full twist central-value formula used in §4.2, with its signed root
number and exponential smoothing, for every coprime odd fundamental discriminant. -/
theorem twistAt_central_series_of_coprime (F : TateLevelFrickeForms) (E : RationalCurve)
    {D : ℤ} (h4 : D % 4 = 1) (hS : Squarefree D.natAbs)
    (hc : D.natAbs.Coprime (2*curveAlgorithmicConductor E)) :
    let N := curveAlgorithmicConductor E
    let d := D.natAbs
    let χ := squarefreeJacobiChar d
    F.bsdInvariants.lFunction (twistAt E D) 1 =
      (1 - F.eigenvalue E * χ (-(N : ZMod d))) * ∑' n : ℕ,
        χ (n : ZMod d) * (E.val.LFunction n : ℂ) / n *
          (Real.exp (-(2 * Real.pi / Real.sqrt (N * d ^ 2 : ℕ)) * n) : ℝ) := by
  dsimp only
  have he := twistAt_central_series_with_euler_ratio F E h4 hS hc
  dsimp only at he
  rw [coprime_twist_omitted_products_eq F E h4 hS hc,
    div_self (rationalOmittedPolynomialProduct_ne_zero_of_hasse finiteFieldHasseBound
      (twistAt E D) (2*curveAlgorithmicConductor E) (z := 1) (by norm_num)), mul_one] at he
  exact he

/-- Section 4.2 written with the positive Jacobi denominator d used by the
quadratic large sieve. Both congruence classes modulo four are included. -/
theorem frey_auxiliary_exact_jacobi_series (F : TateLevelFrickeForms) (t : AbcTriple)
    {κ : ℤ} (hκ : SquarefreeTwist κ) (hs : κ.natAbs ∣ 2*curveAlgorithmicConductor (freyCurve t))
    {d : ℕ} (hd : Squarefree d) (hc : d.Coprime (2*curveAlgorithmicConductor (freyCurve t))) :
    let W := twistAt (freyCurve t) κ
    let V := twistAt (freyCurve t) (κ*jacobiSym (-1) d)
    let Q := curveAlgorithmicConductor V
    F.bsdInvariants.lFunction (twistAt W (d:ℤ)) 1 =
      (1 - F.eigenvalue (twistAt W (d:ℤ))) * ∑' n : ℕ,
        (jacobiSym (n:ℤ) d : ℂ) * (V.val.LFunction n : ℂ) / n *
          (Real.exp (-(2 * Real.pi / Real.sqrt (Q * d ^ 2 : ℕ)) * n) : ℝ) := by
  let W := twistAt (freyCurve t) κ
  let V := twistAt (freyCurve t) (κ*jacobiSym (-1) d)
  let D := jacobiSym (-1) d * (d:ℤ)
  have hodd := Nat.coprime_two_right.mp (Nat.coprime_mul_iff_right.mp hc).1
  obtain ⟨_,h4,ha,_⟩ := dyadicTwistSign_spec hodd
  change D % 4 = 1 at h4
  change D.natAbs = d at ha
  have hswap : twistAt V D = twistAt W (d:ℤ) := (freyDyadicTwistSign t hκ hodd).1
  have hsD : Squarefree D.natAbs := ha ▸ hd
  have hcD : D.natAbs.Coprime (2*curveAlgorithmicConductor V) := ha ▸ freyDyadicTwistSign_coprime t hκ hs hc
  have h := twistAt_central_series_of_coprime F V h4 hsD hcD
  have hroot := (coprime_twist_conductor_and_eigenvalue F V h4 hsD hcD).2
  dsimp only at h hroot
  rw [← hroot,hswap,ha] at h
  have hχ (n : ℕ) : squarefreeJacobiChar d (n:ZMod d) = (jacobiSym (n:ℤ) d : ℂ) := by
    rw [← Int.cast_natCast, squarefreeJacobiChar_intCast hd]
  simpa only [hχ] using h

/-- The width-one character twist and the actual curve have the same entire
L-function, including for nonsplit omitted primes. -/
theorem frickeTwistForm_eq_of_coprime (F : TateLevelFrickeForms) (E : RationalCurve)
    {D : ℤ} (h4 : D % 4 = 1) (hS : Squarefree D.natAbs)
    (hc : D.natAbs.Coprime (2*curveAlgorithmicConductor E))
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] [Γ.HasDetOne]
    (hw : Γ.strictWidthInfty = 1) (g : CuspForm Γ 2) (hg : ∀ n : ℕ, (qExpansion 1 g).coeff n =
      squarefreeJacobiChar D.natAbs (n : ZMod D.natAbs) * (qExpansion 1 (F.form E)).coeff n) :
    F.bsdInvariants.lFunction (twistAt E D) = ModularForm.L (by decide : (0:ℤ)<2) g := by
  let I := F.bsdInvariants
  let W := twistAt E D
  let M := 2*I.conductor E
  let χ := squarefreeJacobiChar D.natAbs
  have hD : D ≠ 0 := by omega
  have hM : M ≠ 0 := mul_ne_zero (by decide) (I.conductor_pos E).ne'
  have eid := characterTwist_eq_incomplete χ I E hD hS hM (dvd_mul_right 2 _)
    (rationalPlaceGoodAt_of_algorithmicConductor_dvd E (F.conductor_dvd_twice E)) (fun p hp hpM => by
      have ht : p ≠ 2 := by rintro rfl; exact Nat.prime_two.coprime_iff_not_dvd.mp hpM (dvd_mul_right 2 _)
      simpa only [χ,oddDiscriminantLocalSymbol,ite_eq_right ht] using signedJacobi_prime h4 hS hp)
    _ (CuspForm.differentiable_L (by decide : (0:ℤ)<2) g) (B := 2) (fun z hz => by
      have hq := CuspForm.LSeries_qExpansion_coeff_eq (by decide : (0:ℤ)<2) g (s := z) (by norm_num; exact hz)
      simpa only [χ,hw,Complex.ofReal_one,Complex.one_cpow,one_mul,hg,F.coeff_eq] using hq.symm)
  have he : characterOmittedFactors χ E M = rationalOmittedPolynomialProduct W M :=
    coprime_twist_omitted_products_eq F E h4 hS hc
  apply entire_eq_of_eq_rightHalfPlane (I.lFunction_entire W) (CuspForm.differentiable_L _ g) 1
  intro z hz
  have h := congrFun eid z
  change _ * characterOmittedFactors χ E M z = _ * rationalOmittedPolynomialProduct W M z at h
  rw [he] at h
  exact mul_right_cancel₀ (rationalOmittedPolynomialProduct_ne_zero_of_hasse finiteFieldHasseBound W M
    (show 1/2 < z.re by linarith)) h.symm

end AbcLFunctions





