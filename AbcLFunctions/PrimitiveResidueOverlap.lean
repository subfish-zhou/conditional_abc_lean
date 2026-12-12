import AbcLFunctions.SeriesOverlap
import AbcLFunctions.CanonicalSeries
import AbcLFunctions.ActualDirichletResidue
import AbcLFunctions.HasseSatakeVerified
import CanonicalReductionBridge
import PrimitiveJacobiTwist

/-! The primitive Dirichlet rows continue the signed elliptic columns to their first pole. -/

namespace AbcLFunctions.DirichletSide

open Filter
open scoped BigOperators Topology

noncomputable section

private instance {m : ℕ} [NeZero m] (n : ℕ) : NeZero (m * squarefreePart n) :=
  ⟨mul_ne_zero (NeZero.ne m) (squarefree_squarefreePart n).ne_zero⟩

private instance {m : ℕ} [NeZero m] (ψ : DirichletCharacter ℂ m) (n : ℕ) :
    NeZero (ψ.conductor * squarefreePart n) :=
  ⟨mul_ne_zero ψ.conductor_ne_zero (squarefree_squarefreePart n).ne_zero⟩

theorem coprime_residueClassModulus_iff {I : CurveInvariants} (E : RationalCurve) (r : ℕ) :
    r.Coprime (residueClassModulus I E) ↔ r.Coprime (2 * I.conductor E) := by
  refine ⟨fun h => ?_, coprime_residueClassModulus E⟩
  by_contra hr
  obtain ⟨p,hp,hpr,hpB⟩ := Nat.Prime.not_coprime_iff_dvd.mp hr
  have hpm : p ∣ residueClassModulus I E := by
    unfold residueClassModulus
    by_cases he : p = 2
    · exact dvd_mul_of_dvd_left (by simp [he]) _
    have hN : p ∣ I.conductor E := (hp.dvd_mul.mp hpB).resolve_left
      (fun h₂ => he ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h₂))
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id
      (Finset.mem_erase.mpr ⟨he, hp.mem_primeFactors hN (I.conductor_pos E).ne'⟩)) _
  exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpr,hpm⟩ h

private theorem liftedCharacter_apply {q B : ℕ} (χ : DirichletCharacter ℂ q) (a : ℕ) :
    (DirichletCharacter.changeLevel (dvd_mul_right q B) χ) (a : ZMod (q * B)) =
      if a.Coprime B then χ (a : ZMod q) else 0 := by
  by_cases hab : a.Coprime B
  · rw [ite_eq_left hab]
    by_cases haq : a.Coprime q
    · simpa only [Int.cast_natCast] using DirichletCharacter.changeLevel_eq_cast_of_dvd' χ
        (dvd_mul_right q B) (Nat.isCoprime_iff_coprime.mpr (haq.mul_right hab))
    · have hu : ¬ IsUnit (a : ZMod (q * B)) := fun h => haq
        ((Nat.coprime_mul_iff_right.mp ((ZMod.isUnit_iff_coprime _ _).mp h)).1)
      rw [MulChar.map_nonunit _ hu, MulChar.map_nonunit _ ((ZMod.isUnit_iff_coprime _ _).not.mpr haq)]
  · rw [ite_eq_right hab, MulChar.map_nonunit _ (fun h =>
      hab (Nat.coprime_mul_iff_right.mp ((ZMod.isUnit_iff_coprime _ _).mp h)).2)]

/-- Enlarging the level to remove the primes in S makes the induced row character
and its conductor-level primitive realization yield the same incomplete L-series. -/
theorem incompleteL_rowJacobi_eq_primitive {I : CurveInvariants} (E : RationalCurve)
    (ψ : DirichletCharacter ℂ (residueClassModulus I E)) (n : ℕ) {w : ℂ} (hw : 1 < w.re) :
    incompleteL (rowJacobiCharacter ψ n) (2 * I.conductor E).primeFactors w =
      incompleteL (primitiveJacobiTwist ψ n) (2 * I.conductor E).primeFactors w := by
  let B := 2 * I.conductor E
  have : NeZero B := ⟨Nat.mul_ne_zero (by decide) (I.conductor_pos E).ne'⟩
  change incompleteL _ B.primeFactors w = incompleteL _ B.primeFactors w
  have hw₁ : w ≠ 1 := fun h => by simp [h] at hw
  rw [incompleteL_eq_changeLevel _ hw₁, incompleteL_eq_changeLevel _ hw₁,
    DirichletCharacter.LFunction_eq_LSeries _ hw, DirichletCharacter.LFunction_eq_LSeries _ hw]
  apply LSeries_congr _ w
  intro a _
  by_cases ha : a.Coprime B
  · rw [rowJacobiCharacter_changeLevel_apply ψ n a ha, liftedCharacter_apply, ite_eq_left ha]
    exact (primitiveJacobiTwist_natCast_of_coprime ψ n (coprime_residueClassModulus E ha)).symm
  · simp only [liftedCharacter_apply, ite_eq_right ha]

/-- The character of the sign at the full square-class modulus. -/
def residueSignCharacter (I : CurveInvariants) (E : RationalCurve) (σ : ℤ) :
    DirichletCharacter ℂ (residueClassModulus I E) :=
  DirichletCharacter.changeLevel (four_dvd_residueClassModulus I E) (twistSignSectorCharacter σ)

private theorem residueSignCharacter_quadratic (I : CurveInvariants) (E : RationalCurve) (σ : ℤ) :
    (residueSignCharacter I E σ).IsQuadratic := by
  rw [MulChar.isQuadratic_iff_sq_eq_one, residueSignCharacter, ← map_pow,
    (twistSignSectorCharacter_isQuadratic σ).sq_eq_one, map_one]

private theorem residueSignWeight (I : CurveInvariants) (E : RationalCurve) (σ : ℤ) (n : ℕ) :
    signedRowWeight (2 * I.conductor E) σ n = residueRowCoefficient (residueSignCharacter I E σ) n := by
  unfold signedRowWeight residueRowCoefficient
  by_cases h : n.Coprime (residueClassModulus I E)
  · have hc := (coprime_residueClassModulus_iff E n).mp h
    have hn : n ≠ 0 := by
      intro hz
      have hh := (Nat.coprime_mul_iff_right.mp hc).1
      simp [hz] at hh
    rw [ite_eq_left ⟨hn,hc⟩, ite_eq_left h]
    symm
    simpa only [residueSignCharacter, Int.cast_natCast] using
      DirichletCharacter.changeLevel_eq_cast_of_dvd' (twistSignSectorCharacter σ)
        (four_dvd_residueClassModulus I E) (Nat.isCoprime_iff_coprime.mpr h)
  · rw [ite_eq_right h, ite_eq_right (fun hc => h (coprime_residueClassModulus E hc.2))]

/-- Holomorphic candidate for `(w-1) Z_E^σ(s,w;ψ)`, expressed using primitive rows. -/
def clearedSignedRowSum {I : CurveInvariants} (P : DirichletInputs I) (E : RationalCurve)
    (ψ : DirichletCharacter ℂ (residueClassModulus I E)) (σ : ℤ) (s w : ℂ) : ℂ :=
  ∑' n, regularizedWRow (P.alpha E) (P.beta E) ψ (primitiveJacobiTwist ψ n)
    (2 * I.conductor E).primeFactors (residueRowCoefficient (residueSignCharacter I E σ) n) n s w

/-- The concrete row sum agrees with the original signed elliptic series on the overlap. -/
theorem clearedSignedRowSum_eq_column {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) (ψ : DirichletCharacter ℂ (residueClassModulus I E))
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hgood : ∀ v : RationalEulerPlace, (rationalPlacePrime v).Coprime (2 * I.conductor E) →
      rationalPlaceGoodAt E v)
    {s w : ℂ} (hs : 17 ≤ s.re) (hw : 3 ≤ w.re) :
    clearedSignedRowSum P E ψ σ s w = (w - 1) * ∑' r, signedColumnTerm P E ψ σ s w r := by
  rw [signedColumnSum_eq_wSectorSeries P E ψ hσ hgood hs hw, ← tsum_mul_left]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · simp [hn, regularizedWRow, wSectorTerm, signedRowWeight]
  · rw [regularizedWRow_eq _ _ _ _ _ _ hn _ (show w ≠ 1 by rintro rfl; norm_num at hw),
      residueSignWeight]
    unfold wSectorTerm
    rw [incompleteL_rowJacobi_eq_primitive E ψ n (by linarith)]

/-- For `R ≥ 5` and `Re s ≥ 6R+20`, the disk `|w|<R` contains the pole and an open subset of the
right tube. This constructs a continuation to the pole, with its prescribed value,
from the curve coefficients and the omitted-prime support alone. -/
theorem signedColumn_continuation_at_one {I : CurveInvariants} (E : RationalCurve)
    (hN : curveAlgorithmicConductor E ∣ 2 * I.conductor E)
    (ψ : DirichletCharacter ℂ (residueClassModulus I E)) (hψ : ψ.IsQuadratic)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {R : ℝ} (hR : 5 ≤ R) {s : ℂ} (hs : 6 * R + 20 ≤ s.re) :
    let P := I.dirichletInputs
    let G := clearedSignedRowSum P E ψ σ s
    DifferentiableOn ℂ G {w : ℂ | ‖w‖ < R} ∧
      (∀ w : ℂ, 3 ≤ w.re → G w = (w - 1) * ∑' r, signedColumnTerm P E ψ σ s w r) ∧
      G 1 = if ψ = 1 then (∏ p ∈ (2 * I.conductor E).primeFactors, (1 - (p : ℂ)⁻¹)) *
        symmetricSquareAxisSeries (P.alpha E) (P.beta E) (residueClassModulus I E) s else 0 := by
  let P := I.dirichletInputs
  let m := residueClassModulus I E
  let S := (2 * I.conductor E).primeFactors
  let c := residueRowCoefficient (residueSignCharacter I E σ)
  let χ := primitiveJacobiTwist ψ
  have hm : Even m := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans (four_dvd_residueClassModulus I E))
  have hSat (p : ℕ) (hp : p.Prime) (hpm : p.Coprime m) :=
    P.satake_norm E p hp ((coprime_residueClassModulus_iff E p).mp hpm)
  have hc (n : ℕ) : ‖c n‖ ≤ 1 := by
    dsimp only [c, residueRowCoefficient]
    split
    · exact (residueSignCharacter I E σ).norm_le_one _
    · simp
  have hc' (n : ℕ) (h : c n ≠ 0) : n.Coprime m := by
    by_contra hn
    exact h (ite_eq_right hn)
  have hαβ (n : ℕ) (hn : c n ≠ 0) (p : ℕ) (hp : p ∈ n.primeFactors) :=
    hSat p (Nat.prime_of_mem_primeFactors hp) ((hc' n hn).coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
  obtain ⟨F,hF,hb⟩ := regularizedWRow_normalConvergence_compactStrip_of_support (P.alpha E) (P.beta E)
    ψ (fun n => ψ.conductor * squarefreePart n) (fun _ => inferInstance) χ S
    (fun _ => Nat.prime_of_mem_primeFactors) c hc
    (fun n hn h => primitiveJacobiTwist_isPrimitive ψ hm hn (hc' n h))
    (fun n _ _ => primitiveJacobiTwist_quadratic ψ hψ n)
    (fun n hn p hp => (hαβ n hn p hp).1.le) (fun n hn p hp => (hαβ n hn p hp).2.le)
    (Q := ψ.conductor) (A := R) (T := R) (by positivity) (by linarith) (by linarith)
    (fun n hn => by
      exact_mod_cast Nat.mul_le_mul_left ψ.conductor (Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
        (squarefreePart_dvd n hn)))
  refine ⟨?_, fun w hw => clearedSignedRowSum_eq_column P E ψ hσ
    (rationalPlaceGoodAt_of_algorithmicConductor_dvd E hN) (by linarith) hw, ?_⟩
  · apply Complex.differentiableOn_tsum_of_summable_norm hF
      (fun n => (regularizedWRow_entire (P.alpha E) (P.beta E) ψ (χ n) S
        (fun _ => Nat.prime_of_mem_primeFactors) (c n) n s).differentiableOn)
      (isOpen_lt continuous_norm continuous_const)
    intro n w hw
    exact hb n s w hs hw.le ((Complex.abs_re_le_norm w).trans hw.le)
  · have hvalue := tsum_regularizedWRow_one (P.alpha E) (P.beta E) ψ (residueSignCharacter I E σ)
      (residueSignCharacter_quadratic I E σ) S χ
      (fun n hn hnm => primitiveJacobiTwist_isPrimitive ψ hm hn hnm)
      (fun p hp hc => P.satake_product E p hp ((coprime_residueClassModulus_iff E p).mp hc)) s
    unfold clearedSignedRowSum
    split_ifs with he
    · simpa only [P, χ, S, ite_eq_left he] using hvalue
    · simpa only [P, χ, S, ite_eq_right he] using hvalue

/-- On the right-hand part of the divisor `w=1`, the actual globally continued
series has the unramified symmetric-square residue. The initial half-plane in the
definition of `D` can start arbitrarily far right. -/
theorem DoubleDirichlet_right_axis_residue {I : CurveInvariants} (D : DoubleDirichlet I)
    (E : RationalCurve) (hN : curveAlgorithmicConductor E ∣ 2 * I.conductor E) :
    ∃ B : ℝ, ∀ s : ℂ, B < s.re →
      Tendsto (fun w : ℂ => (w - 1) * D.Z E s w) (𝓝[≠] (1 : ℂ))
        (𝓝 ((∏ p ∈ (2 * I.conductor E).primeFactors, (1 - (p : ℂ)⁻¹)) *
          symmetricSquareAxisSeries (I.dirichletInputs.alpha E) (I.dirichletInputs.beta E)
            (residueClassModulus I E) s)) := by
  let P := I.dirichletInputs
  let m := residueClassModulus I E
  let ψ : DirichletCharacter ℂ m := 1
  have hψ : ψ.IsQuadratic := by
    rw [MulChar.isQuadratic_iff_sq_eq_one]
    exact one_pow _
  let sign (b : Bool) : ℤ := if b then 1 else -1
  have hσ (b : Bool) : sign b = 1 ∨ sign b = -1 := by cases b <;> simp [sign]
  obtain ⟨T,hT⟩ := D.eq_series E
  obtain ⟨H,hH,hreg⟩ := D.regularized_entire E
  let x := max T 5 + 1
  let R := x + 1
  have hxT : T < x := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  have hx5 : 5 < x := lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
  have hR : 5 ≤ R := by dsimp [R]; linarith
  refine ⟨max T (6 * R + 20), fun s hs => ?_⟩
  have hsR := (le_max_right T _).trans_lt hs
  have hsT := (le_max_left T _).trans_lt hs
  have hs17 : 17 ≤ s.re := by linarith
  have hs₀ : s ≠ 0 := fun h => by norm_num [h] at hs17
  have hs₁ : s ≠ 1 / 2 := fun h => by norm_num [h, Complex.div_ofNat_re] at hs17
  let G (w : ℂ) := (∑ b : Bool, clearedSignedRowSum P E ψ (sign b) s w) / 2
  have hg (b : Bool) := signedColumn_continuation_at_one E hN ψ hψ (hσ b) hR hsR.le
  have hG : DifferentiableOn ℂ G {w : ℂ | ‖w‖ < R} :=
    (DifferentiableOn.fun_sum (fun b _ => (hg b).1)).div_const _
  have hG1 : G 1 = (∏ p ∈ (2 * I.conductor E).primeFactors, (1 - (p : ℂ)⁻¹)) *
      symmetricSquareAxisSeries (P.alpha E) (P.beta E) m s := by
    let A := (∏ p ∈ (2 * I.conductor E).primeFactors, (1 - (p : ℂ)⁻¹)) *
      symmetricSquareAxisSeries (P.alpha E) (P.beta E) m s
    have hb (b : Bool) : clearedSignedRowSum P E ψ (sign b) s 1 = A :=
      ((hg b).2.2).trans (ite_eq_left (rfl : ψ = 1))
    change (∑ b : Bool, clearedSignedRowSum P E ψ (sign b) s 1) / 2 = A
    simp only [hb, Finset.sum_const, Finset.card_univ, Fintype.card_bool, two_nsmul, add_self_div_two]
  have hxR : ‖(x : ℂ)‖ < R := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    exact lt_add_one _
  have hgood := rationalPlaceGoodAt_of_algorithmicConductor_dvd E hN
  have hmatch : ∀ᶠ w : ℂ in 𝓝 (x : ℂ), LocalFactors.polarFactor (s,w) ≠ 0 ∧
      G w = (w - 1) * D.Z E s w := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show max T 5 < (x : ℂ).re by simp [x])] with w hw
    have hw₅ := (le_max_right T 5).trans_lt hw
    have hv : 1 < (LocalFactors.polarCoordinate (s,w)).re := by
      simp [LocalFactors.polarCoordinate, Complex.mul_re]
      linarith
    have hw₀ : w ≠ 0 := fun h => by norm_num [h] at hw₅
    have hw₁ : w ≠ 1 := fun h => by norm_num [h] at hw₅
    have hv₀ : LocalFactors.polarCoordinate (s,w) ≠ 0 := fun h => by norm_num [h] at hv
    have hv₁ : LocalFactors.polarCoordinate (s,w) ≠ 1 := fun h => by simp [h] at hv
    refine ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero hw₀ (sub_ne_zero.mpr hw₁.symm)) hv₀)
      (sub_ne_zero.mpr hv₁.symm), ?_⟩
    have hw3 : 3 ≤ w.re := by linarith
    rw [(hT s w hsT ((le_max_left T 5).trans_lt hw)).2]
    simp only [D.inputs.term_eq P E]
    rw [initialSeries_eq_average_wSectorSeries P E hgood hs17 hw3]
    change (∑ b : Bool, clearedSignedRowSum P E ψ (sign b) s w) / 2 = _
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    rw [(hg b).2.1 w hw3, signedColumnSum_eq_wSectorSeries P E ψ (hσ b) hgood hs17 hw3]
  have hlim := residue_of_disk_overlap hH hreg hs₀ hs₁ (by linarith : 1 < R) hG hxR hmatch
  simpa only [hG1] using hlim

/-- Meromorphic continuation of the incomplete symmetric-square Euler product in its
usual variable `u=2s`, obtained from the double series. The entire numerator gives
at most simple poles at zero and one. -/
theorem exists_entire_cleared_incomplete_symmetricSquare {I : CurveInvariants}
    (D : DoubleDirichlet I) (E : RationalCurve) (hN : curveAlgorithmicConductor E ∣ 2 * I.conductor E) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      Meromorphic (fun u : ℂ => F u / (u * (u-1))) ∧
      ∃ B : ℝ, ∀ u : ℂ, B < u.re →
        F u / (u * (u-1)) = ∏' p : Nat.Primes, if (p : ℕ).Coprime (2 * I.conductor E) then
          (symmetricSquareDenominator (I.dirichletInputs.alpha E p) (I.dirichletInputs.beta E p)
            ((p : ℂ) ^ (-u)))⁻¹ else 1 := by
  let S := (2 * I.conductor E).primeFactors
  let c := ∏ p ∈ S, (1 - (p : ℂ)⁻¹)
  have hc : c ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    apply sub_ne_zero.mpr
    intro he
    have hp₁ : (p : ℂ) = 1 := by simpa using (congrArg Inv.inv he).symm
    exact hpr.ne_one (by exact_mod_cast hp₁)
  obtain ⟨H,hH,hreg⟩ := D.regularized_entire E
  obtain ⟨b,hb⟩ := DoubleDirichlet_right_axis_residue D E hN
  let F (u : ℂ) := H (u/2,1) / c
  have hF : Differentiable ℂ F := (hH.comp (by fun_prop : Differentiable ℂ (fun u : ℂ => (u/2,(1 : ℂ))))).div_const _
  refine ⟨F, hF, fun u => (hF.analyticAt u).meromorphicAt.div
    ((analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).meromorphicAt), 2 * max 16 b, ?_⟩
  intro u hu
  let s := u / 2
  have hsre : s.re = u.re / 2 := Complex.div_ofNat_re u 2
  have hs16 : 16 ≤ s.re := by have := le_max_left (16 : ℝ) b; linarith
  have hsb : b < s.re := by have := le_max_right (16 : ℝ) b; linarith
  have hs₀ : s ≠ 0 := fun h => by norm_num [h] at hs16
  have hs₁ : s ≠ 1/2 := fun h => by norm_num [h, Complex.div_ofNat_re] at hs16
  have hu₀ : u ≠ 0 := fun h => by norm_num [s,h] at hs16
  have hu₁ : u ≠ 1 := fun h => by norm_num [s,h,Complex.div_ofNat_re] at hs16
  have huv : 2 * s = u := by dsimp [s]; ring
  let P := I.dirichletInputs
  let m := residueClassModulus I E
  have hSat (p : ℕ) (hp : p.Prime) (h : p.Coprime m) :=
    And.intro (P.satake_product E p hp ((coprime_residueClassModulus_iff E p).mp h))
      (P.satake_norm E p hp ((coprime_residueClassModulus_iff E p).mp h))
  have haxis := regularized_axis_eq_residue hH hreg hs₀ hs₁ (hb s hsb)
  have he := symmetricSquareAxisSeries_eq_eulerProduct (P.alpha E) (P.beta E) m
    (s := s) (by linarith) hSat (summable_norm_symmetricSquareAxisSummand _ _ hSat hs16)
  change H (s,1) = -(2*s) * (1 - 2*s) * (c * symmetricSquareAxisSeries (P.alpha E) (P.beta E) m s) at haxis
  rw [huv] at haxis he
  simp_rw [show ∀ p : ℕ, p.Coprime m ↔ p.Coprime (2 * I.conductor E) from coprime_residueClassModulus_iff E] at he
  change (H (s,1) / c) / (u*(u-1)) = _
  rw [← he, haxis]
  field_simp [hc, hu₀, sub_ne_zero.mpr hu₁]
  ring

end
end AbcLFunctions.DirichletSide
