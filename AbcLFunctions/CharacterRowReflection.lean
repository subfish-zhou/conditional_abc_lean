import AbcLFunctions.CharacterSeriesOverlap
import AbcLFunctions.PrimitiveResidueOverlap
import JacobiReflectionMatrix
import AbcLFunctions.CompleteDirichletRowGrowth
import AbcLFunctions.EllipticColumnGrowth

/-! The second reflection for the actual pair of auxiliary characters. -/

namespace AbcLFunctions.DirichletSide

open scoped BigOperators
noncomputable section

local instance {m : ℕ} [NeZero m] : Fintype (UnitSquareClass m) := Fintype.ofFinite _

/-- The primitive row realization of the two-character family at the actual local modulus. -/
def curveCharacterRows {I : CurveInvariants} (E : RationalCurve) (s w : ℂ)
    (ψ ξ : ProjectionChar (CurveResidueClasses I E)) : ℂ :=
  characterIndexedSum (fun i : {n : ℕ // n.Coprime (residueClassModulus I E)} => natUnitSquareClass i.val i.property)
    (jacobiSectorTerm (I.dirichletInputs.alpha E) (I.dirichletInputs.beta E) (fun _ => 1)
      (2 * I.conductor E).primeFactors s w) ψ ξ

set_option maxHeartbeats 900000 in
/-- All the rows in the reflection matrix are continuations of the common-domain
columns twisted by the corresponding two actual characters. -/
theorem curveCharacterRows_eq_columns {I : CurveInvariants} (E : RationalCurve)
    (hN : curveAlgorithmicConductor E ∣ 2 * I.conductor E) {s w : ℂ}
    (hs : 17 ≤ s.re) (hw : 3 ≤ w.re) (ψ ξ : ProjectionChar (CurveResidueClasses I E)) :
    curveCharacterRows E s w ψ ξ =
      ∑' r, characterColumnTerm I.dirichletInputs E (squareClassDirichletCharacter ψ)
        (squareClassDirichletCharacter ξ) s w r := by
  let m := residueClassModulus I E
  let B := 2 * I.conductor E
  let P := I.dirichletInputs
  let η : DirichletCharacter ℂ m := squareClassDirichletCharacter ψ
  let θ : DirichletCharacter ℂ m := squareClassDirichletCharacter ξ
  let f (n : ℕ) := @wSectorTerm m (m * squarefreePart n)
    ⟨mul_ne_zero (NeZero.ne m) (squarefree_squarefreePart n).ne_zero⟩
    (P.alpha E) (P.beta E) η (rowJacobiCharacter η n) B.primeFactors
    (if n ≠ 0 ∧ n.Coprime B then θ (n : ZMod m) else 0) n s w
  rw [characterColumnSum_eq_wSectorSeries _ _ _ _ (rationalPlaceGoodAt_of_algorithmicConductor_dvd E hN) hs hw]
  change _ = ∑' n, f n
  have hsup : Function.support f ⊆ {n : ℕ | n.Coprime m} := by
    intro n hn
    by_contra h
    have hnB : ¬ (n ≠ 0 ∧ n.Coprime B) := fun hB => h (coprime_residueClassModulus E hB.2)
    exact hn (by simp only [f, wSectorTerm, ite_eq_right hnB, zero_mul])
  refine Eq.trans ?_ (tsum_subtype_eq_of_support_subset hsup)
  unfold curveCharacterRows characterIndexedSum
  apply tsum_congr
  intro i
  have hc := (coprime_residueClassModulus_iff E i.val).mp i.property
  have hn : i.val ≠ 0 := by
    intro hz
    have h₂ := (Nat.coprime_mul_iff_right.mp hc).1
    simp [hz] at h₂
  have he := squareClassDirichletCharacter_apply_coe ξ (ZMod.unitOfCoprime i.val i.property)
  rw [ZMod.coe_unitOfCoprime] at he
  change _ = f i.val
  have hib : i.val ≠ 0 ∧ i.val.Coprime B := ⟨hn,hc⟩
  simp only [f, ite_eq_left hib, jacobiSectorTerm, wSectorTerm, one_mul]
  rw [incompleteL_rowJacobi_eq_primitive E η i.val (by linarith)]
  change ξ (Additive.ofMul (natUnitSquareClass i.val i.property)) * _ = θ (i.val : ZMod m) * _ * _ * _
  rw [show θ (i.val : ZMod m) = ξ (Additive.ofMul (natUnitSquareClass i.val i.property)) from he]
  ring

/-- The actual two-character vector satisfies the second matrix functional equation
through the strip 0 < Re(w) < 1 for Re(s) ≥ 27. -/
theorem curveCharacterRows_reflect {I : CurveInvariants} (E : RationalCurve) {s w : ℂ}
    (h₀ : 0 < w.re) (h₁ : w.re < 1) (hs : 27 ≤ s.re)
    (ψ ξ : ProjectionChar (CurveResidueClasses I E)) :
    curveCharacterRows E s w ψ ξ =
      wReflectionMatrix (fun η C => jacobiReflectionEntry (2 * I.conductor E).primeFactors η C w)
        (curveCharacterRows E (s+w-1/2) (1-w)) ψ ξ := by
  let P := I.dirichletInputs
  have hd (p : ℕ) (hp : p ∈ (2 * I.conductor E).primeFactors) : 4 * p ∣ residueClassModulus I E := by
    unfold residueClassModulus
    by_cases h₂ : p = 2
    · subst p
      exact dvd_mul_right _ _
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hN := (hprime.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp)).resolve_left
      (fun h => h₂ ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp h))
    exact Nat.mul_dvd_mul (by decide : 4 ∣ 8) (Finset.dvd_prod_of_mem id
      (Finset.mem_erase.mpr ⟨h₂, hprime.mem_primeFactors hN (I.conductor_pos E).ne'⟩))
  have hSat (n : ℕ) (hn : n.Coprime (residueClassModulus I E)) (p : ℕ) (hp : p ∈ n.primeFactors) :=
    P.satake_norm E p (Nat.prime_of_mem_primeFactors hp)
      (((coprime_residueClassModulus_iff E n).mp hn).coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
  exact jacobiSectorSum_reflect_right _ _ (fun _ => 1) _ (fun _ => Nat.prime_of_mem_primeFactors) hd
    (four_dvd_residueClassModulus I E) (by simp) (fun n hn p hp => (hSat n hn p hp).1.le)
    (fun n hn p hp => (hSat n hn p hp).2.le) s h₀ h₁ hs ψ ξ

open Set Complex AbcLFunctions.Continuation

/-- The whole row vector has a jointly holomorphic realization after multiplication
by `w-1`, with polynomial growth on its full vertical tubes. -/
theorem curveCharacterRows_analytic_and_growth {I : CurveInvariants} (E : RationalCurve)
    (ψ ξ : ProjectionChar (CurveResidueClasses I E)) {A : ℝ} (hA : 0 ≤ A) :
    let U := {p : ℝ × ℝ | 6*A+20 < p.1+1/2 ∧ |p.2+1/2| < A}
    ∃ G : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ G (tube U) ∧ TubePolynomialGrowth G U ∧
      ∀ z : ℂ × ℂ, z.2 ≠ 1 → G z = (z.2-1) * curveCharacterRows E z.1 z.2 ψ ξ := by
  let m := residueClassModulus I E
  let P := I.dirichletInputs
  let S := (2 * I.conductor E).primeFactors
  let η : DirichletCharacter ℂ m := squareClassDirichletCharacter ψ
  let q (n : ℕ) := η.conductor * squarefreePart n
  let hq (n : ℕ) : NeZero (q n) := ⟨mul_ne_zero η.conductor_ne_zero (squarefree_squarefreePart n).ne_zero⟩
  let θ := primitiveJacobiTwist η
  let c (n : ℕ) : ℂ := if h : n.Coprime m then ξ (Additive.ofMul (natUnitSquareClass n h)) else 0
  let g (n : ℕ) (z : ℂ × ℂ) := @regularizedWRow m (q n) (hq n) (P.alpha E) (P.beta E) η (θ n) S (c n) n z.1 z.2
  have hm := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans (four_dvd_residueClassModulus I E))
  have hc (n : ℕ) : ‖c n‖ ≤ 1 := by
    dsimp only [c]
    split
    · exact (AddChar.norm_apply (α := ℂ) (G := Additive (CurveResidueClasses I E)) ξ _).le
    · simp
  have hcop (n : ℕ) (h : c n ≠ 0) : n.Coprime m := by
    by_contra hn
    exact h (dite_eq_right hn)
  have hSat (n : ℕ) (hn : c n ≠ 0) (p : ℕ) (hp : p ∈ n.primeFactors) :=
    P.satake_norm E p (Nat.prime_of_mem_primeFactors hp)
      (((coprime_residueClassModulus_iff E n).mp (hcop n hn)).coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
  obtain ⟨F,hF,k,hmaj⟩ := regularizedWRow_verticalStrip_majorant_of_support
    (P.alpha E) (P.beta E) η q hq θ S (fun _ => Nat.prime_of_mem_primeFactors) c hc
    (fun n hn h => primitiveJacobiTwist_isPrimitive η hm hn (hcop n h))
    (fun n _ _ => primitiveJacobiTwist_quadratic η (squareClassDirichletCharacter_isQuadratic ψ) n)
    (fun n hn p hp => (hSat n hn p hp).1.le) (fun n hn p hp => (hSat n hn p hp).2.le)
    (Q := η.conductor) (by positivity) hA (fun n hn => by
      exact_mod_cast Nat.mul_le_mul_left η.conductor (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (squarefreePart_dvd n hn)))
  let V := {z : ℂ × ℂ | 6*A+20 < z.1.re ∧ |z.2.re| < A}
  have hv : IsOpen V := (isOpen_lt continuous_const (continuous_re.comp continuous_fst)).inter
    (isOpen_lt (continuous_abs.comp (continuous_re.comp continuous_snd)) continuous_const)
  have hU : tube {p : ℝ × ℝ | 6*A+20 < p.1+1/2 ∧ |p.2+1/2| < A} = V := by
    ext z
    simp [tube, centeredReal, V]
  have hg (n : ℕ) : Differentiable ℂ (g n) := by
    by_cases hn : n = 0
    · simp only [g, regularizedWRow, hn, ite_true]; fun_prop
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    simp only [g, regularizedWRow, ite_eq_right hn]
    apply Differentiable.mul _ (differentiable_fst.neg.const_cpow (Or.inl hnC))
    apply Differentiable.mul _ ((wCorrection_entire _ _ η n).comp differentiable_snd)
    exact ((regularizedIncompleteL_entire (θ n) S (fun _ => Nat.prime_of_mem_primeFactors)).comp
      differentiable_snd).const_mul _
  have hF₀ (n : ℕ) : 0 ≤ F n := by
    have h := hmaj n ((6*A+20 : ℝ) : ℂ) 0 (by simp) (by simpa using hA)
    exact (norm_nonneg _).trans (by simpa using h)
  refine ⟨fun z => ∑' n, g n z, ?_, ?_, ?_⟩
  · rw [hU]
    apply DifferentiableOn.analyticOnNhd_of_finiteDimensional _ hv
    intro z hz
    let T := ‖z‖+1
    let W := V ∩ {y : ℂ × ℂ | ‖y‖ < T}
    have hW : IsOpen W := hv.inter (isOpen_lt continuous_norm continuous_const)
    have hzW : z ∈ W := ⟨hz, by dsimp [T]; linarith⟩
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableOn.differentiableAt _ (hW.mem_nhds hzW)
    apply differentiableOn_tsum_of_uniform_majorant (hF.mul_right ((1+T)^k)) hW hg
    intro n x hx
    exact (hmaj n x.1 x.2 hx.1.1.le hx.1.2.le).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (add_le_add_right ((norm_snd_le x).trans hx.2.le) 1) _) (hF₀ n))
  · intro K _ hK
    refine ⟨∑' n, F n, tsum_nonneg hF₀, k, fun z hz => ?_⟩
    have hzV : z ∈ V := hU ▸ (show z ∈ tube _ from hK hz)
    have hbound (n : ℕ) : ‖g n z‖ ≤ F n * (1+‖z‖)^k :=
      (hmaj n z.1 z.2 hzV.1.le hzV.2.le).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (add_le_add_right (norm_snd_le z) 1) _) (hF₀ n))
    have hs := hF.mul_right ((1+‖z‖)^k)
    have hgS := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hbound hs
    exact (norm_tsum_le_tsum_norm hgS).trans ((hgS.tsum_le_tsum hbound hs).trans_eq tsum_mul_right)
  · intro z hw
    have hsup : Function.support (fun n => g n z) ⊆ {n : ℕ | n.Coprime m} := by
      intro n hn
      by_contra h
      change ¬n.Coprime m at h
      exact hn (by simp only [g,regularizedWRow,c,dite_eq_right h,zero_mul,ite_self])
    change (∑' n, g n z) = _
    rw [← tsum_subtype_eq_of_support_subset hsup]
    unfold curveCharacterRows characterIndexedSum
    rw [← tsum_mul_left]
    apply tsum_congr
    intro i
    have hn : i.val ≠ 0 := by
      intro hz
      have h := (Nat.coprime_mul_iff_right.mp ((coprime_residueClassModulus_iff E _).mp i.property)).1
      simp [hz] at h
    change regularizedWRow _ _ _ _ _ _ _ _ _ = _
    rw [regularizedWRow_eq _ _ _ _ _ _ hn _ hw]
    have hci : c i.val = ξ (Additive.ofMul (natUnitSquareClass i.val i.property)) := dite_eq_left i.property
    simp only [jacobiSectorTerm, wSectorTerm, one_mul, hci]
    dsimp only [P,η,θ,S]
    congr 1
    simp only [mul_assoc]
    rfl

end
end AbcLFunctions.DirichletSide
