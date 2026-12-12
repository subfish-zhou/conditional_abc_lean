import AbcLFunctions.CharacterRowReflection

/-! Joint holomorphy on the whole right-hand quadrant for the actual character rows. -/

namespace AbcLFunctions.DirichletSide

open Set Continuation

noncomputable section

local instance rightRegionCharacterFintype {I : CurveInvariants} (E : RationalCurve) :
    Fintype (ProjectionChar (CurveResidueClasses I E)) :=
  @AddChar.instFintype (Additive (CurveResidueClasses I E)) ℂ inferInstance inferInstance
    (Finite.of_fintype (CurveResidueClasses I E))

/-- The real base of the common right-hand quadrant, in the coordinates of the continuation. -/
def characterRightBase : Set (ℝ × ℝ) := {p | 17 < p.1 + 1 / 2 ∧ 17 < p.2 + 1 / 2}

theorem characterRight_tube :
    tube characterRightBase = {z : ℂ × ℂ | 17 < z.1.re ∧ 17 < z.2.re} := by
  ext z
  simp [tube, centeredReal, characterRightBase]

theorem characterRight_isOpen : IsOpen (tube characterRightBase) := by
  rw [characterRight_tube]
  change IsOpen ({z : ℂ × ℂ | 17 < z.1.re} ∩ {z : ℂ × ℂ | 17 < z.2.re})
  exact (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter
    (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd))

set_option maxHeartbeats 800000 in
private theorem wSectorRows_right {m B : ℕ} [NeZero m] [NeZero B] (α β : ℕ → ℂ)
    (ψ : DirichletCharacter ℂ m) (q : ℕ → ℕ) (hq : ∀ n, NeZero (q n))
    (χ : ∀ n, DirichletCharacter ℂ (q n)) (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1) (hc₀ : c 0 = 0)
    (hα : ∀ n, c n ≠ 0 → ∀ p ∈ n.primeFactors, ‖α p‖ ≤ 1)
    (hβ : ∀ n, c n ≠ 0 → ∀ p ∈ n.primeFactors, ‖β p‖ ≤ 1) :
    let f := fun z : ℂ × ℂ => ∑' n, @wSectorTerm m (q n) (hq n) α β ψ (χ n) B.primeFactors
      (c n) n z.1 z.2
    AnalyticOnNhd ℂ f (tube characterRightBase) ∧
      ∀ z ∈ tube characterRightBase, ‖f z‖ ≤ ∑' nr : ℕ × ℕ,
        (nr.1 : ℝ) ^ (-2 : ℝ) * (nr.2 : ℝ) ^ (-2 : ℝ) := by
  let H (n r : ℕ) := c n * wRowCoefficients α β ψ (B := B) (χ n) n r
  let g (nr : ℕ × ℕ) (z : ℂ × ℂ) := (nr.1 : ℂ) ^ (-z.1) * LSeries.term (H nr.1) z.2 nr.2
  let b (n : ℕ) : ℝ := (n : ℝ) ^ (-2 : ℝ)
  have hb : Summable b := Real.summable_nat_rpow.mpr (by norm_num)
  have hb₀ (n : ℕ) : 0 ≤ b n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hb₂ : Summable (fun nr : ℕ × ℕ => b nr.1 * b nr.2) := hb.mul_of_nonneg hb hb₀ hb₀
  have hg (nr : ℕ × ℕ) : Differentiable ℂ (g nr) := by
    rcases nr with ⟨n, r⟩
    by_cases hn : n = 0
    · subst n
      have H₀ : H 0 = 0 := by funext r; simp [H, hc₀]
      simp [g, H₀, LSeries.term]
    by_cases hr : r = 0
    · subst r
      simp only [g, LSeries.term_zero, mul_zero]
      exact differentiable_const _
    simp only [g, LSeries.term_of_ne_zero hr, div_eq_mul_inv, ← Complex.cpow_neg]
    exact (differentiable_fst.neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hn))).mul
      ((differentiable_snd.neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hr))).const_mul (H n r))
  have hdom (nr : ℕ × ℕ) (z : ℂ × ℂ) (hs : 17 ≤ z.1.re) (hw : 3 ≤ z.2.re) :
      ‖g nr z‖ ≤ b nr.1 * b nr.2 := by
    rcases nr with ⟨n,r⟩
    simp only [g, norm_mul, LSeries.norm_term_eq]
    by_cases hr : r = 0
    · simp [hr, b]
    rw [ite_eq_right hr]
    by_cases hcn : c n = 0
    · simp [H, hcn, b, mul_nonneg]
    have hn : n ≠ 0 := fun h => hcn (h ▸ hc₀)
    have hpn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hpr : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
    have h1n : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have h1r : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
    have := hq n
    have hrow : ‖H n r‖ ≤ (r : ℝ) * (n : ℝ) ^ (15 : ℕ) := by
      dsimp only [H]
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hc n)).trans
        (norm_wRowCoefficients_le (B := B) α β ψ (χ n) hn (hα n hcn) (hβ n hcn) r)
    rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.neg_re]
    calc
      _ ≤ (n : ℝ) ^ (-z.1.re) * ((r : ℝ) * (n : ℝ) ^ (15 : ℕ) / (r : ℝ) ^ z.2.re) := by
        gcongr
      _ = (n : ℝ) ^ (-z.1.re + 15) * (r : ℝ) ^ (1 - z.2.re) := by
        rw [Real.rpow_add hpn, Real.rpow_sub hpr, Real.rpow_one,
          show (15 : ℝ) = ((15 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        ring
      _ ≤ _ := mul_le_mul (Real.rpow_le_rpow_of_exponent_le h1n (by linarith : -z.1.re + 15 ≤ -2))
        (Real.rpow_le_rpow_of_exponent_le h1r (by linarith : 1 - z.2.re ≤ -2))
        (Real.rpow_nonneg hpr.le _) (hb₀ n)
  have hdom' (nr : ℕ × ℕ) (z : ℂ × ℂ) (hz : z ∈ tube characterRightBase) :
      ‖g nr z‖ ≤ b nr.1 * b nr.2 := by
    rw [characterRight_tube] at hz
    exact hdom nr z hz.1.le ((by norm_num : (3 : ℝ) ≤ 17).trans hz.2.le)
  have hanalytic : AnalyticOnNhd ℂ (fun z => ∑' nr, g nr z) (tube characterRightBase) :=
    (differentiableOn_tsum_of_uniform_majorant hb₂ characterRight_isOpen hg hdom').analyticOnNhd_of_finiteDimensional
      characterRight_isOpen
  have heq : EqOn (fun z => ∑' nr, g nr z) (fun z : ℂ × ℂ => ∑' n,
      @wSectorTerm m (q n) (hq n) α β ψ (χ n) B.primeFactors (c n) n z.1 z.2) (tube characterRightBase) := by
    intro z hz
    have hS := hb₂.of_norm_bounded (fun nr => hdom' nr z hz)
    have hw : 1 < z.2.re := by rw [characterRight_tube] at hz; linarith [hz.2]
    refine hS.tsum_prod.trans (tsum_congr fun n => ?_)
    let a := wRowCoefficients α β ψ (B := B) (χ n) n
    have hterm (r : ℕ) : LSeries.term (H n) z.2 r = c n * LSeries.term a z.2 r := by
      by_cases hr : r = 0
      · simp [hr]
      · rw [LSeries.term_of_ne_zero hr, LSeries.term_of_ne_zero hr, mul_div_assoc]
    change (∑' r, (n : ℂ) ^ (-z.1) * LSeries.term (H n) z.2 r) = _
    simp_rw [hterm, ← mul_assoc]
    rw [tsum_mul_left]
    change ((n : ℂ) ^ (-z.1) * c n) * LSeries a z.2 = _
    rw [(@wRowCoefficients_eval m (q n) B (hq n) _ α β ψ (χ n) n z.2 hw).2]
    unfold wSectorTerm
    ring
  refine ⟨AnalyticOnNhd.congr characterRight_isOpen hanalytic heq, fun z hz => ?_⟩
  rw [← heq hz]
  have hS := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun nr => hdom' nr z hz) hb₂
  exact (norm_tsum_le_tsum_norm hS).trans (hS.tsum_le_tsum (fun nr => hdom' nr z hz) hb₂)

/-- The original two-character columns are jointly holomorphic and uniformly
bounded on the entire open quadrant `Re s > 17, Re w > 17`. -/
theorem characterColumnSeries_right {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) {m k : ℕ} [NeZero m] (ψ : DirichletCharacter ℂ m) (ξ : DirichletCharacter ℂ k)
    (hgood : ∀ v : RationalEulerPlace, (rationalPlacePrime v).Coprime (2 * I.conductor E) →
      rationalPlaceGoodAt E v) :
    let f := fun z : ℂ × ℂ => ∑' r, characterColumnTerm P E ψ ξ z.1 z.2 r
    AnalyticOnNhd ℂ f (tube characterRightBase) ∧ ∀ z ∈ tube characterRightBase,
      ‖f z‖ ≤ ∑' nr : ℕ × ℕ, (nr.1 : ℝ) ^ (-2 : ℝ) * (nr.2 : ℝ) ^ (-2 : ℝ) := by
  let B := 2 * I.conductor E
  let _ : NeZero B := ⟨mul_ne_zero (by decide) (I.conductor_pos E).ne'⟩
  let q n := m * squarefreePart n
  let hq (n : ℕ) : NeZero (q n) := ⟨mul_ne_zero (NeZero.ne m) (squarefree_squarefreePart n).ne_zero⟩
  let c (n : ℕ) : ℂ := if n ≠ 0 ∧ n.Coprime B then ξ (n : ZMod k) else 0
  have hc (n : ℕ) : ‖c n‖ ≤ 1 := by
    dsimp only [c]
    split
    · exact ξ.norm_le_one _
    · simp
  have hSat (n : ℕ) (hn : c n ≠ 0) (p : ℕ) (hp : p ∈ n.primeFactors) :=
    P.satake_norm E p (Nat.prime_of_mem_primeFactors hp) (show p.Coprime B by
      have h : n ≠ 0 ∧ n.Coprime B := by_contra fun h => hn (ite_eq_right h)
      exact h.2.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
  obtain ⟨ha, hb⟩ := wSectorRows_right (B := B) (P.alpha E) (P.beta E) ψ q hq (rowJacobiCharacter ψ) c hc
    (by simp [c]) (fun n hn p hp => (hSat n hn p hp).1.le) (fun n hn p hp => (hSat n hn p hp).2.le)
  have heq (z : ℂ × ℂ) (hz : z ∈ tube characterRightBase) := by
    rw [characterRight_tube] at hz
    exact characterColumnSum_eq_wSectorSeries P E ψ ξ hgood hz.1.le ((by norm_num : (3 : ℝ) ≤ 17).trans hz.2.le)
  refine ⟨AnalyticOnNhd.congr characterRight_isOpen ha (fun z hz => (heq z hz).symm), fun z hz => ?_⟩
  dsimp only
  rw [heq z hz]
  exact hb z hz

private theorem curveCharacterRows_right_bound {I : CurveInvariants} (E : RationalCurve)
    (hN : curveAlgorithmicConductor E ∣ 2 * I.conductor E)
    (ψ ξ : ProjectionChar (CurveResidueClasses I E)) :
    let f := fun z : ℂ × ℂ => curveCharacterRows E z.1 z.2 ψ ξ
    AnalyticOnNhd ℂ f (tube characterRightBase) ∧ ∀ z ∈ tube characterRightBase,
      ‖f z‖ ≤ ∑' nr : ℕ × ℕ, (nr.1 : ℝ) ^ (-2 : ℝ) * (nr.2 : ℝ) ^ (-2 : ℝ) := by
  obtain ⟨ha, hb⟩ := characterColumnSeries_right I.dirichletInputs E (squareClassDirichletCharacter ψ)
    (squareClassDirichletCharacter ξ) (rationalPlaceGoodAt_of_algorithmicConductor_dvd E hN)
  have heq (z : ℂ × ℂ) (hz : z ∈ tube characterRightBase) := by
    rw [characterRight_tube] at hz
    exact curveCharacterRows_eq_columns E hN hz.1.le ((by norm_num : (3 : ℝ) ≤ 17).trans hz.2.le) ψ ξ
  refine ⟨AnalyticOnNhd.congr characterRight_isOpen ha (fun z hz => (heq z hz).symm), fun z hz => ?_⟩
  simpa only [heq z hz] using hb z hz

/-- Every entry of the reflection vector has growth exponent zero on the
full right-hand quadrant. -/
theorem curveCharacterRows_right {I : CurveInvariants} (E : RationalCurve)
    (hN : curveAlgorithmicConductor E ∣ 2 * I.conductor E)
    (ψ ξ : ProjectionChar (CurveResidueClasses I E)) :
    let f := fun z : ℂ × ℂ => curveCharacterRows E z.1 z.2 ψ ξ
    AnalyticOnNhd ℂ f (tube characterRightBase) ∧ TubePolynomialGrowth f characterRightBase := by
  obtain ⟨ha, hb⟩ := curveCharacterRows_right_bound E hN ψ ξ
  refine ⟨ha, fun K _ hK => ?_⟩
  let M : ℝ := ∑' nr : ℕ × ℕ, (nr.1 : ℝ) ^ (-2 : ℝ) * (nr.2 : ℝ) ^ (-2 : ℝ)
  refine ⟨M, tsum_nonneg (fun _ => by positivity), 0, fun z hz => ?_⟩
  simpa only [pow_zero, mul_one] using hb z (hK hz)

/-- The actual finite reflection vector is jointly holomorphic and bounded in
the supremum norm throughout the right-hand quadrant. -/
theorem curveCharacterVector_right {I : CurveInvariants} (E : RationalCurve)
    (hN : curveAlgorithmicConductor E ∣ 2 * I.conductor E) :
    let f := fun z : ℂ × ℂ => curveCharacterRows (I := I) E z.1 z.2
    AnalyticOnNhd ℂ f (tube characterRightBase) ∧ TubePolynomialGrowth f characterRightBase := by
  constructor
  · apply DifferentiableOn.analyticOnNhd_of_finiteDimensional _ characterRight_isOpen
    apply differentiableOn_pi.2
    intro ψ
    apply differentiableOn_pi.2
    intro ξ
    exact (curveCharacterRows_right_bound E hN ψ ξ).1.differentiableOn
  · intro K _ hK
    let M : ℝ := ∑' nr : ℕ × ℕ, (nr.1 : ℝ) ^ (-2 : ℝ) * (nr.2 : ℝ) ^ (-2 : ℝ)
    have hM : 0 ≤ M := tsum_nonneg (fun _ => by positivity)
    refine ⟨M, hM, 0, fun z hz => ?_⟩
    simp only [pow_zero, mul_one]
    exact (pi_norm_le_iff_of_nonneg hM).2 fun ψ =>
      (pi_norm_le_iff_of_nonneg hM).2 fun ξ => (curveCharacterRows_right_bound E hN ψ ξ).2 z (hK hz)

end

end AbcLFunctions.DirichletSide
