import AbcLFunctions.CharacterTwistIdentification
import EllipticTwistGrowthBridge

/-! The initial tube of the actual elliptic expansion with an auxiliary character. -/

namespace AbcLFunctions.DirichletSide

open Complex Set Continuation PowerSeries

noncomputable section

/-- The actual continuation of a single column summand, with possible additional
weights in the squarefree twist variable. -/
def characterEllipticTerm {I : CurveInvariants} (P : DirichletInputs I) (E : RationalCurve)
    (κ : ℤ) (weight : ℕ → ℂ) (r : ℕ) (z : ℂ × ℂ) : ℂ :=
  if r ≠ 0 ∧ r.Coprime (2 * I.conductor E) then
    let d : ℤ := κ * (squarefreePart r : ℤ)
    weight r * (rationalIncompleteL I E d z.1 * P.correction E d (squarePart r) z.1) / (r : ℂ) ^ z.2
  else 0

theorem characterEllipticTerm_eq_characterColumnTerm {I : CurveInvariants}
    (P : DirichletInputs I) (E : RationalCurve) {m k : ℕ} [NeZero k]
    (ψ : DirichletCharacter ℂ m) (ξ : DirichletCharacter ℂ k) (hξ : ξ.IsQuadratic)
    (hlevel : ∀ n : ℕ, n.Coprime (2 * I.conductor E) → n.Coprime k)
    (hgood : ∀ v : RationalEulerPlace, (rationalPlacePrime v).Coprime (2 * I.conductor E) →
      rationalPlaceGoodAt E v)
    (r : ℕ) (z : ℂ × ℂ) (hz : 2 < z.1.re) :
    characterEllipticTerm P E (characterTwistParameter ξ) (fun n => ψ (n : ZMod m)) r z =
      characterColumnTerm P E ψ ξ z.1 z.2 r := by
  rw [characterColumnTerm_eq_actualTwist P E ψ ξ hξ hlevel hgood hz, characterEllipticTerm]
  split_ifs <;> simp only [div_mul_eq_mul_div]

private theorem characterEllipticTerm_differentiable {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) (κ : ℤ) (weight : ℕ → ℂ) (r : ℕ) :
    Differentiable ℂ (characterEllipticTerm P E κ weight r) := by
  unfold characterEllipticTerm
  split_ifs with hr
  · have h₀ : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.1
    have hL := rationalIncompleteL_differentiable I E (κ * (squarefreePart r : ℤ))
    have hP := correction_differentiable P E (κ * (squarefreePart r : ℤ)) (squarePart r)
    simp_rw [div_eq_mul_inv, ← Complex.cpow_neg, Complex.cpow_def_of_ne_zero h₀]
    fun_prop
  · exact differentiable_const _

/-- The auxiliary twisting parameter may ramify at primes of the original level. -/
theorem arbitraryTwistCorrection_norm_divisorCard {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) (d : ℤ) {m : ℕ} (hm : 0 < m) (hmc : m.Coprime (2 * I.conductor E))
    {z : ℂ} (hz : 1 / 2 ≤ z.re) :
    ‖P.correction E d m z‖ ≤ (m.divisors.card : ℝ) ^ (8 : ℕ) := by
  have hp (p : ℕ) (hp : p ∈ m.primeFactors) :
      ‖coeff (m.factorization p) (localCorrectionSeries p (P.alpha E p) (P.beta E p)
        (jacobiSym d p) ((p : ℂ) ^ (1 / 2 - z)))‖ ≤ ((m.factorization p : ℝ) + 1) ^ (8 : ℕ) := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdiv := Nat.dvd_of_mem_primeFactors hp
    have ⟨ha, hb⟩ := P.satake_norm E p hprime (hmc.coprime_dvd_left hdiv)
    have hγ : ‖(jacobiSym d p : ℂ)‖ ≤ 1 := by
      rcases jacobiSym.trichotomy d p with h | h | h <;> rw [h] <;> norm_num
    have hu : ‖(p : ℂ) ^ (1 / 2 - z)‖ ≤ 1 := by
      rw [Complex.norm_natCast_cpow_of_pos hprime.pos]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hprime.one_lt.le)
        (by simp; linarith)
    have hj : (2 : ℝ) ≤ (m.factorization p : ℝ) + 1 := by
      have hj : (1 : ℝ) ≤ m.factorization p := by
        exact_mod_cast hprime.factorization_pos_of_dvd hm.ne' hdiv
      linarith
    calc
      _ ≤ 8 * ((m.factorization p : ℝ) + 1) ^ (5 : ℕ) :=
        localCorrectionSeries_norm_coeff_le hprime.one_lt.le ha.le hb.le hγ hu _
      _ ≤ ((m.factorization p : ℝ) + 1) ^ (3 : ℕ) *
          ((m.factorization p : ℝ) + 1) ^ (5 : ℕ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num) ▸ pow_le_pow_left₀ (by norm_num) hj 3
      _ = _ := by ring
  unfold DirichletInputs.correction
  rw [norm_prod]
  calc
    _ ≤ ∏ p ∈ m.primeFactors, ((m.factorization p : ℝ) + 1) ^ (8 : ℕ) :=
      Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) hp
    _ = (m.divisors.card : ℝ) ^ (8 : ℕ) := by
      rw [Nat.card_divisors hm.ne', Nat.cast_prod, Finset.prod_pow]
      simp

private theorem arbitraryTwistCorrection_norm {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) (d : ℤ) {m : ℕ} (hm : 0 < m) (hmc : m.Coprime (2 * I.conductor E))
    {A : ℝ} (hA : 0 ≤ A) {s : ℂ} (hs : -A ≤ s.re) :
    ‖P.correction E d m s‖ ≤ (m : ℝ) ^ (10 + 4 * A) := by
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmR : (0 : ℝ) < m := by positivity
  have hright (z : ℂ) (hz : 1 / 2 ≤ z.re) : ‖P.correction E d m z‖ ≤ (m : ℝ) ^ (8 : ℝ) := by
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact (arbitraryTwistCorrection_norm_divisorCard P E d hm hmc hz).trans
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.card_divisors_le_self m) _)
  by_cases hs' : 1 / 2 ≤ s.re
  · exact (hright s hs').trans (Real.rpow_le_rpow_of_exponent_le hm₁ (by linarith))
  have hz : (1 / 2 : ℝ) ≤ (1 - s).re := by simp; linarith
  rw [P.correction_functionalEquation E d hm.ne', norm_mul, Complex.norm_natCast_cpow_of_pos hm]
  have he : (2 * (1 - 2 * s) : ℂ).re = 2 - 4 * s.re := by simp [Complex.mul_re]; ring
  rw [he]
  calc
    _ ≤ (m : ℝ) ^ (2 - 4 * s.re) * (m : ℝ) ^ (8 : ℝ) :=
      mul_le_mul_of_nonneg_left (hright _ hz) (by positivity)
    _ = (m : ℝ) ^ (2 - 4 * s.re + 8) := (Real.rpow_add hmR _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hm₁ (by linarith)

/-- The Fricke strip bound extends to every nonzero twisting parameter, with
the omitted Euler factors still taken from the original base curve. -/
theorem rationalIncompleteL_vertical_growth {I : CurveInvariants} (F : RationalFrickeForms I)
    (hdiv : ∀ E, I.conductor E ∣ leastIntegralDiscriminant E) (E : RationalCurve)
    {A : ℝ} (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ s : ℂ, |s.re| ≤ A → ∀ d : ℤ, d ≠ 0 →
      ‖rationalIncompleteL I E d s‖ ≤ C * (d.natAbs : ℝ) ^ (6 * (A + 6)) * (1 + ‖s‖) ^ k := by
  obtain ⟨C, hC, k, hfull⟩ := F.full_lFunction_vertical_growth (A := A + 1) (by linarith)
  let B : ℝ := 2 ^ 12 * (leastIntegralDiscriminant E : ℝ)
  let M := 2 * I.conductor E
  let U := ∏ v ∈ rationalOmittedPlaces M,
    (1 + (rationalPlacePrime v : ℝ) ^ 2 * (rationalPlacePrime v : ℝ) ^ (A - 1 / 2) +
      (rationalPlacePrime v : ℝ) * ((rationalPlacePrime v : ℝ) ^ (A - 1 / 2)) ^ 2)
  have hU : 0 ≤ U := Finset.prod_nonneg fun _ _ => by positivity
  refine ⟨C * B ^ (A + 6) * U, by positivity, k, fun s hs d hd => ?_⟩
  let u : ℂ := s + 1 / 2
  have hre : u.re = s.re + (1 / 2 : ℝ) := by simp [u]
  have hu : |u.re| ≤ A + 1 := by
    rw [hre]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hs).1], by linarith [(abs_le.mp hs).2]⟩
  have hEuler : ‖rationalOmittedPolynomialProduct (twistAt E d) M u‖ ≤ U := by
    have hu' : -A + 1 / 2 ≤ u.re := by rw [hre]; linarith [(abs_le.mp hs).1]
    simpa only [U, show -(-A + 1 / 2) = A - 1 / 2 by ring] using
      norm_rationalOmittedPolynomialProduct_le_of_re_lower (twistAt E d) M hu'
  have hNorm : |u.im| ≤ ‖s‖ := by simpa [u] using abs_im_le_norm s
  have hlevel : (I.conductor (twistAt E d) : ℝ) ≤ B * (d.natAbs : ℝ) ^ (6 : ℕ) := by
    have h := (Nat.le_of_dvd (leastIntegralDiscriminant_pos (twistAt E d)) (hdiv (twistAt E d))).trans
      (leastIntegralDiscriminant_quadraticTwist_le E hd)
    calc
      _ ≤ ((2 : ℝ) ^ (12 : ℕ)) * (d.natAbs : ℝ) ^ (6 : ℕ) * (leastIntegralDiscriminant E : ℝ) := by
        exact_mod_cast h
      _ = _ := by dsimp [B]; ring
  have hCond : (I.conductor (twistAt E d) : ℝ) ^ (A + 6) ≤
      B ^ (A + 6) * (d.natAbs : ℝ) ^ (6 * (A + 6)) := by
    calc
      _ ≤ (B * (d.natAbs : ℝ) ^ (6 : ℕ)) ^ (A + 6) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hlevel (by positivity)
      _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (by positivity)]; rfl
  unfold rationalIncompleteL
  rw [norm_mul]
  refine (mul_le_mul (hfull (twistAt E d) u hu) hEuler (norm_nonneg _) (by positivity)).trans ?_
  rw [show A + 1 + 5 = A + 6 by ring]
  calc
    _ ≤ C * (B ^ (A + 6) * (d.natAbs : ℝ) ^ (6 * (A + 6))) * (1 + ‖s‖) ^ k * U := by
      apply mul_le_mul_of_nonneg_right _ hU
      exact mul_le_mul (mul_le_mul_of_nonneg_left hCond hC)
        (pow_le_pow_left₀ (by positivity) (add_le_add_right hNorm 1) _) (by positivity) (by positivity)
    _ = _ := by ring

/-- The initial elliptic series for a fixed auxiliary twisting parameter has
normal convergence and polynomial growth on the vertical tube. -/
theorem characterElliptic_analytic_summable_and_growth {I : CurveInvariants} (F : RationalFrickeForms I)
    (hdiv : ∀ E, I.conductor E ∣ leastIntegralDiscriminant E) (P : DirichletInputs I)
    (E : RationalCurve) {κ : ℤ} (hκ : κ ≠ 0) (weight : ℕ → ℂ) (hweight : ∀ r, ‖weight r‖ ≤ 1)
    {A : ℝ} (hA : 0 ≤ A) :
    ∃ σ : ℝ, let U : Set (ℝ × ℝ) := {p | |p.1 + 1 / 2| < A ∧ σ < p.2 + 1 / 2}
      let f := fun z => ∑' r, characterEllipticTerm P E κ weight r z
      AnalyticOnNhd ℂ f (tube U) ∧ TubePolynomialGrowth f U ∧
        ∀ z ∈ tube U, Summable (fun r => ‖characterEllipticTerm P E κ weight r z‖) := by
  obtain ⟨C, hC, k, hL⟩ := rationalIncompleteL_vertical_growth F hdiv E hA
  let ρ : ℝ := 6 * (A + 6)
  let τ : ℝ := 10 + 4 * A
  let σ := ρ + τ + 2
  let D := C * (κ.natAbs : ℝ) ^ ρ
  let b (r : ℕ) : ℝ := D * (1 / (r : ℝ) ^ (2 : ℕ))
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hτ : 0 ≤ τ := by dsimp [τ]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hb₀ (r : ℕ) : 0 ≤ b r := by dsimp [b]; positivity
  have hb : Summable b := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).mul_left D
  have hterm (r : ℕ) (z : ℂ × ℂ) (hs : |z.1.re| ≤ A) (hw : σ ≤ z.2.re) :
      ‖characterEllipticTerm P E κ weight r z‖ ≤ b r * (1 + ‖z.1‖) ^ k := by
    unfold characterEllipticTerm
    split_ifs with hr
    · let d := squarefreePart r
      let m := squarePart r
      have hdr : d ∣ r := squarefreePart_dvd r hr.1
      have hmr : m ∣ r := (dvd_pow_self (squarePart r) (by decide : 2 ≠ 0)).trans
        ⟨squarefreePart r, by rw [mul_comm, squarefreePart_mul_squarePart r hr.1]⟩
      have hm : 0 < m := Nat.pos_of_ne_zero (fun hm => hr.1 (Nat.eq_zero_of_zero_dvd (hm ▸ hmr)))
      have hd₀ : (d : ℤ) ≠ 0 := by exact_mod_cast (squarefree_squarefreePart r).ne_zero
      have hrR : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr.1
      have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast Nat.pos_of_ne_zero hr.1
      have hdle : (d : ℝ) ≤ r := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hr.1) hdr
      have hmle : (m : ℝ) ≤ r := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hr.1) hmr
      have hnorm : ‖rationalIncompleteL I E (κ * (d : ℤ)) z.1‖ ≤
          D * (r : ℝ) ^ ρ * (1 + ‖z.1‖) ^ k := by
        have h := hL z.1 hs (κ * (d : ℤ)) (mul_ne_zero hκ hd₀)
        rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity), ← mul_assoc] at h
        exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hdle hρ) hD) (by positivity))
      have hP : ‖P.correction E (κ * (d : ℤ)) m z.1‖ ≤ (r : ℝ) ^ τ :=
        (arbitraryTwistCorrection_norm P E _ hm (hr.2.coprime_dvd_left hmr) hA (abs_le.mp hs).1).trans
          (Real.rpow_le_rpow (by positivity) hmle hτ)
      rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hr.1)]
      calc
        _ ≤ (D * (r : ℝ) ^ ρ * (1 + ‖z.1‖) ^ k * (r : ℝ) ^ τ) / (r : ℝ) ^ z.2.re := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hweight r)).trans
            (mul_le_mul hnorm hP (norm_nonneg _) (by positivity))
        _ = D * (r : ℝ) ^ (ρ + τ - z.2.re) * (1 + ‖z.1‖) ^ k := by
          rw [Real.rpow_sub hrR, Real.rpow_add hrR ρ τ]
          ring
        _ ≤ _ := by
          have he : ρ + τ - z.2.re ≤ -2 := by dsimp [σ] at hw; linarith
          have hpow := Real.rpow_le_rpow_of_exponent_le hr₁ he
          rw [Real.rpow_neg hrR.le, Real.rpow_two, ← one_div] at hpow
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hD) (by positivity)
    · rw [norm_zero]
      positivity
  let V : Set (ℂ × ℂ) := {z | |z.1.re| < A ∧ σ < z.2.re}
  have hV : IsOpen V := (isOpen_lt (continuous_abs.comp (continuous_re.comp continuous_fst)) continuous_const).inter
    (isOpen_lt continuous_const (continuous_re.comp continuous_snd))
  have hdef : tube {p : ℝ × ℝ | |p.1 + 1 / 2| < A ∧ σ < p.2 + 1 / 2} = V := by
    ext z
    simp [tube, centeredReal, V]
  refine ⟨σ, ?_, ?_, ?_⟩
  · rw [hdef]
    apply DifferentiableOn.analyticOnNhd_of_finiteDimensional _ hV
    intro z hz
    let T := ‖z‖ + 1
    let W := V ∩ {x : ℂ × ℂ | ‖x‖ < T}
    have hW : IsOpen W := hV.inter (isOpen_lt continuous_norm continuous_const)
    have hzW : z ∈ W := ⟨hz, by dsimp [T]; linarith⟩
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableOn.differentiableAt _ (hW.mem_nhds hzW)
    exact differentiableOn_tsum_of_uniform_majorant (hb.mul_right ((1 + T) ^ k)) hW
      (characterEllipticTerm_differentiable P E κ weight) (fun r x hx =>
        (hterm r x hx.1.1.le hx.1.2.le).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (add_le_add_right ((norm_fst_le x).trans hx.2.le) 1) _) (hb₀ r)))
  · intro K _ hK
    refine ⟨∑' r, b r, tsum_nonneg hb₀, k, fun z hz => ?_⟩
    have hz' : z ∈ V := hdef ▸ (show z ∈ tube _ from hK hz)
    have hmaj := hb.mul_right ((1 + ‖z.1‖) ^ k)
    have hp := fun r => hterm r z hz'.1.le hz'.2.le
    have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hp hmaj
    calc
      _ ≤ ∑' r, ‖characterEllipticTerm P E κ weight r z‖ := norm_tsum_le_tsum_norm hs
      _ ≤ ∑' r, b r * (1 + ‖z.1‖) ^ k := hs.tsum_le_tsum hp hmaj
      _ = (∑' r, b r) * (1 + ‖z.1‖) ^ k := tsum_mul_right
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (add_le_add_right (norm_fst_le z) 1) _) (tsum_nonneg hb₀)
  · intro z hz
    have hz' : z ∈ V := hdef ▸ hz
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun r => hterm r z hz'.1.le hz'.2.le) (hb.mul_right _)

/-- The actual weighted column is jointly holomorphic and has polynomial
growth on the initial elliptic tube. -/
theorem characterElliptic_analytic_and_growth {I : CurveInvariants} (F : RationalFrickeForms I)
    (hdiv : ∀ E, I.conductor E ∣ leastIntegralDiscriminant E) (P : DirichletInputs I)
    (E : RationalCurve) {κ : ℤ} (hκ : κ ≠ 0) (weight : ℕ → ℂ) (hweight : ∀ r, ‖weight r‖ ≤ 1)
    {A : ℝ} (hA : 0 ≤ A) :
    ∃ σ : ℝ, let U : Set (ℝ × ℝ) := {p | |p.1 + 1 / 2| < A ∧ σ < p.2 + 1 / 2}
      let f := fun z => ∑' r, characterEllipticTerm P E κ weight r z
      AnalyticOnNhd ℂ f (tube U) ∧ TubePolynomialGrowth f U := by
  obtain ⟨σ, ha, hg, _⟩ := characterElliptic_analytic_summable_and_growth F hdiv P E hκ weight hweight hA
  exact ⟨σ, ha, hg⟩

private theorem rationalIncompleteL_reflect_of_conductor_split {I : CurveInvariants}
    (F : RationalFrickeForms I) (hHasse : FiniteFieldHasseBound) (E : RationalCurve)
    (d : ℤ) {Q t : ℕ} (hcond : I.conductor (twistAt E d) = Q * t ^ 2)
    (s : ℂ) (hs : -(1 / 2 : ℝ) < s.re) (hs' : s.re < 1) :
    rationalIncompleteL I E d s =
      rationalIncompleteReflectionFactor I E d Q (-F.eigenvalue (twistAt E d)) s *
        (t : ℂ) ^ (1 - 2 * s) * rationalIncompleteL I E d (1 - s) := by
  let W := twistAt E d
  let N := I.conductor W
  let ε := -F.eigenvalue W
  have hN₀ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (I.conductor_pos W).ne'
  have hN (z : ℂ) : (N : ℂ) ^ z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hN₀)
  have hγ := ellipticGammaFactor_ne_zero hs
  have hcombine : (N : ℂ) ^ ((s + 1 / 2) / 2) * (N : ℂ) ^ (1 / 2 - s) =
      (N : ℂ) ^ ((1 - s + 1 / 2) / 2) := by
    rw [← Complex.cpow_add _ _ hN₀]
    congr 1
    ring
  have hsplit : (N : ℂ) ^ (1 / 2 - s) = (Q : ℂ) ^ (1 / 2 - s) * (t : ℂ) ^ (1 - 2 * s) := by
    change N = Q * t ^ 2 at hcond
    rw [hcond, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, Nat.cast_pow]
    congr 1
    rw [show (1 - 2 * s : ℂ) = (2 : ℕ) * (1 / 2 - s) by push_cast; ring,
      Complex.natCast_cpow_natCast_mul]
  have hL : I.lFunction W (s + 1 / 2) = ε * (N : ℂ) ^ (1 / 2 - s) *
      (ellipticGammaFactor (1 - s) / ellipticGammaFactor s) * I.lFunction W (1 - s + 1 / 2) := by
    apply mul_left_cancel₀ (hN ((s + 1 / 2) / 2))
    apply mul_left_cancel₀ hγ
    rw [show ellipticGammaFactor s * ((N : ℂ) ^ ((s + 1 / 2) / 2) * I.lFunction W (s + 1 / 2)) =
        rationalCompletedTwist I E d s by unfold rationalCompletedTwist; dsimp [N, W]; ring,
      F.rationalCompletedTwist_reflect E d s hs (hs'.trans (by norm_num))]
    unfold rationalCompletedTwist
    dsimp only [ε, N, W] at hcombine ⊢
    rw [← hcombine]
    field_simp [hγ]
  have hEuler := rationalOmittedPolynomialProduct_ne_zero_of_hasse hHasse W (2 * I.conductor E)
    (z := 1 - s + 1 / 2) (by simp; linarith)
  change I.lFunction (twistAt E d) _ = _ at hL
  unfold rationalIncompleteL rationalIncompleteReflectionFactor
  rw [hL, hsplit]
  nth_rw 1 [← div_mul_cancel₀ (rationalOmittedPolynomialProduct (twistAt E d)
    (2 * I.conductor E) (s + 1 / 2)) hEuler]
  dsimp [W, ε]
  ring

/-- Once conductor, root number and the omitted factors are identified within
a class, the actual general-character elliptic column has the first reflection. -/
theorem characterElliptic_class_reflectA {I : CurveInvariants} (F : RationalFrickeForms I)
    (hHasse : FiniteFieldHasseBound) (P : DirichletInputs I) (E : RationalCurve) (κ : ℤ)
    (weight : ℕ → ℂ) (representative : ℤ) (Q : ℕ)
    (hClass : ∀ r : ℕ, r ≠ 0 → r.Coprime (2 * I.conductor E) → weight r ≠ 0 →
      let W := twistAt E (κ * (squarefreePart r : ℤ))
      I.conductor W = Q * (squarefreePart r) ^ 2 ∧
      F.eigenvalue W = F.eigenvalue (twistAt E representative) ∧
      rationalOmittedPolynomialProduct W (2 * I.conductor E) =
        rationalOmittedPolynomialProduct (twistAt E representative) (2 * I.conductor E))
    (z : ℂ × ℂ) (hs : -(1 / 2 : ℝ) < z.1.re) (hs' : z.1.re < 1) :
    (∑' r, characterEllipticTerm P E κ weight r z) =
      rationalIncompleteReflectionFactor I E representative Q (-F.eigenvalue (twistAt E representative)) z.1 *
        ∑' r, characterEllipticTerm P E κ weight r (LocalFactors.reflectA z) := by
  let B := rationalIncompleteReflectionFactor I E representative Q (-F.eigenvalue (twistAt E representative)) z.1
  change _ = B * _
  rw [← tsum_mul_left]
  apply tsum_congr
  intro r
  by_cases hr : r ≠ 0 ∧ r.Coprime (2 * I.conductor E)
  · by_cases hw : weight r = 0
    · simp [characterEllipticTerm, hr, hw]
    obtain ⟨hcond, hRoot, hEuler⟩ := hClass r hr.1 hr.2 hw
    let d := κ * (squarefreePart r : ℤ)
    let m := squarePart r
    have hmult : rationalIncompleteReflectionFactor I E d Q (-F.eigenvalue (twistAt E d)) z.1 = B := by
      unfold B rationalIncompleteReflectionFactor
      rw [hRoot, hEuler]
    have hL := rationalIncompleteL_reflect_of_conductor_split F hHasse E d hcond z.1 hs hs'
    rw [hmult] at hL
    have hm : m ≠ 0 := by
      intro hm
      apply hr.1
      rw [← squarefreePart_mul_squarePart r hr.1, show squarePart r = 0 from hm, zero_pow (by decide : 2 ≠ 0), mul_zero]
    have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.1
    have hpow : (squarefreePart r : ℂ) ^ (1 - 2 * z.1) * (m : ℂ) ^ (2 * (1 - 2 * z.1)) =
        (r : ℂ) ^ (1 - 2 * z.1) := by
      have hm' : (m : ℂ) ^ (2 * (1 - 2 * z.1)) = ((m : ℂ) ^ (2 : ℕ)) ^ (1 - 2 * z.1) := by
        simpa only [Nat.cast_ofNat] using Complex.natCast_cpow_natCast_mul m 2 (1 - 2 * z.1)
      rw [hm', ← Nat.cast_pow, ← Complex.natCast_mul_natCast_cpow, ← Nat.cast_mul,
        show squarefreePart r * m ^ 2 = r from squarefreePart_mul_squarePart r hr.1]
    have hexp : (r : ℂ) ^ z.2 = (r : ℂ) ^ (z.2 + 2 * z.1 - 1) * (r : ℂ) ^ (1 - 2 * z.1) := by
      rw [← Complex.cpow_add _ _ hrC, show z.2 + 2 * z.1 - 1 + (1 - 2 * z.1) = z.2 by ring]
    have hrpow : (r : ℂ) ^ (1 - 2 * z.1) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hrC)
    simp only [characterEllipticTerm, ite_eq_left hr, LocalFactors.reflectA]
    change weight r * (rationalIncompleteL I E d z.1 * P.correction E d m z.1) / _ = _
    rw [hL, P.correction_functionalEquation E d hm]
    have heq : weight r * ((B * (squarefreePart r : ℂ) ^ (1 - 2 * z.1) * rationalIncompleteL I E d (1 - z.1)) *
          ((m : ℂ) ^ (2 * (1 - 2 * z.1)) * P.correction E d m (1 - z.1))) =
        (B * (weight r * (rationalIncompleteL I E d (1 - z.1) * P.correction E d m (1 - z.1)))) *
          ((squarefreePart r : ℂ) ^ (1 - 2 * z.1) * (m : ℂ) ^ (2 * (1 - 2 * z.1))) := by ring
    rw [heq, hpow, hexp, mul_div_mul_right _ _ hrpow, mul_div_assoc]
  · simp [characterEllipticTerm, hr]

end

end AbcLFunctions.DirichletSide
