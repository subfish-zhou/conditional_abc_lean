import TauCeti.NumberTheory.ModularForms.LFunction.FunctionalEquation
import AbcLFunctions.CompactIncompleteL
import AbcLFunctions.CompactTwistGrowth
import AbcLFunctions.CuspDecay
import AbcLFunctions.CentralFourierTail
import AbcLFunctions.EllipticModularL
import AbcLFunctions.EllipticReflectionGrowth
import AbcLFunctions.EllipticVerticalConvexity
import AbcLFunctions.EllipticSectorProjection
import AbcLFunctions.LocalEulerNonvanishing
import AbcLFunctions.Main
import AbcLFunctions.TwistDiscriminant

/-! Compact growth of the actual elliptic L-function from its Fricke attachment. -/

open Complex UpperHalfPlane CongruenceSubgroup TauCeti Set Filter Asymptotics MeasureTheory
open scoped BigOperators MatrixGroups ModularForm Topology

namespace AbcLFunctions

noncomputable section

abbrev Gamma0WeightTwo (N : ℕ) := CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2

private def scaledAxis {N : ℕ} (f : Gamma0WeightTwo N) (t : ℝ) : ℂ :=
  resToImagAxis (f : ℍ → ℂ) (t / Real.sqrt N)

private theorem scaledAxis_apply {N : ℕ} [NeZero N] (f : Gamma0WeightTwo N) {t : ℝ} (ht : 0 < t) :
    scaledAxis f t = f (ofComplex (Complex.I * (↑((Real.sqrt N)⁻¹ * t) : ℂ))) := by
  have ht' : 0 < t / Real.sqrt N := div_pos ht (Real.sqrt_pos.mpr (by exact_mod_cast NeZero.pos N))
  rw [scaledAxis, resToImagAxis_of_pos _ ht', ← div_eq_inv_mul,
    ofComplex_apply_of_im_pos (by simpa using ht')]

set_option maxHeartbeats 800000 in
private theorem scaledAxis_locallyIntegrable {N : ℕ} [NeZero N] (f : Gamma0WeightTwo N) :
    LocallyIntegrableOn (scaledAxis f) (Ioi 0) := by
  apply ContinuousOn.locallyIntegrableOn _ measurableSet_Ioi
  have hs : 0 < (Real.sqrt N)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast NeZero.pos N))
  have hAxis : ContinuousOn (fun t : ℝ => ofComplex (Complex.I * (↑((Real.sqrt N)⁻¹ * t) : ℂ))) (Ioi 0) :=
    continuousOn_ofComplex_I_mul.comp ((continuous_const.mul continuous_id).continuousOn)
      (fun t ht => mul_pos hs ht)
  exact ((ModularFormClass.continuous f).comp_continuousOn hAxis).congr
    (fun _ ht => scaledAxis_apply f ht)

private theorem scaledAxis_reflect {N : ℕ} [NeZero N] (f : Gamma0WeightTwo N) (η : ℂ)
    (hη : (f : ℍ → ℂ) ∣[(2 : ℤ)] frickeGL ℝ N = η • (f : ℍ → ℂ))
    {t : ℝ} (ht : 0 < t) : scaledAxis f (1 / t) = ((-η) * ↑(t ^ (2 : ℝ))) • scaledAxis f t := by
  have h := resToImagAxis_slash_frickeGL (N := N) (k := 2) (f : ℍ → ℂ) ht
  rw [hη, resToImagAxis_smul] at h
  have hi : Complex.I ^ (-(2 : ℤ)) = -1 := by
    rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by decide, zpow_natCast, I_sq, inv_neg_one]
  simp only [sub_self, zpow_zero, one_mul, hi] at h
  change η * scaledAxis f t = (-1 : ℂ) * (t : ℂ) ^ (-(2 : ℤ)) * scaledAxis f (1 / t) at h
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by decide, zpow_natCast] at h
  have htpow : t ^ (2 : ℝ) = t ^ (2 : ℕ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [smul_eq_mul, htpow, Complex.ofReal_pow]
  field_simp at h
  linear_combination h

private theorem scaledAxis_isBigO {N : ℕ} [NeZero N] (f : Gamma0WeightTwo N)
    (hcoeff : ∀ n : ℕ, n ≠ 0 → ‖(qExpansion 1 f).coeff n‖ ≤ (n : ℝ) ^ 3) (r : ℝ) :
    (scaledAxis f · - 0) =O[atTop] (· ^ r) := by
  have hQ : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast NeZero.pos N)
  have h := isBigO_gamma0_cuspForm_scaled f hcoeff hQ r
  exact h.congr' ((eventually_gt_atTop 0).mono (fun _ ht => (by simpa using (scaledAxis_apply f ht).symm)))
    EventuallyEq.rfl

private def frickePair {N : ℕ} [NeZero N] (f : Gamma0WeightTwo N) (η : ℂ)
    (hη : (f : ℍ → ℂ) ∣[(2 : ℤ)] frickeGL ℝ N = η • (f : ℍ → ℂ)) (hηnorm : ‖η‖ = 1)
    (hcoeff : ∀ n : ℕ, n ≠ 0 → ‖(qExpansion 1 f).coeff n‖ ≤ (n : ℝ) ^ 3) : WeakFEPair ℂ where
  f := scaledAxis f
  g := scaledAxis f
  k := 2
  ε := -η
  f₀ := 0
  g₀ := 0
  hf_int := scaledAxis_locallyIntegrable f
  hg_int := scaledAxis_locallyIntegrable f
  hk := by norm_num
  hε := neg_ne_zero.mpr (fun hz => by simp [hz] at hηnorm)
  h_feq _ ht := scaledAxis_reflect f η hη ht
  hf_top := scaledAxis_isBigO f hcoeff
  hg_top := scaledAxis_isBigO f hcoeff

/-- The weight-two Fricke involution has eigenvalue square one on a
normalized eigenform. -/
theorem sq_frickeEigenvalue_eq_one {N : ℕ} [NeZero N] (f : Gamma0WeightTwo N) (η : ℂ)
    (hη : (f : ℍ → ℂ) ∣[(2 : ℤ)] frickeGL ℝ N = η • (f : ℍ → ℂ))
    (h₁ : (qExpansion 1 f).coeff 1 = 1) : η ^ 2 = 1 := by
  have hnonzero : (f : ℍ → ℂ) ≠ 0 := fun h => by
    change (qExpansion 1 (f : ℍ → ℂ)).coeff 1 = 1 at h₁
    rw [h, qExpansion_zero, map_zero] at h₁
    exact zero_ne_one h₁
  have hex : ∃ z : ℍ, f z ≠ 0 := by
    by_contra! hzero
    exact hnonzero (funext hzero)
  obtain ⟨z, hz⟩ := hex
  have hscalar : frickeScalar N (2 : ℤ) = 1 := by
    rw [frickeScalar_eq]
    norm_num
  have h := frickeGL_sq_slash (N := N) (2 : ℤ) (f : ℍ → ℂ)
  rw [SlashAction.slash_mul, hη, ModularForm.smul_slash_of_det_pos _ val_det_frickeGL_pos,
    hη, hscalar, one_smul] at h
  have hm : (η * η) * f z = 1 * f z := by
    simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc, one_mul] using congrFun h z
  rw [pow_two]
  exact mul_right_cancel₀ hz hm

theorem norm_frickeEigenvalue_eq_one {N : ℕ} [NeZero N] (f : Gamma0WeightTwo N) (η : ℂ)
    (hη : (f : ℍ → ℂ) ∣[(2 : ℤ)] frickeGL ℝ N = η • (f : ℍ → ℂ))
    (h₁ : (qExpansion 1 f).coeff 1 = 1) : ‖η‖ = 1 := by
  have hsq : ‖η‖ ^ 2 = (1 : ℝ) ^ 2 := by
    simpa using congrArg norm (sq_frickeEigenvalue_eq_one f η hη h₁)
  simpa [abs_of_nonneg (norm_nonneg η)] using (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq

local instance conductorNeZero (I : CurveInvariants) (E : RationalCurve) :
    NeZero (I.conductor E) := ⟨(I.conductor_pos E).ne'⟩

/-- At its actual conductor, the attached weight-two form matches all
Hasse–Weil coefficients and is a Fricke eigenform. -/
structure RationalFrickeForms (I : CurveInvariants) where
  form : ∀ E : RationalCurve, Gamma0WeightTwo (I.conductor E)
  eigenvalue : RationalCurve → ℂ
  coeff_eq : ∀ E n, (qExpansion 1 (form E)).coeff n = (E.val.LFunction n : ℂ)
  fricke_eq : ∀ E, (form E : ℍ → ℂ) ∣[(2 : ℤ)] frickeGL ℝ (I.conductor E) =
    eigenvalue E • (form E : ℍ → ℂ)

variable {I : CurveInvariants}

theorem RationalFrickeForms.norm_eigenvalue (F : RationalFrickeForms I) (E : RationalCurve) :
    ‖F.eigenvalue E‖ = 1 :=
  norm_frickeEigenvalue_eq_one (F.form E) (F.eigenvalue E) (F.fricke_eq E)
    (by rw [F.coeff_eq, rationalLFunction_coeff_one, Int.cast_one])

private def RationalFrickeForms.pair (F : RationalFrickeForms I) (E : RationalCurve) : WeakFEPair ℂ :=
  frickePair (F.form E) (F.eigenvalue E) (F.fricke_eq E) (F.norm_eigenvalue E)
    (fun n hn => by rw [F.coeff_eq]; exact norm_rationalLFunction_le_cube E hn)

private theorem RationalFrickeForms.pair_strong (F : RationalFrickeForms I) (E : RationalCurve) :
    IsStrongFEPair (F.pair E) := ⟨rfl, rfl⟩

private theorem RationalFrickeForms.completed_eq (F : RationalFrickeForms I) (E : RationalCurve)
    {u : ℂ} (hu : u ≠ 0) :
    (F.pair E).Λ u * (2 / Gammaℂ u) = ((I.conductor E : ℂ) ^ (u / 2)) * I.lFunction E u := by
  have hk : (0 : ℤ) < 2 := by decide
  obtain ⟨he, hs⟩ := cuspForm_L_eq_elliptic_series E (I.conductor E) (F.form E) (F.coeff_eq E)
  have hL : ModularForm.L hk (F.form E) = I.lFunction E := entire_eq_of_eq_rightHalfPlane
    he (I.lFunction_entire E) 2 (fun z hz => (hs z hz).trans (I.lFunction_eq_series E z hz).symm)
  rw [(F.pair_strong E).Λ_eq]
  change (F.form E).frickeCompletedL ((I.conductor E).toPNat (I.conductor_pos E)) u *
    (2 / Gammaℂ u) = _
  rw [CuspForm.frickeCompletedL_eq_cpow_mul_Λ _ _ hk, mul_assoc,
    ← ModularForm.L_apply_of_ne_zero hk (F.form E) hu, hL]
  rfl

/-- The central Hasse–Weil value is the exponentially smoothed sum on page 19.
The arithmetic normalization uses the integral coefficient at `n` divided by `n`.
The weight-two root number is minus the normalized Fricke eigenvalue. -/
theorem RationalFrickeForms.centralValue_eq_smoothed_series (F : RationalFrickeForms I)
    (E : RationalCurve) :
    I.lFunction E 1 = (1 - F.eigenvalue E) * ∑' n : ℕ,
      (E.val.LFunction n : ℂ) / n *
        (Real.exp (-(2 * Real.pi / Real.sqrt (I.conductor E)) * n) : ℝ) := by
  let Q := Real.sqrt (I.conductor E)
  let r := 2 * Real.pi / Q
  have hQ : 0 < Q := Real.sqrt_pos.mpr (by exact_mod_cast I.conductor_pos E)
  have hr : 0 < r := div_pos (mul_pos (by norm_num) Real.pi_pos) hQ
  let A := ∫ t in Ioi (1 : ℝ), scaledAxis (F.form E) t
  have htail := hasSum_scaled_cusp_period (F.form E) (fun n hn => by
    rw [F.coeff_eq]; exact norm_rationalLFunction_le_cube E hn) hQ
  have hSum : HasSum (fun n : ℕ => (E.val.LFunction n : ℂ) / n *
      (Real.exp (-r * n) : ℝ)) ((r : ℂ) * A) := by
    refine (htail.mul_left (r : ℂ)).congr_fun (fun n => ?_)
    rw [F.coeff_eq]
    change _ = (r : ℂ) * (_ / ((r : ℂ) * n) * _)
    by_cases hn : n = 0
    · simp [hn]
    · have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      change _ / (n : ℂ) * (Real.exp (-r * n) : ℝ) =
        (r : ℂ) * (_ / ((r : ℂ) * n) * (Real.exp (-r * n) : ℝ))
      field_simp
  have hsplit := strongFEPair_split_at_one (F.pair E) (F.pair_strong E) 1
  have hk : ((F.pair E).k : ℂ) - 1 = 1 := by change ((2 : ℝ) : ℂ) - 1 = 1; norm_num
  change (F.pair E).Λ 1 = mellin ((Ici (1 : ℝ)).indicator (scaledAxis (F.form E))) 1 +
    -F.eigenvalue E * mellin ((Ioi (1 : ℝ)).indicator (scaledAxis (F.form E))) _ at hsplit
  rw [hk] at hsplit
  simp only [mellin, sub_self, cpow_zero, one_smul, setIntegral_indicator measurableSet_Ici,
    setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (show Ici (1 : ℝ) ⊆ Ioi 0 from
      Ici_subset_Ioi.mpr zero_lt_one), inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one),
    integral_Ici_eq_integral_Ioi] at hsplit
  have hperiod : (F.pair E).Λ 1 = (1 - F.eigenvalue E) * A := by
    change _ = A + -F.eigenvalue E * A at hsplit
    rw [hsplit]; ring
  have hscale : (I.conductor E : ℂ) ^ ((1 : ℂ) / 2) = (Q : ℂ) := by
    dsimp [Q]
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg _)]
    push_cast
    rfl
  have hcomp := F.completed_eq E (u := 1) one_ne_zero
  rw [hperiod, hscale, Gammaℂ_one] at hcomp
  change I.lFunction E 1 = (1 - F.eigenvalue E) * ∑' n : ℕ,
    (E.val.LFunction n : ℂ) / n * (Real.exp (-r * n) : ℝ)
  rw [hSum.tsum_eq]
  have hQc := Complex.ofReal_ne_zero.mpr hQ.ne'
  have hπ := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  dsimp [r]
  push_cast
  field_simp at hcomp ⊢
  linear_combination -hcomp

/-- The matched Fricke form gives the weight-two functional equation for
the actual Hasse–Weil L-function on the overlap of the two gamma factors. -/
theorem RationalFrickeForms.rationalCompletedTwist_reflect (F : RationalFrickeForms I)
    (E : RationalCurve) (d : ℤ) (s : ℂ)
    (hs : -(1 / 2 : ℝ) < s.re) (hs' : s.re < 3 / 2) :
    rationalCompletedTwist I E d s =
      -F.eigenvalue (twistAt E d) * rationalCompletedTwist I E d (1 - s) := by
  let W := twistAt E d
  have hcomp (z : ℂ) (hz : -(1 / 2 : ℝ) < z.re) :
      (F.pair W).Λ (z + 1 / 2) = rationalCompletedTwist I E d z := by
    have hu' : 0 < (z + 1 / 2).re := by simp; linarith
    have hu : z + 1 / 2 ≠ 0 := fun h => by
      rw [h, zero_re] at hu'
      exact (lt_irrefl _) hu'
    have hgamma : Gammaℂ (z + 1 / 2) ≠ 0 := fun h =>
      ellipticGammaFactor_ne_zero hz (by rw [ellipticGammaFactor, h, zero_div])
    have hcancel : (2 / Gammaℂ (z + 1 / 2)) * (Gammaℂ (z + 1 / 2) / 2) = 1 := by
      rw [div_mul_div_comm, mul_comm (2 : ℂ), div_self (mul_ne_zero hgamma (by norm_num))]
    calc
      _ = ((F.pair W).Λ (z + 1 / 2) * (2 / Gammaℂ (z + 1 / 2))) *
          (Gammaℂ (z + 1 / 2) / 2) := by rw [mul_assoc, hcancel, mul_one]
      _ = _ := by
        rw [F.completed_eq W hu]
        unfold rationalCompletedTwist ellipticGammaFactor
        change _ = ((I.conductor W : ℂ) ^ ((z + 1 / 2) / 2)) *
          (Gammaℂ (z + 1 / 2) / 2) * I.lFunction W (z + 1 / 2)
        ring
  have hz' : -(1 / 2 : ℝ) < (1 - s).re := by simp; linarith
  have h := (F.pair W).functional_equation (1 - s + 1 / 2)
  have harg : ((F.pair W).k : ℂ) - (1 - s + 1 / 2) = s + 1 / 2 := by
    change (2 : ℂ) - (1 - s + 1 / 2) = _
    ring
  have hself : (F.pair W).symm.Λ = (F.pair W).Λ :=
    (F.pair_strong W).symm_Λ_eq.trans (F.pair_strong W).Λ_eq.symm
  rw [harg, hcomp s hs, hself, hcomp (1 - s) hz'] at h
  exact h

/-- Apply the first functional equation to an actual summand, using the
attached Fricke form and the finite-field Hasse bound. The conductor identity
is the separate arithmetic input. -/
theorem RationalFrickeForms.term_reflectA (F : RationalFrickeForms I)
    (hHasse : FiniteFieldHasseBound) (P : DirichletInputs I)
    (E : RationalCurve) (i : ℤ × ℕ) {Q : ℕ}
    (hcond : I.conductor (twistAt E i.1) = Q * i.1.natAbs ^ 2)
    (s w : ℂ) (hs : -(1 / 2 : ℝ) < s.re) (hs' : s.re < 1) :
    P.term E s w i =
      rationalIncompleteReflectionFactor I E i.1 Q (-F.eigenvalue (twistAt E i.1)) s *
        P.term E (LocalFactors.reflectA (s, w)).1 (LocalFactors.reflectA (s, w)).2 i :=
  P.term_reflectA_of_hasse_and_completed hHasse E i hcond s w _ hs hs'
    (F.rationalCompletedTwist_reflect E i.1 s hs (hs'.trans (by norm_num)))

set_option maxHeartbeats 1200000 in
/-- The Mellin split and the actual Fourier coefficients bound the full
elliptic L-function uniformly on compacts by a power of its conductor. -/
theorem RationalFrickeForms.compact_growth (F : RationalFrickeForms I) :
    ∀ A : ℝ, 0 < A → ∃ C κ : ℝ, 0 ≤ C ∧ 0 ≤ κ ∧ ∀ (E : RationalCurve) (u : ℂ),
      1 ≤ u.re → ‖u‖ ≤ A → ‖I.lFunction E u‖ ≤ C * (I.conductor E : ℝ) ^ κ := by
  intro A hA
  let Q (E : RationalCurve) := Real.sqrt (I.conductor E)
  have hQ (E : RationalCurve) : 0 < Q E := Real.sqrt_pos.mpr (by exact_mod_cast I.conductor_pos E)
  have hε (E : RationalCurve) : ‖(F.pair E).ε‖ ≤ 1 := by
    change ‖-F.eigenvalue E‖ ≤ 1
    rw [norm_neg, F.norm_eigenvalue]
  have hTail (E : RationalCurve) (t : ℝ) (ht : 1 ≤ t) :
      ‖scaledAxis (F.form E) t‖ ≤ cuspDecayConstant * Q E ^ (5 : ℝ) * Real.exp (-((Q E)⁻¹ * t)) := by
    rw [scaledAxis_apply _ (zero_lt_one.trans_le ht)]
    exact norm_gamma0_cuspForm_scaled_decay (F.form E)
      (fun n hn => by rw [F.coeff_eq]; exact norm_rationalLFunction_le_cube E hn) (hQ E) ht
  obtain ⟨C, hC, H⟩ := compactGrowth_of_strongFEPair_expBounds F.pair F.pair_strong
    (fun _ => rfl) hε Q hQ cuspDecayConstant_nonneg hTail hTail A hA.le
  refine ⟨C, (5 + A + 2) / 2, hC, by positivity, fun E u hu hAu => ?_⟩
  have hu₀ : u ≠ 0 := fun h => by norm_num [h] at hu
  have hN : (1 : ℝ) ≤ I.conductor E := by exact_mod_cast I.conductor_pos E
  have hN₁ : 1 ≤ ‖(I.conductor E : ℂ) ^ (u / 2)‖ := by
    rw [show (I.conductor E : ℂ) = (((I.conductor E : ℕ) : ℝ) : ℂ) by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hN)]
    have hure : (u / 2).re = u.re / 2 := by norm_num [Complex.div_re, Complex.normSq_apply]
    rw [hure]
    exact Real.one_le_rpow hN (by linarith)
  have h := H E u hAu
  rw [F.completed_eq E hu₀, norm_mul] at h
  have hpow : Q E ^ (5 + A + 2) = (I.conductor E : ℝ) ^ ((5 + A + 2) / 2) := by
    change (Real.sqrt (I.conductor E)) ^ (5 + A + 2) = _
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1
    ring
  exact (le_mul_of_one_le_left (norm_nonneg _) hN₁).trans (by simpa only [hpow] using h)

/-- The Fricke attachment and the conductor/discriminant comparison supply
the compact-growth field for the actual incomplete twists. -/
theorem RationalFrickeForms.incomplete_compact_growth (F : RationalFrickeForms I)
    (hdiv : ∀ E, I.conductor E ∣ leastIntegralDiscriminant E) (P : DirichletInputs I)
    (E : RationalCurve) :
    ∀ A : ℝ, 0 < A → ∃ C κ : ℝ, 0 ≤ C ∧ ∀ s : ℂ,
      (1 / 2 : ℝ) ≤ s.re → ‖s‖ ≤ A → ∀ d : ℤ, TwistAdmissible (I.conductor E) d →
      ‖P.incompleteL E d s‖ ≤ C * (d.natAbs : ℝ) ^ κ := by
  apply P.incomplete_compact_growth_of_conductor E 6 _ (twist_conductor_le_sixth_power hdiv E)
  intro A hA
  obtain ⟨C, κ, hC, hκ, h⟩ := F.compact_growth A hA
  exact ⟨C, κ, hC, hκ, fun d u _ hu huA => h (twistAt E d) u hu huA⟩

/-- The full weight-two functional equation on the left of zero. Writing it
with reciprocal Gamma factors also covers the trivial zeros. -/
theorem RationalFrickeForms.full_lFunction_reflect_left (F : RationalFrickeForms I)
    (E : RationalCurve) (u : ℂ) (hu : u.re < 0) :
    I.lFunction E u = -F.eigenvalue E * (I.conductor E : ℂ) ^ (1 - u) *
      (Gammaℂ (2 - u) / Gammaℂ u) * I.lFunction E (2 - u) := by
  let v : ℂ := 2 - u
  let N : ℂ := I.conductor E
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr (I.conductor_pos E).ne'
  have hv : 0 < v.re := by simp [v]; linarith
  have hu₀ : u ≠ 0 := fun h => by simp [h] at hu
  have hv₀ : v ≠ 0 := fun h => by simp [h] at hv
  have hΓ : Gammaℂ v ≠ 0 := by
    unfold Gammaℂ
    exact mul_ne_zero (mul_ne_zero (by norm_num) (cpow_ne_zero_iff.mpr (Or.inl
      (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)))))
      (Gamma_ne_zero_of_re_pos hv)
  have hLambda : (F.pair E).Λ u = -F.eigenvalue E * (F.pair E).Λ v := by
    have h := (F.pair E).functional_equation v
    have harg : ((F.pair E).k : ℂ) - v = u := by change (2 : ℂ) - (2 - u) = u; ring
    have hself : (F.pair E).symm.Λ = (F.pair E).Λ :=
      (F.pair_strong E).symm_Λ_eq.trans (F.pair_strong E).Λ_eq.symm
    rw [harg, hself] at h
    exact h
  have hvComp : (F.pair E).Λ v = N ^ (v / 2) * I.lFunction E v * (Gammaℂ v / 2) := by
    calc
      _ = ((F.pair E).Λ v * (2 / Gammaℂ v)) * (Gammaℂ v / 2) := by
        rw [mul_assoc, div_mul_div_comm, mul_comm (2 : ℂ), div_self (mul_ne_zero hΓ (by norm_num)), mul_one]
      _ = _ := by rw [F.completed_eq E hv₀]
  have hPow : N ^ (v / 2) = N ^ (u / 2) * N ^ (1 - u) := by
    rw [← cpow_add _ _ hN]
    congr 1
    dsimp [v]
    ring
  apply mul_left_cancel₀ (cpow_ne_zero_iff.mpr (Or.inl hN) : N ^ (u / 2) ≠ 0)
  change N ^ (u / 2) * I.lFunction E u = N ^ (u / 2) *
    (-F.eigenvalue E * N ^ (1 - u) * (Gammaℂ v / Gammaℂ u) * I.lFunction E v)
  rw [← F.completed_eq E hu₀, hLambda, hvComp, hPow]
  simp only [div_eq_mul_inv]
  ring

/-- The completed Mellin tails and reciprocal Gamma bound give the
exponential order needed to apply Phragmén–Lindelöf to the actual L-function. -/
theorem RationalFrickeForms.full_exponential_growth (F : RationalFrickeForms I) {A : ℝ}
    (hA : 0 ≤ A) :
    ∃ C H κ : ℝ, 0 ≤ C ∧ 0 ≤ H ∧ 0 ≤ κ ∧ ∀ (E : RationalCurve) (u : ℂ),
      |u.re| ≤ A → 1 ≤ |u.im| →
      ‖I.lFunction E u‖ ≤ C * (I.conductor E : ℝ) ^ κ * Real.exp (H * |u.im|) := by
  obtain ⟨G, H, hG, hH, hGamma⟩ := norm_two_div_gammaComplex_le_exp_strip hA
  let C := 2 * cuspDecayConstant * Real.Gamma (A + 2)
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (mul_nonneg (by norm_num) cuspDecayConstant_nonneg)
      (Real.Gamma_pos_of_pos (by positivity)).le
  refine ⟨C * G, H, (5 + A + 2) / 2 + A / 2, by positivity, hH, by positivity,
    fun E u hu him => ?_⟩
  let Q : ℝ := Real.sqrt (I.conductor E)
  have hN₁ : 1 ≤ (I.conductor E : ℝ) := by exact_mod_cast I.conductor_pos E
  have hN : 0 < (I.conductor E : ℝ) := zero_lt_one.trans_le hN₁
  have hQ : 0 < Q := Real.sqrt_pos.mpr hN
  have hε : ‖(F.pair E).ε‖ ≤ 1 := by change ‖-F.eigenvalue E‖ ≤ 1; rw [norm_neg, F.norm_eigenvalue]
  have hTail (t : ℝ) (ht : 1 ≤ t) :
      ‖scaledAxis (F.form E) t‖ ≤ cuspDecayConstant * Q ^ (5 : ℝ) * Real.exp (-(Q⁻¹ * t)) := by
    rw [scaledAxis_apply _ (zero_lt_one.trans_le ht)]
    exact norm_gamma0_cuspForm_scaled_decay (F.form E)
      (fun n hn => by rw [F.coeff_eq]; exact norm_rationalLFunction_le_cube E hn) hQ ht
  have hLambda : ‖(F.pair E).Λ u‖ ≤ C * (I.conductor E : ℝ) ^ ((5 + A + 2) / 2) := by
    have h := norm_strongFEPair_lambda_le_of_abs_re (F.pair E) (F.pair_strong E) rfl hε
      hA hu hQ cuspDecayConstant_nonneg hTail hTail
    have hpow : Q ^ (5 + A + 2) = (I.conductor E : ℝ) ^ ((5 + A + 2) / 2) := by
      dsimp [Q]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN.le]
      congr 1
      ring
    simpa only [C, hpow] using h
  have hu₀ : u ≠ 0 := fun h => by norm_num [h] at him
  have hComp := F.completed_eq E hu₀
  have hn₀ : (I.conductor E : ℂ) ^ (u / 2) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (I.conductor_pos E).ne'))
  have hEq : I.lFunction E u = (F.pair E).Λ u * (2 / Gammaℂ u) / (I.conductor E : ℂ) ^ (u / 2) := by
    rw [hComp, mul_div_cancel_left₀ _ hn₀]
  have hInvN : ‖(I.conductor E : ℂ) ^ (u / 2)‖⁻¹ ≤ (I.conductor E : ℝ) ^ (A / 2) := by
    rw [norm_natCast_cpow_of_pos (I.conductor_pos E), div_ofNat_re, ← Real.rpow_neg hN.le]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith [(abs_le.mp hu).1])
  rw [hEq, norm_div, norm_mul, div_eq_mul_inv]
  calc
    _ ≤ (C * (I.conductor E : ℝ) ^ ((5 + A + 2) / 2) * (G * Real.exp (H * |u.im|))) *
      (I.conductor E : ℝ) ^ (A / 2) :=
        mul_le_mul (mul_le_mul hLambda (hGamma u hu) (norm_nonneg _) (by positivity))
          hInvN (by positivity) (by positivity)
    _ = _ := by rw [Real.rpow_add hN]; ring

/-- The full Hasse–Weil L-function has polynomial height and conductor
growth on a bounded vertical strip, derived from the attached Fricke form. -/
theorem RationalFrickeForms.full_lFunction_vertical_growth (F : RationalFrickeForms I) {A : ℝ}
    (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ (E : RationalCurve) (u : ℂ), |u.re| ≤ A →
      ‖I.lFunction E u‖ ≤ C * (I.conductor E : ℝ) ^ (A + 5) * (1 + |u.im|) ^ k := by
  let a := -A - 4
  let b := A + 6
  have ha : a < 0 := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a, b]; linarith
  have hb : 5 ≤ b := by dsimp [b]; linarith
  obtain ⟨G, hG, k, hGamma⟩ := ellipticGammaFactor_reflection_strip_bound
    (a := a - 1 / 2) (b := a - 1 / 2) (by linarith)
  obtain ⟨C, H, κ, hC, hH, _, hExp⟩ := F.full_exponential_growth (A := b) (by linarith)
  let Z := ∑' n : ℕ, 1 / (n : ℝ) ^ 2
  let D := (1 + G) * Z
  let T := (4 * (|a| + |b| + 1)) ^ k
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  refine ⟨D * T, by positivity, k, fun E u hu => ?_⟩
  let N : ℝ := I.conductor E
  have hN : 1 ≤ N := by dsimp [N]; exact_mod_cast I.conductor_pos E
  have hPower : 1 ≤ N ^ (A + 5) := Real.one_le_rpow hN (by positivity)
  have hRight (z : ℂ) (hz : z.re = b) :
      ‖I.lFunction E z‖ ≤ (D * N ^ (A + 5)) * (1 + |z.im|) ^ k := by
    have hb' : 5 ≤ z.re := hz ▸ hb
    refine (I.norm_lFunction_le_of_re_five E hb').trans ?_
    have hZD : Z ≤ D := le_mul_of_one_le_left hZ (le_add_of_nonneg_right hG)
    exact hZD.trans ((le_mul_of_one_le_right hD hPower).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _)))))
  have hLeft (z : ℂ) (hz : z.re = a) :
      ‖I.lFunction E z‖ ≤ (D * N ^ (A + 5)) * (1 + |z.im|) ^ k := by
    have hPos : 5 ≤ (2 - z).re := by simp [hz, a]; linarith
    have hZeta := I.norm_lFunction_le_of_re_five E hPos
    have hGz : ‖Gammaℂ (2 - z) / Gammaℂ z‖ ≤ G * (1 + |z.im|) ^ k := by
      have hz' : (z - 1 / 2).re ∈ Icc (a - 1 / 2) (a - 1 / 2) := by simp [hz]
      have h := hGamma (z - 1 / 2) hz'
      simp only [ellipticGammaFactor, div_div_div_cancel_right₀ (by norm_num : (2 : ℂ) ≠ 0)] at h
      rw [sub_add_cancel, show 1 - (z - 1 / 2) + 1 / 2 = 2 - z by ring] at h
      simpa using h
    have hNz : ‖(I.conductor E : ℂ) ^ (1 - z)‖ = N ^ (A + 5) := by
      rw [norm_natCast_cpow_of_pos (I.conductor_pos E), sub_re, one_re, hz]
      congr 1
      dsimp [a]
      ring
    rw [F.full_lFunction_reflect_left E z (hz ▸ ha), norm_mul, norm_mul, norm_mul, norm_neg,
      F.norm_eigenvalue E, one_mul, hNz]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hGz (by positivity)) hZeta
      (norm_nonneg _) (by positivity)).trans ?_
    have hGZD : G * Z ≤ D :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hZ
    calc
      _ = (G * Z) * N ^ (A + 5) * (1 + |z.im|) ^ k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGZD (by positivity)) (by positivity)
  have hu' : u.re ∈ Icc a b := ⟨by dsimp [a]; linarith [(abs_le.mp hu).1],
    by dsimp [b]; linarith [(abs_le.mp hu).2]⟩
  have hGrowth : ∃ C' H' : ℝ, 0 ≤ C' ∧ 0 ≤ H' ∧ ∀ z : ℂ, z.re ∈ Icc a b → 1 ≤ |z.im| →
      ‖I.lFunction E z‖ ≤ C' * Real.exp (H' * |z.im|) := by
    refine ⟨C * N ^ κ, H, by positivity, hH, fun z hz him => hExp E z ?_ him⟩
    exact abs_le.mpr ⟨by dsimp [a, b] at *; linarith [hz.1], hz.2⟩
  exact (entire_strip_polynomial_bound (I.lFunction_entire E) hab (by positivity) k
    hLeft hRight hGrowth u hu').trans_eq (by dsimp [T]; ring)

/-- Passing to the actual incomplete twists preserves the polynomial
height bound. The finite omitted Euler product is controlled uniformly in
the twist, and the conductor bound gives a power of the twisting index. -/
theorem RationalFrickeForms.incomplete_vertical_growth (F : RationalFrickeForms I)
    (hdiv : ∀ E, I.conductor E ∣ leastIntegralDiscriminant E) (P : DirichletInputs I)
    (E : RationalCurve) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ s : ℂ, |s.re| ≤ A → ∀ d : ℤ,
      TwistAdmissible (I.conductor E) d →
      ‖P.incompleteL E d s‖ ≤ C * (d.natAbs : ℝ) ^ (6 * (A + 6)) * (1 + ‖s‖) ^ k := by
  obtain ⟨C, hC, k, hfull⟩ := F.full_lFunction_vertical_growth (A := A + 1) (by positivity)
  obtain ⟨B, hB, hlevel⟩ := twist_conductor_le_sixth_power hdiv E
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
  have hCond : (I.conductor (twistAt E d) : ℝ) ^ (A + 6) ≤
      B ^ (A + 6) * (d.natAbs : ℝ) ^ (6 * (A + 6)) := by
    calc
      _ ≤ (B * (d.natAbs : ℝ) ^ (6 : ℕ)) ^ (A + 6) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (hlevel d hd) (by positivity)
      _ = _ := by rw [Real.mul_rpow hB.le (by positivity), ← Real.rpow_natCast_mul (by positivity)]; rfl
  rw [P.incompleteL_eq_rational E hd, rationalIncompleteL, norm_mul]
  refine (mul_le_mul (hfull (twistAt E d) u hu) hEuler (norm_nonneg _) (by positivity)).trans ?_
  rw [show A + 1 + 5 = A + 6 by ring]
  calc
    _ ≤ C * (B ^ (A + 6) * (d.natAbs : ℝ) ^ (6 * (A + 6))) * (1 + ‖s‖) ^ k * U := by
      apply mul_le_mul_of_nonneg_right _ hU
      exact mul_le_mul (mul_le_mul_of_nonneg_left hCond hC)
        (pow_le_pow_left₀ (by positivity) (add_le_add_right hNorm 1) _) (by positivity) (by positivity)
    _ = _ := by ring

open Continuation in
/-- The actual s-first expansion and its bounded square-class projections are
analytic with polynomial growth on the full initial s tube. -/
theorem RationalFrickeForms.ellipticColumn_analytic_and_growth (F : RationalFrickeForms I)
    (hdiv : ∀ E, I.conductor E ∣ leastIntegralDiscriminant E) (P : DirichletInputs I)
    (E : RationalCurve) (weight : ℤ × ℕ → ℂ) (hWeight : ∀ i, ‖weight i‖ ≤ 1)
    {A : ℝ} (hA : 0 ≤ A) :
    ∃ σ : ℝ, let U : Set (ℝ × ℝ) := {p | |p.1 + 1 / 2| < A ∧ σ < p.2 + 1 / 2}
      AnalyticOnNhd ℂ (ellipticColumnSum P E weight) (tube U) ∧
      TubePolynomialGrowth (ellipticColumnSum P E weight) U := by
  obtain ⟨C, hC, k, hL⟩ := F.incomplete_vertical_growth hdiv P E hA
  let σ := max (6 + 2 * A) (6 * (A + 6) + 1) + 1
  refine ⟨σ, ellipticColumn_analytic_and_growth_of_twist_strip P E weight hWeight hA hC k hL ?_ ?_⟩
  · exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  · exact (le_max_right _ _).trans_lt (lt_add_one _)

/-- The actual s reflection for a square-class projected column. Only the
arithmetic comparison of twists within the class is required here. -/
theorem RationalFrickeForms.ellipticColumn_class_reflectA (F : RationalFrickeForms I)
    (hHasse : FiniteFieldHasseBound) (P : DirichletInputs I) (E : RationalCurve)
    (weight : ℤ × ℕ → ℂ) (representative : ℤ) (Q : ℕ)
    (hClass : ∀ i, SeriesIndex (I.conductor E) i → weight i ≠ 0 →
      I.conductor (twistAt E i.1) = Q * i.1.natAbs ^ 2 ∧
      F.eigenvalue (twistAt E i.1) = F.eigenvalue (twistAt E representative) ∧
      rationalOmittedPolynomialProduct (twistAt E i.1) (2 * I.conductor E) =
        rationalOmittedPolynomialProduct (twistAt E representative) (2 * I.conductor E))
    (z : ℂ × ℂ) (hs : -(1 / 2 : ℝ) < z.1.re) (hs' : z.1.re < 1) :
    ellipticColumnSum P E weight z =
      rationalIncompleteReflectionFactor I E representative Q (-F.eigenvalue (twistAt E representative)) z.1 *
        ellipticColumnSum P E weight (LocalFactors.reflectA z) := by
  classical
  let B := rationalIncompleteReflectionFactor I E representative Q (-F.eigenvalue (twistAt E representative)) z.1
  unfold ellipticColumnSum
  change _ = B * _
  rw [← tsum_mul_left]
  apply tsum_congr
  intro i
  by_cases hi : SeriesIndex (I.conductor E) i
  · by_cases hw : weight i = 0
    · simp [hw]
    obtain ⟨hcond, hRoot, hEuler⟩ := hClass i hi hw
    have hmult : rationalIncompleteReflectionFactor I E i.1 Q (-F.eigenvalue (twistAt E i.1)) z.1 = B := by
      unfold B rationalIncompleteReflectionFactor
      rw [hRoot, hEuler]
    rw [F.term_reflectA hHasse P E i hcond z.1 z.2 hs hs', hmult]
    change weight i * (B * P.term E (LocalFactors.reflectA z).1 (LocalFactors.reflectA z).2 i) = _
    ring
  · simp [DirichletInputs.term, hi]

/-- The class reflection holds as an analytic germ on the overlap once the
column is restricted to its two initial convergence regions. -/
theorem RationalFrickeForms.ellipticColumn_class_reflectA_germ (F : RationalFrickeForms I)
    (hHasse : FiniteFieldHasseBound) (P : DirichletInputs I) (E : RationalCurve)
    (weight : ℤ × ℕ → ℂ) (representative : ℤ) (Q : ℕ)
    (hClass : ∀ i, SeriesIndex (I.conductor E) i → weight i ≠ 0 →
      I.conductor (twistAt E i.1) = Q * i.1.natAbs ^ 2 ∧
      F.eigenvalue (twistAt E i.1) = F.eigenvalue (twistAt E representative) ∧
      rationalOmittedPolynomialProduct (twistAt E i.1) (2 * I.conductor E) =
        rationalOmittedPolynomialProduct (twistAt E representative) (2 * I.conductor E))
    (z : ℂ × ℂ) (hs : -(1 / 2 : ℝ) < z.1.re) (hs' : z.1.re < 1) :
    ellipticColumnSum P E weight =ᶠ[𝓝 z] fun v =>
      rationalIncompleteReflectionFactor I E representative Q (-F.eigenvalue (twistAt E representative)) v.1 *
        ellipticColumnSum P E weight (LocalFactors.reflectA v) := by
  have hRe : Continuous (fun v : ℂ × ℂ => v.1.re) := Complex.continuous_re.comp continuous_fst
  have hLeft : IsOpen {v : ℂ × ℂ | -(1 / 2 : ℝ) < v.1.re} := isOpen_lt continuous_const hRe
  have hRight : IsOpen {v : ℂ × ℂ | v.1.re < 1} := isOpen_lt hRe continuous_const
  have hOpen : IsOpen {v : ℂ × ℂ | -(1 / 2 : ℝ) < v.1.re ∧ v.1.re < 1} := hLeft.inter hRight
  filter_upwards [hOpen.mem_nhds ⟨hs, hs'⟩] with v hv
  exact F.ellipticColumn_class_reflectA hHasse P E weight representative Q hClass v hv.1 hv.2

open Continuation in
/-- The projected elliptic column has the analytic growth needed for
Lemma 2.1 at the paper's actual sign and square-class modulus. -/
theorem RationalFrickeForms.ellipticSector_analytic_and_growth (F : RationalFrickeForms I)
    (hdiv : ∀ E, I.conductor E ∣ leastIntegralDiscriminant E) (P : DirichletInputs I)
    (E : RationalCurve) (sector : CurveResidueSector I E) {A : ℝ} (hA : 0 ≤ A) :
    ∃ σ : ℝ, let U : Set (ℝ × ℝ) := {p | |p.1 + 1 / 2| < A ∧ σ < p.2 + 1 / 2}
      let f := ellipticColumnSum P E (ellipticColumnSectorWeight E sector)
      AnalyticOnNhd ℂ f (tube U) ∧ TubePolynomialGrowth f U :=
  F.ellipticColumn_analytic_and_growth hdiv P E _ (ellipticColumnSectorWeight_norm_le_one E sector) hA

/-- The s reflection acts diagonally on the actual sign and unit-square-class
projection as soon as the arithmetic comparisons for that class are known. -/
theorem RationalFrickeForms.ellipticSector_reflectA_germ (F : RationalFrickeForms I)
    (hHasse : FiniteFieldHasseBound) (P : DirichletInputs I) (E : RationalCurve)
    (sector : CurveResidueSector I E) (representative : ℤ) (Q : ℕ)
    (hClass : ∀ i : {j : ℤ × ℕ // SeriesIndex (I.conductor E) j}, ellipticColumnSector E i = sector →
      I.conductor (twistAt E i.val.1) = Q * i.val.1.natAbs ^ 2 ∧
      F.eigenvalue (twistAt E i.val.1) = F.eigenvalue (twistAt E representative) ∧
      rationalOmittedPolynomialProduct (twistAt E i.val.1) (2 * I.conductor E) =
        rationalOmittedPolynomialProduct (twistAt E representative) (2 * I.conductor E))
    (z : ℂ × ℂ) (hs : -(1 / 2 : ℝ) < z.1.re) (hs' : z.1.re < 1) :
    let f := ellipticColumnSum P E (ellipticColumnSectorWeight E sector)
    f =ᶠ[𝓝 z] fun v =>
      rationalIncompleteReflectionFactor I E representative Q (-F.eigenvalue (twistAt E representative)) v.1 *
        f (LocalFactors.reflectA v) := by
  apply F.ellipticColumn_class_reflectA_germ hHasse P E _ representative Q _ z hs hs'
  intro i hi hWeight
  exact hClass ⟨i, hi⟩ ((ellipticColumnSectorWeight_ne_zero_iff E sector ⟨i, hi⟩).mp hWeight)

/-- Once the arithmetic attachment is known, only the residue and the
growth of the continued double series are needed by the first-moment proof. -/
def FirstMomentInputs.ofFrickeForms {D : DoubleDirichlet I} (F : RationalFrickeForms I)
    (hdiv : ∀ E, I.conductor E ∣ leastIntegralDiscriminant E)
    (residue : RationalCurve → ℝ)
    (hResidue : ∀ E, CentralResidueClassData D E (residue E : ℂ))
    (hOrder : CentralFiniteOrder D) : FirstMomentInputs D where
  residue := residue
  residue_classes := hResidue
  incomplete_compact_growth := F.incomplete_compact_growth hdiv D.inputs
  finite_order := hOrder

#print axioms norm_frickeEigenvalue_eq_one
#print axioms RationalFrickeForms.compact_growth
#print axioms RationalFrickeForms.incomplete_compact_growth
#print axioms FirstMomentInputs.ofFrickeForms
#print axioms RationalFrickeForms.rationalCompletedTwist_reflect
#print axioms RationalFrickeForms.term_reflectA
#print axioms RationalFrickeForms.full_lFunction_vertical_growth
#print axioms RationalFrickeForms.incomplete_vertical_growth
#print axioms RationalFrickeForms.ellipticColumn_analytic_and_growth
#print axioms RationalFrickeForms.ellipticColumn_class_reflectA_germ
#print axioms RationalFrickeForms.ellipticSector_analytic_and_growth
#print axioms RationalFrickeForms.ellipticSector_reflectA_germ

end
end AbcLFunctions
