import AbcLFunctions.EulerRestoration
import AbcLFunctions.Satake
import Mathlib.NumberTheory.LSeries.Injectivity

/-! Construct the incomplete L-function from the full Hasse–Weil continuation. -/

open Filter ArithmeticFunction
open scoped BigOperators

namespace AbcLFunctions

noncomputable section

theorem rationalLFunction_coeff_one (E : RationalCurve) :
    E.val.LFunction 1 = 1 := by
  rw [rationalLFunction_eulerProduct E]
  exact IsMultiplicative.map_one <| ArithmeticFunction.isMultiplicative_eulerProduct _ fun v =>
    ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _
      ⟨rationalPlacePrime v, 1, Nat.prime_iff.mp (rationalPlacePrime_prime v), by decide, pow_one _⟩ _
      (by simp [PowerSeries.constantCoeff_invOfUnit])

/-- If convergence failed at a point of the initial half-plane, the
agreement with `LSeries` there would force the entire continuation to
vanish on an open strip. The Euler coefficient at one rules this out. -/
theorem rationalLFunction_summable_in_initial_halfPlane (I : CurveInvariants) (E : RationalCurve)
    {s : ℂ} (hs : 2 < s.re) :
    LSeriesSummable (fun n => (E.val.LFunction n : ℂ)) s := by
  let a := fun n => (E.val.LFunction n : ℂ)
  by_contra hn
  let b : ℝ := (2 + s.re) / 2
  have hb₂ : 2 < (b : ℂ).re := by simp [b]; linarith
  have hbs : (b : ℂ).re < s.re := by simp [b]; linarith
  have hneigh : I.lFunction E =ᶠ[nhds (b : ℂ)] 0 := by
    have h₁ : ∀ᶠ z : ℂ in nhds (b : ℂ), 2 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hb₂
    have h₂ : ∀ᶠ z : ℂ in nhds (b : ℂ), z.re < s.re :=
      (isOpen_lt Complex.continuous_re continuous_const).mem_nhds hbs
    filter_upwards [h₁, h₂] with z hz₁ hz₂
    rw [Pi.zero_apply, I.lFunction_eq_series E z hz₁, WeierstrassCurve.LSeries]
    exact LSeries.eq_zero_of_not_LSeriesSummable a z
      (fun hz => hn (LSeriesSummable.of_re_le_re hz₂.le hz))
  have hzero : I.lFunction E = 0 := AnalyticOnNhd.eq_of_eventuallyEq
    (fun z _ => (I.lFunction_entire E).analyticAt z)
    (fun z _ => (differentiable_const (0 : ℂ)).analyticAt z) hneigh
  have hlarge : (fun x : ℝ => LSeries a (x : ℂ)) =ᶠ[atTop] 0 := by
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
    have hx' : 2 < (x : ℂ).re := by simp; linarith
    have h := I.lFunction_eq_series E x hx'
    rw [hzero, Pi.zero_apply, WeierstrassCurve.LSeries] at h
    exact h.symm
  have habs : LSeries.abscissaOfAbsConv a < ⊤ :=
    (rationalLFunction_summable E (s := (5 : ℂ)) (by norm_num)).abscissaOfAbsConv_le.trans_lt
      (EReal.coe_lt_top _)
  have ha : a 1 = 0 := ((LSeries_eventually_eq_zero_iff'.mp hlarge).resolve_right habs.ne) 1 one_ne_zero
  dsimp only [a] at ha
  rw [rationalLFunction_coeff_one E, Int.cast_one] at ha
  exact one_ne_zero ha

/-- Multiply the entire Hasse–Weil continuation by the finite reciprocal
Euler polynomial product, with the paper's normalization `s + 1/2`. -/
def rationalIncompleteL (I : CurveInvariants) (E : RationalCurve) (d : ℤ) (s : ℂ) : ℂ :=
  I.lFunction (twistAt E d) (s + 1 / 2) *
    rationalOmittedPolynomialProduct (twistAt E d) (2 * I.conductor E) (s + 1 / 2)

theorem rationalIncompleteL_differentiable (I : CurveInvariants) (E : RationalCurve) (d : ℤ) :
    Differentiable ℂ (rationalIncompleteL I E d) :=
  ((I.lFunction_entire (twistAt E d)).comp (differentiable_id.add_const _)).mul
    ((rationalOmittedPolynomialProduct_differentiable _ _).comp (differentiable_id.add_const _))

set_option maxHeartbeats 1000000 in
theorem rationalIncompleteL_eq_series (I : CurveInvariants) (E : RationalCurve)
    (d : ℤ) {s : ℂ} (hs : 2 < s.re) :
    rationalIncompleteL I E d s = incompleteLSeries I E d s := by
  let W := twistAt E d
  let M := 2 * I.conductor E
  have hM : M ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (by decide) (I.conductor_pos E))
  have hRe : 2 < (s + 1 / 2).re := by simp; linarith
  have hsum := rationalLFunction_summable_in_initial_halfPlane I W hRe
  have hPoly := rationalOmittedPolynomialSeries_eval W M (s + 1 / 2)
  have hcoeff : ((coprimeTruncation W.val.LFunction M : ArithmeticFunction ℤ) :
      ArithmeticFunction ℂ) = (↑W.val.LFunction : ArithmeticFunction ℂ) *
        ↑(rationalOmittedPolynomialSeries W M) := by
    rw [← rationalLFunction_mul_omitted W hM, ArithmeticFunction.intCoe_mul]
  have htrunc : (fun n => if n.Coprime M then (W.val.LFunction n : ℂ) else 0) =
      (↑(coprimeTruncation W.val.LFunction M) : ArithmeticFunction ℂ) := by
    funext n
    change _ = (((if n.Coprime M then W.val.LFunction n else 0) : ℤ) : ℂ)
    by_cases hn : n.Coprime M <;> simp [hn]
  have hMul := ArithmeticFunction.LSeries_mul'
    (f := (↑W.val.LFunction : ArithmeticFunction ℂ))
    (g := (↑(rationalOmittedPolynomialSeries W M) : ArithmeticFunction ℂ)) hsum hPoly.1
  change I.lFunction W (s + 1 / 2) * rationalOmittedPolynomialProduct W M (s + 1 / 2) =
    incompleteLSeries I E d s
  rw [I.lFunction_eq_series W _ hRe, incompleteLSeries, ← hPoly.2]
  unfold WeierstrassCurve.LSeries
  rw [show (2 * I.conductor E) = M from rfl, htrunc, hcoeff, hMul]
  rfl

/-- Satake parameters and their arithmetic conditions on the good primes. -/
structure SatakeData (I : CurveInvariants) where
  alpha : RationalCurve → ℕ → ℂ
  beta : RationalCurve → ℕ → ℂ
  product : ∀ E p, p.Prime → p.Coprime (2 * I.conductor E) → alpha E p * beta E p = 1
  norm : ∀ E p, p.Prime → p.Coprime (2 * I.conductor E) → ‖alpha E p‖ = 1 ∧ ‖beta E p‖ = 1
  trace : ∀ E (p : ℕ), p.Prime → p.Coprime (2 * I.conductor E) →
    (Real.sqrt p : ℂ) * (alpha E p + beta E p) = (E.val.LFunction p : ℂ)

/-- The actual Hasse bound on the elliptic coefficients supplies the Satake data. -/
def SatakeData.ofHasse (I : CurveInvariants)
    (hHasse : ∀ E (p : ℕ), p.Prime → p.Coprime (2 * I.conductor E) →
      (E.val.LFunction p : ℝ) ^ 2 ≤ 4 * (p : ℝ)) : SatakeData I := by
  have hroots (E : RationalCurve) (p : ℕ) : ∃ α β : ℂ,
      (p.Prime → p.Coprime (2 * I.conductor E) → α * β = 1 ∧ ‖α‖ = 1 ∧ ‖β‖ = 1 ∧
        (Real.sqrt p : ℂ) * (α + β) = (E.val.LFunction p : ℂ)) := by
    by_cases h : p.Prime ∧ p.Coprime (2 * I.conductor E)
    · obtain ⟨α, β, hprod, hα, hβ, htrace, _⟩ :=
        satake_pair_of_hasse (Nat.cast_pos.mpr h.1.pos) (hHasse E p h.1 h.2)
      exact ⟨α, β, fun _ _ => ⟨hprod, hα, hβ, by simpa only [Complex.ofReal_intCast] using htrace⟩⟩
    · exact ⟨1, 1, fun hp hc => (h ⟨hp, hc⟩).elim⟩
  choose α β h using hroots
  exact ⟨α, β, fun E p hp hc => (h E p hp hc).1,
    fun E p hp hc => ⟨(h E p hp hc).2.1, (h E p hp hc).2.2.1⟩,
    fun E p hp hc => (h E p hp hc).2.2.2⟩

/-- No separate incomplete L-function or its analytic properties are needed
as inputs once the full Hasse–Weil continuation is given. -/
def DirichletInputs.ofSatake {I : CurveInvariants} (S : SatakeData I) : DirichletInputs I where
  alpha := S.alpha
  beta := S.beta
  satake_product := S.product
  satake_norm := S.norm
  satake_trace := S.trace
  incompleteL := rationalIncompleteL I
  incompleteL_entire E d _ := rationalIncompleteL_differentiable I E d
  incompleteL_eq_series E d _ _ hs := rationalIncompleteL_eq_series I E d hs

/-- Any continuation of the incomplete coefficient series agrees with
the canonical construction on an admissible twist. -/
theorem DirichletInputs.incompleteL_eq_rational {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) {d : ℤ} (hd : TwistAdmissible (I.conductor E) d) :
    P.incompleteL E d = rationalIncompleteL I E d := by
  apply AnalyticOnNhd.eq_of_eventuallyEq
    (fun z _ => (P.incompleteL_entire E d hd).analyticAt z)
    (fun z _ => (rationalIncompleteL_differentiable I E d).analyticAt z)
    (z₀ := (3 : ℂ))
  have h : ∀ᶠ z : ℂ in nhds (3 : ℂ), 2 < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  filter_upwards [h] with z hz
  exact (P.incompleteL_eq_series E d z hd hz).trans (rationalIncompleteL_eq_series I E d hz).symm

end
end AbcLFunctions
