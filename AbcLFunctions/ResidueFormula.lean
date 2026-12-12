import AbcLFunctions.LocalFactors
import AbcLFunctions.AnalyticCoefficients
import AbcLFunctions.CentralSlice
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Local factors, character poles, and sign cancellation for the residue computation in §3.2. -/

open Filter Set
open scoped BigOperators Topology
open Classical

namespace AbcLFunctions

noncomputable section

private theorem satake_quadratic_factor {R : Type*} [CommRing R]
    (α β v : R) (h : α * β = 1) :
    (1 + v)^2 - (α + β)^2 * v = (1 - α^2 * v) * (1 - β^2 * v) := by
  have h2 : α^2 * β^2 = 1 := by rw [← mul_pow, h, one_pow]
  linear_combination -2 * v * h - v^2 * h2

section LocalFactor

open LocalFactors

variable {K : Type*} [Field K]

/-- The denominator of the unramified symmetric-square Euler factor. -/
def symmetricSquareDenominator (α β u : K) : K :=
  (1 - u) * (1 - α^2 * u) * (1 - β^2 * u)

/-- The closed form of the even correction at the Dirichlet residue. -/
theorem uEven_specialize_invPrime (p α β u : K) (hp : p ≠ 0) (hSatake : α * β = 1)
    (hD : uDenominator p α β u (u / p) ≠ 0) :
    uEven p α β u (u / p) (u / p) = (symmetricSquareDenominator α β u)⁻¹ := by
  have hpv : p * (u / p) = u := by field_simp
  have hpuv : p * u * (u / p) = u^2 := by linear_combination u * hpv
  let L := symmetricSquareDenominator α β u
  let R := (1 + u) * ((1 - α^2 * (u / p)) * (1 - β^2 * (u / p)))
  have hL : L * R = uDenominator p α β u (u / p) := by
    dsimp [L, R, symmetricSquareDenominator, uDenominator]
    rw [hpuv]
    ring
  have hR : R ≠ 0 := by
    intro hz
    exact hD (by rw [← hL, hz, mul_zero])
  have hL0 : L ≠ 0 := by
    intro hz
    exact hD (by rw [← hL, hz, zero_mul])
  unfold uEven
  have hnum :
      (1 + u) * (1 + u / p) * (1 + u / p) -
        (α + β)^2 * (u / p) * (1 + p * (u / p)) = R := by
    rw [hpv]
    dsimp [R]
    rw [← satake_quadratic_factor α β (u / p) hSatake]
    ring
  rw [hnum, ← hL]
  change R / (L * R) = L⁻¹
  field_simp

/-- The rational identity (3.8) at the actual specialization Y = p⁻¹. -/
theorem localFactor_even_at_invPrime [CharZero K] (p α β x : K) (hp : p ≠ 0)
    (hSatake : α * β = 1)
    (hpos : localDenominator p (α * x) p⁻¹ (β * x) ≠ 0)
    (hneg : localDenominator p (-(α * x)) p⁻¹ (-(β * x)) ≠ 0)
    (hD : uDenominator p α β (x^2) (x^2 / p) ≠ 0) :
    (1 - p⁻¹) / 2 *
        (localFactor p (α*x) p⁻¹ (β*x) + localFactor p (-(α*x)) p⁻¹ (-(β*x))) =
      (symmetricSquareDenominator α β (x^2))⁻¹ := by
  have hy : p * x^2 * (p⁻¹)^2 = x^2 / p := by field_simp
  have h := localFactor_u_even p α β x p⁻¹ hSatake hpos hneg (hy ▸ hD)
  rw [hy, ← div_eq_mul_inv, uEven_specialize_invPrime p α β _ hp hSatake hD] at h
  convert h using 1; ring

open PowerSeries

private def lin (a : K) : PowerSeries K := C a * X
private def geom (a : K) : PowerSeries K := PowerSeries.mk fun n => a^n
private def geomEven (a : K) : PowerSeries K :=
  PowerSeries.mk fun n => if 2 ∣ n then a^(n / 2) else 0

private theorem geom_mul_one_sub_lin (a : K) : geom a * (1 - lin a) = 1 := by
  have hgeom : PowerSeries.rescale a (PowerSeries.mk (1 : ℕ → K)) = geom a := by
    ext n
    simp [geom, coeff_rescale]
  have h := congrArg (PowerSeries.rescale a) (PowerSeries.mk_one_mul_one_sub_eq_one K)
  simpa only [map_mul, map_sub, map_one, rescale_X, hgeom, lin] using h

private theorem one_add_X_mul_geomEven :
    (1 + PowerSeries.X) * geomEven (1 : K) = geom 1 := by
  rw [add_mul, one_mul]
  ext n
  cases n with
  | zero => simp [geomEven, geom]
  | succ n =>
    simp only [map_add, coeff_succ_X_mul, geomEven, geom, coeff_mk, one_pow]
    by_cases h : 2 ∣ n
    · have hn : ¬ 2 ∣ n + 1 := by omega
      simp [h, hn]
    · have hn : 2 ∣ n + 1 := by omega
      simp [h, hn]

/-- Formal power-series form of (3.8). It identifies every even correction coefficient,
including at primes that are omitted separately from the Dirichlet L-function. -/
theorem uEvenSeries_specialize_invPrime (p α β : K) (hp : p ≠ 0) (hSatake : α * β = 1) :
    uEvenSeries p α β p⁻¹ = geom 1 * geom (α^2) * geom (β^2) := by
  change ((1 + lin 1) * (1 + lin (p * (p⁻¹)^2)) * (1 + lin p⁻¹) -
      lin ((α + β)^2 * p⁻¹) * (1 + lin (p * p⁻¹))) *
    (geomEven (p^2 * (p⁻¹)^2) * geom (α^2) * geom (β^2) *
      geom (α^2 * (p * (p⁻¹)^2)) * geom (β^2 * (p * (p⁻¹)^2))) = _
  have hp1 : p * (p⁻¹)^2 = p⁻¹ := by field_simp
  have hp2 : p^2 * (p⁻¹)^2 = 1 := by field_simp
  rw [hp1, hp2, mul_inv_cancel₀ hp]
  have hnum :
      (1 + lin 1) * (1 + lin p⁻¹) * (1 + lin p⁻¹) -
        lin ((α + β)^2 * p⁻¹) * (1 + lin 1) =
      (1 + X) * ((1 - lin (α^2 * p⁻¹)) * (1 - lin (β^2 * p⁻¹))) := by
    have hC : (C α : PowerSeries K) * C β = 1 := by rw [← map_mul, hSatake, map_one]
    have h := satake_quadratic_factor (C α : PowerSeries K) (C β) (lin p⁻¹) hC
    simp only [lin, map_mul, map_pow, map_add, map_one, one_mul] at h ⊢
    linear_combination (1 + X) * h
  rw [hnum]
  calc
    _ = ((1 + X) * geomEven 1) * geom (α^2) * geom (β^2) *
        (geom (α^2 * p⁻¹) * (1 - lin (α^2 * p⁻¹))) *
        (geom (β^2 * p⁻¹) * (1 - lin (β^2 * p⁻¹))) := by ac_rfl
    _ = _ := by rw [one_add_X_mul_geomEven, geom_mul_one_sub_lin, geom_mul_one_sub_lin, mul_one, mul_one]

private theorem coeff_u_even (p α β Y : K) (j : ℕ) :
    uCoeff p α β Y (2 * j) = coeff j (uEvenSeries p α β Y) := by
  have h : Even (2 * j) := ⟨j, by omega⟩
  simp [uCoeff, h]

private theorem coeff_eval_mul (P Q : PowerSeries ℂ) (u : ℂ) (n : ℕ) :
    coeff n (P * Q) * u^n =
      ∑ kl ∈ Finset.antidiagonal n, (coeff kl.1 P * u^kl.1) * (coeff kl.2 Q * u^kl.2) := by
  rw [coeff_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro kl hkl
  nth_rw 1 [← Finset.mem_antidiagonal.mp hkl]
  rw [pow_add]
  ring

theorem powerSeries_eval_mul {P Q : PowerSeries ℂ} {u A B : ℂ}
    (hpn : Summable fun n => ‖coeff n P * u^n‖)
    (hqn : Summable fun n => ‖coeff n Q * u^n‖)
    (hp : HasSum (fun n => coeff n P * u^n) A)
    (hq : HasSum (fun n => coeff n Q * u^n) B) :
    Summable (fun n => ‖coeff n (P * Q) * u^n‖) ∧
      HasSum (fun n => coeff n (P * Q) * u^n) (A * B) := by
  have hs := summable_norm_sum_mul_antidiagonal_of_summable_norm hpn hqn
  have ht := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hpn hqn
  simp_rw [coeff_eval_mul]
  refine ⟨hs, ?_⟩
  rw [← hp.tsum_eq, ← hq.tsum_eq, ht]
  exact hs.of_norm.hasSum

private theorem geom_eval (a u : ℂ) (h : ‖a * u‖ < 1) :
    Summable (fun n => ‖coeff n (geom a) * u^n‖) ∧
      HasSum (fun n => coeff n (geom a) * u^n) ((1 - a * u)⁻¹) := by
  constructor
  · simpa only [geom, coeff_mk, mul_pow] using (summable_norm_geometric_of_norm_lt_one h)
  · simpa only [geom, coeff_mk, mul_pow] using (hasSum_geometric_of_norm_lt_one h)

/-- The convergent even-correction series at the residue is the normalized unramified
symmetric-square Euler factor. -/
theorem hasSum_uCrit_symSquare (p α β u : ℂ) (hp : p ≠ 0) (hSatake : α * β = 1)
    (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) (hu : ‖u‖ < 1) :
    HasSum (fun j : ℕ => uCoeff p α β p⁻¹ (2*j) * u^j)
      ((symmetricSquareDenominator α β u)⁻¹) := by
  obtain ⟨hn0, hs0⟩ := geom_eval 1 u (by simpa using hu)
  obtain ⟨hnα, hsα⟩ := geom_eval (α^2) u (by simpa [norm_mul, norm_pow, hα] using hu)
  obtain ⟨hnβ, hsβ⟩ := geom_eval (β^2) u (by simpa [norm_mul, norm_pow, hβ] using hu)
  obtain ⟨hn01, hs01⟩ := powerSeries_eval_mul hn0 hnα hs0 hsα
  have h := (powerSeries_eval_mul hn01 hnβ hs01 hsβ).2
  simp only [coeff_u_even, uEvenSeries_specialize_invPrime p α β hp hSatake]
  simpa [symmetricSquareDenominator, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc] using h

end LocalFactor

section CharacterResidue

open DirichletCharacter

/-- Coprime primitive conductors force both inducing characters to be trivial if the product
is principal. This is the character selection in §3.2. -/
theorem principal_mul_iff_of_coprime_conductors {m : ℕ} [NeZero m]
    (ψ χ : DirichletCharacter ℂ m) (hcop : Nat.Coprime ψ.conductor χ.conductor) :
    ψ * χ = 1 ↔ ψ = 1 ∧ χ = 1 := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2, one_mul]⟩
  have hψ : ψ = χ⁻¹ := by
    calc
      ψ = (ψ * χ) * χ⁻¹ := by group
      _ = χ⁻¹ := by rw [h, one_mul]
  have hχ : χ.conductor = 1 := by
    rwa [hψ, conductor_inv, Nat.coprime_self] at hcop
  have hχ' := eq_one_iff_conductor_eq_one.mpr hχ
  exact ⟨by simpa [hχ'] using hψ, hχ'⟩

/-- The product of the level-S character and the quadratic character of primitive conductor n₀
is principal exactly when the level-S character is trivial and n₀ = 1. -/
theorem selected_principal_character {m n₀ : ℕ} [NeZero m]
    (ψ χ : DirichletCharacter ℂ m) (hc : χ.conductor = n₀)
    (hcop : Nat.Coprime ψ.conductor n₀) : ψ * χ = 1 ↔ ψ = 1 ∧ n₀ = 1 := by
  simpa only [eq_one_iff_conductor_eq_one (χ := χ), hc] using
    principal_mul_iff_of_coprime_conductors ψ χ (hc ▸ hcop)

/-- Only the principal Dirichlet character contributes a residue. At level 2N its residue is
the finite product over S = {p : p divides 2N}. -/
theorem dirichlet_residue_principal_only {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) :
    Tendsto (fun w : ℂ => (w - 1) * χ.LFunction w) (𝓝[≠] (1 : ℂ))
      (𝓝 (if χ = 1 then ∏ p ∈ m.primeFactors, (1 - (p : ℂ)⁻¹) else 0)) := by
  by_cases hχ : χ = 1
  · subst χ
    simpa using (LFunctionTrivChar_residue_one (N := m))
  · rw [ite_eq_right hχ]
    have hsub : ContinuousAt (fun w : ℂ => w - 1) (1 : ℂ) := by fun_prop
    have h : ContinuousAt (fun w : ℂ => (w - 1) * χ.LFunction w) (1 : ℂ) :=
      hsub.mul ((differentiable_LFunction hχ 1).continuousAt)
    simpa using (h.tendsto.mono_left nhdsWithin_le_nhds)

/-- The residue on the Dirichlet axis of (2.10), term by term. Normal convergence is expressed
as a summable bound for the cleared terms, and each Dirichlet pole is evaluated by mathlib. -/
theorem residue_dirichlet_expansion {ι : Type*} (m : ι → ℕ) (hm : ∀ i, NeZero (m i))
    (χ : ∀ i, DirichletCharacter ℂ (m i)) (U : ι → ℂ → ℂ)
    (hU : ∀ i, ContinuousAt (U i) 1)
    {bound : ι → ℝ} (hbound : Summable bound)
    (hdom : ∀ᶠ w : ℂ in 𝓝[≠] (1 : ℂ), ∀ i,
      ‖U i w * ((w - 1) * @DirichletCharacter.LFunction (m i) (hm i) (χ i) w)‖ ≤ bound i) :
    Tendsto (fun w : ℂ => (w - 1) * ∑' i, U i w * @DirichletCharacter.LFunction (m i) (hm i) (χ i) w)
      (𝓝[≠] (1 : ℂ))
      (𝓝 (∑' i, U i 1 * (if χ i = 1 then ∏ p ∈ (m i).primeFactors, (1 - (p : ℂ)⁻¹) else 0))) := by
  have hlim (i) := ((hU i).tendsto.mono_left nhdsWithin_le_nhds).mul
    (@dirichlet_residue_principal_only (m i) (hm i) (χ i))
  have h := tendsto_tsum_of_dominated_convergence hbound hlim hdom
  simpa only [← tsum_mul_left, mul_left_comm] using h

end CharacterResidue

section IntersectingPoles

/-- In the local coordinates u = w − 1 and v = 2s + w − 2, varying w at fixed s follows
the line (t, x + t). The cleared holomorphic function on the w = 1 axis is determined by these
residue limits. The functional equation then determines its values on the reflected axis.
Continuity and the diagonal derivative give the residue of the central restriction. -/
theorem diagonal_residue_from_dirichlet_axis
    {F Z : ℂ × ℂ → ℂ} {A B : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : ℂ × ℂ) R))
    (hA : ContinuousAt A 0) (hB : ContinuousAt B 0)
    (hreg : ∀ p ∈ Metric.ball (0 : ℂ × ℂ) R, p.1 ≠ 0 → p.2 ≠ 0 →
      F p = p.1 * p.2 * Z p)
    (hreflect : ∀ p ∈ Metric.ball (0 : ℂ × ℂ) R, p.1 ≠ 0 → p.2 ≠ 0 →
      F p = B (p.2 - p.1) * F p.swap)
    (haxis : ∀ x : ℂ, ‖x‖ < R → x ≠ 0 →
      Tendsto (fun t : ℂ => t * Z (t, x + t)) (𝓝[≠] (0 : ℂ)) (𝓝 (A x))) :
    Tendsto (fun t : ℂ => t * Z (t, t)) (𝓝[≠] (0 : ℂ)) (𝓝 ((1 + B 0) * A 0)) := by
  have ht0 : Tendsto (fun t : ℂ => t) (𝓝[≠] (0 : ℂ)) (𝓝 0) := nhdsWithin_le_nhds
  have ht_ne : ∀ᶠ t : ℂ in 𝓝[≠] (0 : ℂ), t ≠ 0 := self_mem_nhdsWithin
  have hx_ball (x : ℂ) (hx : ‖x‖ < R) : (0, x) ∈ Metric.ball (0 : ℂ × ℂ) R := by
    simpa [Metric.mem_ball, dist_eq_norm, Prod.norm_def] using hx
  have hy_ball (x : ℂ) (hx : ‖x‖ < R) : (x, 0) ∈ Metric.ball (0 : ℂ × ℂ) R := by
    simpa [Metric.mem_ball, dist_eq_norm, Prod.norm_def] using hx
  have hax (x : ℂ) (hx : ‖x‖ < R) (hxn : x ≠ 0) :
      F (0, x) = x * A x ∧ F (x, 0) = B (-x) * (x * A x) := by
    have hxt : Tendsto (fun t : ℂ => x + t) (𝓝[≠] (0 : ℂ)) (𝓝 x) := by
      simpa using tendsto_const_nhds.add ht0
    have hxt_ne : ∀ᶠ t : ℂ in 𝓝[≠] (0 : ℂ), x + t ≠ 0 :=
      hxt.eventually (isOpen_compl_singleton.mem_nhds hxn)
    have hp₁ : Tendsto (fun t : ℂ => (t, x + t)) (𝓝[≠] (0 : ℂ)) (𝓝 (0, x)) :=
      ht0.prodMk_nhds hxt
    have hp₂ : Tendsto (fun t : ℂ => (x + t, t)) (𝓝[≠] (0 : ℂ)) (𝓝 (x, 0)) :=
      hxt.prodMk_nhds ht0
    have hc₁ := hF.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (hx_ball x hx))
    have hc₂ := hF.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (hy_ball x hx))
    have hlt₁ : Tendsto (fun t : ℂ => F (t, x + t)) (𝓝[≠] (0 : ℂ)) (𝓝 (F (0, x))) :=
      hc₁.tendsto.comp hp₁
    have hlt₂ : Tendsto (fun t : ℂ => F (x + t, t)) (𝓝[≠] (0 : ℂ)) (𝓝 (F (x, 0))) :=
      hc₂.tendsto.comp hp₂
    have hltA := hxt.mul (haxis x hx hxn)
    have hltB := hltA.const_mul (B (-x))
    have hball₁ := hp₁.eventually (Metric.isOpen_ball.mem_nhds (hx_ball x hx))
    have hball₂ := hp₂.eventually (Metric.isOpen_ball.mem_nhds (hy_ball x hx))
    have hEq₁ : (fun t : ℂ => (x + t) * (t * Z (t, x + t))) =ᶠ[𝓝[≠] (0 : ℂ)]
        (fun t => F (t, x + t)) := by
      filter_upwards [hball₁, ht_ne, hxt_ne] with t hball ht ht'
      rw [hreg (t, x + t) hball ht ht']
      ring
    have hEq₂ : (fun t : ℂ => B (-x) * ((x + t) * (t * Z (t, x + t)))) =ᶠ[𝓝[≠] (0 : ℂ)]
        (fun t => F (x + t, t)) := by
      filter_upwards [hball₂, ht_ne, hxt_ne, hEq₁] with t hball ht ht' hsame
      rw [hreflect (x + t, t) hball ht' ht]
      change B (-x) * ((x + t) * (t * Z (t, x + t))) = B (t - (x + t)) * F (t, x + t)
      rw [show t - (x + t) = -x by ring, ← hsame]
    exact ⟨tendsto_nhds_unique hlt₁ (hltA.congr' hEq₁),
      tendsto_nhds_unique hlt₂ (hltB.congr' hEq₂)⟩
  have hsmall : ∀ᶠ t : ℂ in 𝓝[≠] (0 : ℂ), ‖t‖ < R := by
    have hb := ht0.eventually (Metric.ball_mem_nhds (0 : ℂ) hR)
    simpa only [Metric.mem_ball, dist_zero_right] using hb
  have haxE : ∀ᶠ t : ℂ in 𝓝[≠] (0 : ℂ),
      F (0, t) = t * A t ∧ F (t, 0) = B (-t) * (t * A t) := by
    filter_upwards [hsmall, ht_ne] with t ht hn
    exact hax t ht hn
  have hF0 := hF.differentiableAt (Metric.ball_mem_nhds (0 : ℂ × ℂ) hR)
  have hzero : F (0, 0) = 0 := by
    have hf := hF0.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := (0 : ℂ))).prodMk_nhds ht0)
    have hp := ht0.mul (hA.tendsto.mono_left nhdsWithin_le_nhds)
    have heq := tendsto_nhds_unique hf (hp.congr' (haxE.mono fun _ h => h.1.symm))
    change F (0, 0) = 0 * A 0 at heq
    simpa only [zero_mul] using heq
  have ha : HasDerivAt (fun t : ℂ => F (0, t)) (A 0) 0 := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    apply (hA.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [haxE, ht_ne] with t ht ht'
    simp [slope_def_field, hzero, ht.1, ht']
  have hb : HasDerivAt (fun t : ℂ => F (t, 0)) (B 0 * A 0) 0 := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    have hB' := hB.tendsto.comp (ht0.neg)
    apply (hB'.mul (hA.tendsto.mono_left nhdsWithin_le_nhds)).congr'
    filter_upwards [haxE, ht_ne] with t ht ht'
    simp [slope_def_field, hzero, ht.2, mul_left_comm, ht']
  have hdiag : ∀ᶠ t : ℂ in 𝓝[≠] (0 : ℂ), F (t, t) = t^2 * Z (t, t) := by
    have hp : Tendsto (fun t : ℂ => (t, t)) (𝓝[≠] (0 : ℂ)) (𝓝 (0, 0)) := ht0.prodMk_nhds ht0
    filter_upwards [hp.eventually (Metric.ball_mem_nhds (0 : ℂ × ℂ) hR), ht_ne] with t ht htn
    rw [hreg (t, t) ht htn htn, pow_two]
  have h := residue_of_transverse_poles hF0 hzero hb ha hdiag
  convert h using 2; ring

end IntersectingPoles

section SeriesCoordinates

private def residueCoordinates (p : ℂ × ℂ) : ℂ × ℂ :=
  ((1 + p.2 - p.1) / 2, 1 + p.1)

private theorem differentiable_residueCoordinates : Differentiable ℂ residueCoordinates := by
  unfold residueCoordinates
  fun_prop

private theorem polarFactor_residueCoordinates (p : ℂ × ℂ) :
    LocalFactors.polarFactor (residueCoordinates p) = (1 + p.1) * (1 + p.2) * (p.1 * p.2) := by
  simp only [LocalFactors.polarFactor, LocalFactors.polarCoordinate, residueCoordinates]
  ring

private theorem reflectA_residueCoordinates (p : ℂ × ℂ) :
    LocalFactors.reflectA (residueCoordinates p) = residueCoordinates p.swap := by
  apply Prod.ext <;> simp only [LocalFactors.reflectA, residueCoordinates, Prod.swap] <;> ring

private theorem residue_shift_add :
    Tendsto (fun t : ℂ => 1 + t) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (1 : ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have ht : Tendsto (fun t : ℂ => t) (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℂ)) := nhdsWithin_le_nhds
    simpa only [add_zero] using tendsto_const_nhds.add ht
  · filter_upwards [(self_mem_nhdsWithin : ∀ᶠ t : ℂ in 𝓝[≠] 0, t ≠ 0)] with t ht
    simpa using ht

private theorem residue_shift_sub :
    Tendsto (fun w : ℂ => w - 1) (𝓝[≠] (1 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have ht : Tendsto (fun w : ℂ => w) (𝓝[≠] (1 : ℂ)) (𝓝 (1 : ℂ)) := nhdsWithin_le_nhds
    simpa only [sub_self] using ht.sub_const (1 : ℂ)
  · filter_upwards [(self_mem_nhdsWithin : ∀ᶠ w : ℂ in 𝓝[≠] 1, w ≠ 1)] with w hw
    exact sub_ne_zero.mpr hw

/-- Recover the central residue of a sign/square-class component from its entire
four-factor regularization, its fixed-s Dirichlet residues, and the first reflection equation.
The regularization is used in the original (s,w) coordinates. -/
theorem central_residue_from_dirichlet_expansion_on_strip
    {Z : ℂ → ℂ → ℂ} {H : ℂ × ℂ → ℂ} {A B : ℂ → ℂ}
    (hH : Differentiable ℂ H)
    (hreg : ∀ p : ℂ × ℂ, LocalFactors.polarFactor p ≠ 0 →
      H p = LocalFactors.polarFactor p * Z p.1 p.2)
    (hA : ContinuousAt A (1 / 2 : ℂ)) (hB : ContinuousAt B (1 / 2 : ℂ))
    (hreflect : ∀ p : ℂ × ℂ, 0 < p.1.re → p.1.re < 1 → LocalFactors.polarFactor p ≠ 0 →
      Z p.1 p.2 = B p.1 * Z (LocalFactors.reflectA p).1 (LocalFactors.reflectA p).2)
    (hAxis : ∀ s : ℂ, ‖2 * s - 1‖ < (1 / 2 : ℝ) → s ≠ 1 / 2 →
      Tendsto (fun w : ℂ => (w - 1) * Z s w) (𝓝[≠] (1 : ℂ)) (𝓝 (A s))) :
    Tendsto (fun w : ℂ => (w - 1) * Z (1 / 2) w)
      (𝓝[≠] (1 : ℂ)) (𝓝 ((1 + B (1 / 2)) * A (1 / 2))) := by
  let r : ℝ := 1 / 2
  let q : ℂ × ℂ → ℂ := fun p => (1 + p.1) * (1 + p.2)
  let F : ℂ × ℂ → ℂ := fun p => H (residueCoordinates p) / q p
  let Z' : ℂ × ℂ → ℂ := fun p => Z (residueCoordinates p).1 (residueCoordinates p).2
  let A' : ℂ → ℂ := fun x => A ((1 + x) / 2)
  let B' : ℂ → ℂ := fun x => B ((1 + x) / 2)
  have hr : 0 < r := by norm_num [r]
  have hq (p : ℂ × ℂ) (hp : p ∈ Metric.ball 0 r) : q p ≠ 0 := by
    have hn : max ‖p.1‖ ‖p.2‖ < r := by
      simpa [Metric.mem_ball, dist_eq_norm, Prod.norm_def] using hp
    have hne (x : ℂ) (hx : ‖x‖ < r) : 1 + x ≠ 0 := by
      intro he
      have hxe : x = -1 := by linear_combination he
      rw [hxe, norm_neg, norm_one] at hx
      norm_num [r] at hx
    exact mul_ne_zero (hne p.1 ((le_max_left _ _).trans_lt hn))
      (hne p.2 ((le_max_right _ _).trans_lt hn))
  have hqd : Differentiable ℂ q := by dsimp [q]; fun_prop
  have hFp : DifferentiableOn ℂ F (Metric.ball 0 r) := by
    simp only [F, div_eq_mul_inv]
    exact (hH.comp differentiable_residueCoordinates).differentiableOn.mul
      (hqd.differentiableOn.inv hq)
  have hAp : ContinuousAt A' 0 := by
    have hc : ContinuousAt (fun x : ℂ => (1 + x) / 2) 0 := by fun_prop
    exact hA.comp_of_eq hc (by simp)
  have hBp : ContinuousAt B' 0 := by
    have hc : ContinuousAt (fun x : ℂ => (1 + x) / 2) 0 := by fun_prop
    exact hB.comp_of_eq hc (by simp)
  have hpolar (p : ℂ × ℂ) (hp : p ∈ Metric.ball 0 r) (hu : p.1 ≠ 0) (hv : p.2 ≠ 0) :
      LocalFactors.polarFactor (residueCoordinates p) ≠ 0 := by
    rw [polarFactor_residueCoordinates]
    exact mul_ne_zero (hq p hp) (mul_ne_zero hu hv)
  have hregp (p : ℂ × ℂ) (hp : p ∈ Metric.ball 0 r) (hu : p.1 ≠ 0) (hv : p.2 ≠ 0) :
      F p = p.1 * p.2 * Z' p := by
    dsimp only [F]
    rw [hreg _ (hpolar p hp hu hv), polarFactor_residueCoordinates]
    change q p * (p.1 * p.2) * Z' p / q p = _
    field_simp [hq p hp]
  have hrefp (p : ℂ × ℂ) (hp : p ∈ Metric.ball 0 r) (hu : p.1 ≠ 0) (hv : p.2 ≠ 0) :
      F p = B' (p.2 - p.1) * F p.swap := by
    have hps : p.swap ∈ Metric.ball 0 r := by
      simpa [Metric.mem_ball, dist_eq_norm, Prod.norm_def, Prod.swap, max_comm] using hp
    have hnorm : max ‖p.1‖ ‖p.2‖ < r := by simpa [Metric.mem_ball, dist_eq_norm, Prod.norm_def] using hp
    have hp₁ := abs_lt.mp ((Complex.abs_re_le_norm p.1).trans_lt ((le_max_left _ _).trans_lt hnorm))
    have hp₂ := abs_lt.mp ((Complex.abs_re_le_norm p.2).trans_lt ((le_max_right _ _).trans_lt hnorm))
    have hre : (residueCoordinates p).1.re = (1 + p.2.re - p.1.re) / 2 := by
      simp only [residueCoordinates, Complex.div_ofNat_re, Complex.sub_re, Complex.add_re, Complex.one_re]
    have hz := hreflect (residueCoordinates p) (by rw [hre]; dsimp [r] at hp₁ hp₂; linarith)
      (by rw [hre]; dsimp [r] at hp₁ hp₂; linarith) (hpolar p hp hu hv)
    rw [reflectA_residueCoordinates] at hz
    have harg : (residueCoordinates p).1 = (1 + (p.2 - p.1)) / 2 := by
      simp only [residueCoordinates]
      ring
    rw [harg] at hz
    have hzp : Z' p = B' (p.2 - p.1) * Z' p.swap := by
      dsimp only [Z', B']
      rw [harg]
      exact hz
    rw [hregp p hp hu hv, hregp p.swap hps hv hu, hzp]
    simp only [Prod.swap]
    ring
  have haxp (x : ℂ) (hx : ‖x‖ < r) (hxn : x ≠ 0) :
      Tendsto (fun t : ℂ => t * Z' (t, x + t)) (𝓝[≠] (0 : ℂ)) (𝓝 (A' x)) := by
    let s : ℂ := (1 + x) / 2
    have hs : 2 * s - 1 = x := by dsimp [s]; ring
    have hsn : s ≠ 1 / 2 := by
      intro he
      apply hxn
      rw [he] at hs
      linear_combination -hs
    have ht := (hAxis s (by rw [hs]; exact hx) hsn).comp residue_shift_add
    have heq (t : ℂ) : (residueCoordinates (t, x + t)).1 = s := by
      simp only [residueCoordinates, s]
      ring
    apply ht.congr'
    filter_upwards with t
    change (1 + t - 1) * Z s (1 + t) =
      t * Z (residueCoordinates (t, x + t)).1 (residueCoordinates (t, x + t)).2
    rw [heq, show 1 + t - 1 = t by ring]
    rfl
  have h := diagonal_residue_from_dirichlet_axis hr hFp hAp hBp hregp hrefp haxp
  have hdiag (t : ℂ) : (residueCoordinates (t, t)).1 = 1 / 2 := by
    simp only [residueCoordinates, add_sub_cancel_right]
  have hA₀ : A' 0 = A (1 / 2) := by simp [A']
  have hB₀ : B' 0 = B (1 / 2) := by simp [B']
  rw [hA₀, hB₀] at h
  apply (h.comp residue_shift_sub).congr'
  filter_upwards with w
  change (w - 1) * Z (residueCoordinates (w - 1, w - 1)).1
    (residueCoordinates (w - 1, w - 1)).2 = _
  rw [hdiag, show (residueCoordinates (w - 1, w - 1)).2 = w by
    simp [residueCoordinates]]

theorem central_residue_from_dirichlet_expansion
    {Z : ℂ → ℂ → ℂ} {H : ℂ × ℂ → ℂ} {A B : ℂ → ℂ}
    (hH : Differentiable ℂ H)
    (hreg : ∀ p : ℂ × ℂ, LocalFactors.polarFactor p ≠ 0 →
      H p = LocalFactors.polarFactor p * Z p.1 p.2)
    (hA : ContinuousAt A (1 / 2 : ℂ)) (hB : ContinuousAt B (1 / 2 : ℂ))
    (hreflect : ∀ p : ℂ × ℂ, LocalFactors.polarFactor p ≠ 0 →
      Z p.1 p.2 = B p.1 * Z (LocalFactors.reflectA p).1 (LocalFactors.reflectA p).2)
    (hAxis : ∀ s : ℂ, ‖2 * s - 1‖ < (1 / 2 : ℝ) → s ≠ 1 / 2 →
      Tendsto (fun w : ℂ => (w - 1) * Z s w) (𝓝[≠] (1 : ℂ)) (𝓝 (A s))) :
    Tendsto (fun w : ℂ => (w - 1) * Z (1 / 2) w)
      (𝓝[≠] (1 : ℂ)) (𝓝 ((1 + B (1 / 2)) * A (1 / 2))) :=
  central_residue_from_dirichlet_expansion_on_strip hH hreg hA hB (fun p _ _ => hreflect p) hAxis

/-- Apply the residue adapter directly to the regularized entire double Dirichlet series. -/
theorem DoubleDirichlet.central_residue_from_dirichlet_expansion {I : CurveInvariants}
    (D : DoubleDirichlet I) (E : RationalCurve) {A B : ℂ → ℂ}
    (hA : ContinuousAt A (1 / 2 : ℂ)) (hB : ContinuousAt B (1 / 2 : ℂ))
    (hreflect : ∀ p : ℂ × ℂ, LocalFactors.polarFactor p ≠ 0 →
      D.Z E p.1 p.2 = B p.1 * D.Z E (LocalFactors.reflectA p).1 (LocalFactors.reflectA p).2)
    (hAxis : ∀ s : ℂ, ‖2 * s - 1‖ < (1 / 2 : ℝ) → s ≠ 1 / 2 →
      Tendsto (fun w : ℂ => (w - 1) * D.Z E s w) (𝓝[≠] (1 : ℂ)) (𝓝 (A s))) :
    Tendsto (fun w : ℂ => (w - 1) * D.Z E (1 / 2) w)
      (𝓝[≠] (1 : ℂ)) (𝓝 ((1 + B (1 / 2)) * A (1 / 2))) := by
  obtain ⟨_, hH, hreg⟩ := D.regularized_entire E
  exact AbcLFunctions.central_residue_from_dirichlet_expansion hH hreg hA hB hreflect hAxis

end SeriesCoordinates

section RootNumbers

variable {G : Type*} [CommGroup G]

/-- The sign of an elliptic-column index. The Boolean label is true for a positive parameter. -/
def signedUnit (s : Bool) : ℤˣ := if s then 1 else -1

private theorem minus_unit_sq : (-1 : ℤˣ) * -1 = 1 := by
  apply Units.ext
  norm_num

private theorem signedUnit_not (s : Bool) : signedUnit (!s) = (-1 : ℤˣ) * signedUnit s := by
  cases s <;> simp [signedUnit]

/-- The sign and square-class involution \((\sigma,C) \mapsto (-\sigma,[-1]C)\). -/
def oppositeRootClass (signClass : ℤˣ →* G) : Bool × G ≃ Bool × G where
  toFun z := (!z.1, signClass (-1) * z.2)
  invFun z := (!z.1, signClass (-1) * z.2)
  left_inv := by
    rintro ⟨s, c⟩
    change (!!s, signClass (-1) * (signClass (-1) * c)) = (s, c)
    simp only [Bool.not_not, Prod.mk.injEq, true_and]
    rw [← mul_assoc, ← map_mul, minus_unit_sq, map_one, one_mul]
  right_inv := by
    rintro ⟨s, c⟩
    change (!!s, signClass (-1) * (signClass (-1) * c)) = (s, c)
    simp only [Bool.not_not, Prod.mk.injEq, true_and]
    rw [← mul_assoc, ← map_mul, minus_unit_sq, map_one, one_mul]

/-- The coprime-twist root-number formula used in §3.2. The function epsilon gives the
root number of the twist by the unit sigma times delta. The function chi encodes the local values
of the character of the normalized signed discriminant. -/
def rootNumberByClass (S : Finset ℕ) (signClass : ℤˣ →* G) (δ : G →* ℤˣ)
    (epsilon : ℤˣ → ℝ) (conductor : ℤˣ → ℕ) (chi : G → ℕ → ℝ)
    (z : Bool × G) : ℝ :=
  let twist := signedUnit z.1 * δ z.2
  let dClass := signClass (δ z.2) * z.2
  epsilon twist * ((δ z.2 : ℤ) : ℝ) *
    ∏ p ∈ S, (chi dClass p) ^ (conductor twist).factorization p

/-- Under the opposite-class pairing the underlying twist and signed discriminant class agree.
The root numbers thus differ by the sign of delta. -/
theorem rootNumberByClass_opposite (S : Finset ℕ) (signClass : ℤˣ →* G) (δ : G →* ℤˣ)
    (hδ : δ (signClass (-1)) = -1)
    (epsilon : ℤˣ → ℝ) (conductor : ℤˣ → ℕ) (chi : G → ℕ → ℝ) (z : Bool × G) :
    rootNumberByClass S signClass δ epsilon conductor chi (oppositeRootClass signClass z) =
      -rootNumberByClass S signClass δ epsilon conductor chi z := by
  have hδ' : δ (signClass (-1) * z.2) = (-1 : ℤˣ) * δ z.2 := by rw [map_mul, hδ]
  have htwist : signedUnit (!z.1) * δ (signClass (-1) * z.2) = signedUnit z.1 * δ z.2 := by
    rw [signedUnit_not, hδ']
    calc
      _ = ((-1 : ℤˣ) * -1) * (signedUnit z.1 * δ z.2) := by ac_rfl
      _ = _ := by rw [minus_unit_sq, one_mul]
  have hdClass : signClass (δ (signClass (-1) * z.2)) * (signClass (-1) * z.2) =
      signClass (δ z.2) * z.2 := by
    rw [hδ', map_mul]
    calc
      _ = (signClass (-1) * signClass (-1)) * (signClass (δ z.2) * z.2) := by ac_rfl
      _ = _ := by rw [← map_mul, minus_unit_sq, map_one, one_mul]
  have hsign : ((δ (signClass (-1) * z.2) : ℤ) : ℝ) = -((δ z.2 : ℤ) : ℝ) := by
    simp [hδ']
  change epsilon _ * ((δ (signClass (-1) * z.2) : ℤ) : ℝ) * (∏ p ∈ S, _ ^ _) =
    -rootNumberByClass S signClass δ epsilon conductor chi z
  unfold rootNumberByClass
  simp only [oppositeRootClass, Equiv.coe_fn_mk]
  rw [htwist, hdClass, hsign]
  ring

/-- The root-number factors in (3.10) average to one by the explicit local-class pairing. -/
theorem mean_residue_of_rootNumber_formula [Fintype G] (S : Finset ℕ)
    (signClass : ℤˣ →* G) (δ : G →* ℤˣ) (hδ : δ (signClass (-1)) = -1)
    (epsilon : ℤˣ → ℝ) (conductor : ℤˣ → ℕ) (chi : G → ℕ → ℝ) (A : ℝ) :
    A / (2 * (Fintype.card G : ℝ)) *
      (∑ z : Bool × G, (1 + rootNumberByClass S signClass δ epsilon conductor chi z)) = A :=
  paired_residue_average (oppositeRootClass signClass)
    (rootNumberByClass S signClass δ epsilon conductor chi)
    (rootNumberByClass_opposite S signClass δ hδ epsilon conductor chi) A

/-- The averaged residue in (3.7) from the Dirichlet-axis residue in (3.9) and the scalar
reflection of each local class. The four-factor regularization is supplied in the original
coordinates, and the calculation gives the unaveraged Euler factor value at the center. -/
theorem central_residue_signClass_average_on_strip [Fintype G] (S : Finset ℕ)
    (signClass : ℤˣ →* G) (δ : G →* ℤˣ) (hδ : δ (signClass (-1)) = -1)
    (epsilon : ℤˣ → ℝ) (conductor : ℤˣ → ℕ) (chi : G → ℕ → ℝ)
    (Z : Bool × G → ℂ → ℂ → ℂ) (A : ℂ → ℂ) (B : Bool × G → ℂ → ℂ)
    (hA : ContinuousAt A (1 / 2 : ℂ)) (hB : ∀ z, ContinuousAt (B z) (1 / 2 : ℂ))
    (hBval : ∀ z, B z (1 / 2) = (rootNumberByClass S signClass δ epsilon conductor chi z : ℂ))
    (hCleared : ∀ z, ∃ H : ℂ × ℂ → ℂ, Differentiable ℂ H ∧
      ∀ p, LocalFactors.polarFactor p ≠ 0 →
        H p = LocalFactors.polarFactor p * Z z p.1 p.2)
    (hReflection : ∀ z p, 0 < p.1.re → p.1.re < 1 → LocalFactors.polarFactor p ≠ 0 →
      Z z p.1 p.2 = B z p.1 * Z z (LocalFactors.reflectA p).1 (LocalFactors.reflectA p).2)
    (hAxis : ∀ z s, ‖2 * s - 1‖ < (1 / 2 : ℝ) → s ≠ 1 / 2 →
      Tendsto (fun w : ℂ => (w - 1) * Z z s w) (𝓝[≠] (1 : ℂ))
        (𝓝 (A s / (Fintype.card G : ℂ)))) :
    Tendsto (fun w : ℂ => (w - 1) * ((∑ z : Bool × G, Z z (1 / 2) w) / 2))
      (𝓝[≠] (1 : ℂ)) (𝓝 (A (1 / 2))) := by
  let e := rootNumberByClass S signClass δ epsilon conductor chi
  have h_each (z : Bool × G) :
      Tendsto (fun w : ℂ => (w - 1) * Z z (1 / 2) w) (𝓝[≠] (1 : ℂ))
        (𝓝 ((1 + (e z : ℂ)) * (A (1 / 2) / (Fintype.card G : ℂ)))) := by
    obtain ⟨H, hH, hreg⟩ := hCleared z
    have h := central_residue_from_dirichlet_expansion_on_strip hH hreg
      (hA.div_const (Fintype.card G : ℂ)) (hB z) (hReflection z) (hAxis z)
    simpa only [hBval, e] using h
  have hcardR : (2 * (Fintype.card G : ℝ)) ≠ 0 := by positivity
  have hcardC : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card G ≠ 0)
  have hmean := mean_residue_of_rootNumber_formula S signClass δ hδ epsilon conductor chi 1
  change 1 / (2 * (Fintype.card G : ℝ)) * (∑ z : Bool × G, (1 + e z)) = 1 at hmean
  have hsumR : (∑ z : Bool × G, (1 + e z)) = 2 * (Fintype.card G : ℝ) := by
    rw [div_mul_eq_mul_div, one_mul, div_eq_iff hcardR, one_mul] at hmean
    exact hmean
  have hsumC : (∑ z : Bool × G, (1 + (e z : ℂ))) = 2 * (Fintype.card G : ℂ) := by
    exact_mod_cast hsumR
  have hsum := (tendsto_finsetSum Finset.univ (fun z _ => h_each z)).div_const (2 : ℂ)
  have hval :
      (∑ z : Bool × G, (1 + (e z : ℂ)) * (A (1 / 2) / (Fintype.card G : ℂ))) / 2 =
        A (1 / 2) := by
    rw [← Finset.sum_mul, hsumC]
    field_simp [hcardC]
  rw [hval] at hsum
  refine hsum.congr' (Eventually.of_forall fun w => ?_)
  change (∑ z : Bool × G, (w - 1) * Z z (1 / 2) w) / 2 =
    (w - 1) * ((∑ z : Bool × G, Z z (1 / 2) w) / 2)
  rw [← Finset.mul_sum, mul_div_assoc]

theorem central_residue_signClass_average [Fintype G] (S : Finset ℕ)
    (signClass : ℤˣ →* G) (δ : G →* ℤˣ) (hδ : δ (signClass (-1)) = -1)
    (epsilon : ℤˣ → ℝ) (conductor : ℤˣ → ℕ) (chi : G → ℕ → ℝ)
    (Z : Bool × G → ℂ → ℂ → ℂ) (A : ℂ → ℂ) (B : Bool × G → ℂ → ℂ)
    (hA : ContinuousAt A (1 / 2 : ℂ)) (hB : ∀ z, ContinuousAt (B z) (1 / 2 : ℂ))
    (hBval : ∀ z, B z (1 / 2) = (rootNumberByClass S signClass δ epsilon conductor chi z : ℂ))
    (hCleared : ∀ z, ∃ H : ℂ × ℂ → ℂ, Differentiable ℂ H ∧
      ∀ p, LocalFactors.polarFactor p ≠ 0 →
        H p = LocalFactors.polarFactor p * Z z p.1 p.2)
    (hReflection : ∀ z p, LocalFactors.polarFactor p ≠ 0 →
      Z z p.1 p.2 = B z p.1 * Z z (LocalFactors.reflectA p).1 (LocalFactors.reflectA p).2)
    (hAxis : ∀ z s, ‖2 * s - 1‖ < (1 / 2 : ℝ) → s ≠ 1 / 2 →
      Tendsto (fun w : ℂ => (w - 1) * Z z s w) (𝓝[≠] (1 : ℂ))
        (𝓝 (A s / (Fintype.card G : ℂ)))) :
    Tendsto (fun w : ℂ => (w - 1) * ((∑ z : Bool × G, Z z (1 / 2) w) / 2))
      (𝓝[≠] (1 : ℂ)) (𝓝 (A (1 / 2))) :=
  central_residue_signClass_average_on_strip S signClass δ hδ epsilon conductor chi Z A B hA hB hBval
    hCleared (fun z p _ _ => hReflection z p) hAxis

end RootNumbers

section ModularSquareClasses

open ZMod

/-- The square subgroup of the unit group at the finite modulus used for the local classes. -/
abbrev modUnitSquares (m : ℕ) : Subgroup (ZMod m)ˣ :=
  (powMonoidHom (α := (ZMod m)ˣ) 2).range

/-- Unit square classes modulo a finite modulus. The paper uses modulus
8 times the product of the odd conductor primes. -/
abbrev ModUnitSquareClass (m : ℕ) := (ZMod m)ˣ ⧸ modUnitSquares m

def modUnitClass (m : ℕ) : (ZMod m)ˣ →* ModUnitSquareClass m :=
  QuotientGroup.mk' (modUnitSquares m)

def integerUnitSquareClass (m : ℕ) : ℤˣ →* ModUnitSquareClass m :=
  (modUnitClass m).comp (Units.map (Int.castRingHom (ZMod m)).toMonoidHom)

private lemma intUnit_sq (u : ℤˣ) : u^2 = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · apply Units.ext
    norm_num

/-- The character modulo four descends to any unit square-class group at a multiple of four. -/
def modFourSquareClassChar {m : ℕ} (hm : 4 ∣ m) : ModUnitSquareClass m →* ℤˣ :=
  QuotientGroup.lift (modUnitSquares m) (χ₄.toUnitHom.comp (ZMod.unitsMap hm)) (by
    rintro _ ⟨u, rfl⟩
    change (χ₄.toUnitHom.comp (ZMod.unitsMap hm)) (u ^ 2) = 1
    rw [map_pow, intUnit_sq])

@[simp] theorem modFourSquareClassChar_apply {m : ℕ} (hm : 4 ∣ m) (u : (ZMod m)ˣ) :
    modFourSquareClassChar hm (modUnitClass m u) = χ₄.toUnitHom (ZMod.unitsMap hm u) :=
  rfl

/-- At the class of minus one the sign character takes the value minus one, as required by the
root-number pairing. -/
theorem modFourSquareClassChar_negOne {m : ℕ} (hm : 4 ∣ m) :
    modFourSquareClassChar hm (integerUnitSquareClass m (-1)) = -1 := by
  change modFourSquareClassChar hm
    (modUnitClass m (Units.map (Int.castRingHom (ZMod m)).toMonoidHom (-1))) = -1
  rw [modFourSquareClassChar_apply]
  apply Units.ext
  rw [MulChar.coe_toUnitHom, ZMod.unitsMap_val]
  change χ₄ ((ZMod.castHom hm (ZMod 4)) (((-1 : ℤˣ) : ℤ) : ZMod m)) = -1
  rw [map_intCast]
  change χ₄ ((-1 : ℤ) : ZMod 4) = -1
  rw [χ₄_int_eq_if_mod_four]
  norm_num

/-- Evaluation on a representative agrees with the Jacobi symbol delta = (−1/n₀). -/
theorem modFourSquareClassChar_jacobi {m n₀ : ℕ} (hm : 4 ∣ m) (hcop : n₀.Coprime m) :
    (modFourSquareClassChar hm (modUnitClass m (ZMod.unitOfCoprime n₀ hcop)) : ℤ) =
      jacobiSym (-1) n₀ := by
  have hodd : Odd n₀ := (hcop.coprime_dvd_right (dvd_trans (by decide : 2 ∣ 4) hm)).odd_of_right
  rw [modFourSquareClassChar_apply, MulChar.coe_toUnitHom, ZMod.unitsMap_val,
    ZMod.coe_unitOfCoprime, jacobiSym.at_neg_one hodd]
  change χ₄ ((ZMod.castHom hm (ZMod 4)) (n₀ : ZMod m)) = χ₄ n₀
  rw [map_natCast]

/-- Removing the square part of a positive representative preserves the square class and yields
a positive squarefree representative coprime to the modulus. -/
theorem exists_squarefree_modUnitClass {m : ℕ} [NeZero m] (c : ModUnitSquareClass m) :
    ∃ (n : ℕ) (hn : n.Coprime m), 0 < n ∧ Squarefree n ∧
      modUnitClass m (ZMod.unitOfCoprime n hn) = c := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (modUnitSquares m) c
  let n := (u : ZMod m).val + m
  have hn_pos : 0 < n := Nat.add_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne m))
  have hnu : (n : ZMod m) = u := by simp [n]
  have hn_cop : n.Coprime m :=
    (Nat.coprime_add_self_right.mpr (ZMod.val_coe_unit_coprime u).symm).symm
  obtain ⟨b, a, hfac, ha⟩ := exists_sq_mul_squarefree n
  rw [← hfac, Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (by decide : 0 < 2)] at hn_cop
  have ha_pos : 0 < a := Nat.pos_of_ne_zero fun haz => by
    rw [haz, mul_zero] at hfac
    exact hn_pos.ne' hfac.symm
  let ua := ZMod.unitOfCoprime a hn_cop.2
  let ub := ZMod.unitOfCoprime b hn_cop.1
  have hu : ub^2 * ua = u := by
    apply Units.ext
    simp only [ua, ub, Units.val_mul, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
    rw [← Nat.cast_pow, ← Nat.cast_mul, hfac, hnu]
  have hub : modUnitClass m (ub^2) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨ub, rfl⟩
  refine ⟨a, hn_cop.2, ha_pos, ha, ?_⟩
  change modUnitClass m ua = modUnitClass m u
  have hsq : modUnitClass m (ub^2 * ua) = modUnitClass m (1 * ua) := by
    rw [map_mul, hub, map_mul, map_one]
  rw [← hu, hsq, one_mul]

end ModularSquareClasses

end
end AbcLFunctions
