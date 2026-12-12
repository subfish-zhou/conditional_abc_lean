import AbcLFunctions.WatkinsExplicitFormula
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The sign of the logarithmic derivative from the local prime-power traces. -/
namespace AbcLFunctions
open Complex Set Filter
open scoped Topology ComplexConjugate
noncomputable section

private def localTrace (R : List ℂ) (n : ℕ) := (R.map fun r => r ^ n).sum

private def localFactor (R : List ℂ) (t : ℝ) :=
  (R.map fun r => (1-r*(t:ℂ))⁻¹).prod

private lemma localFactor_logSeries (R : List ℂ) (hR : ∀ r ∈ R, ‖r‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    HasSum (fun n : ℕ => (localTrace R n).re * t^n / n) (Real.log ‖localFactor R t‖) := by
  induction R with
  | nil => simp [localTrace, localFactor]
  | cons r R ih =>
    have hr : ‖r*(t:ℂ)‖ < 1 := by
      rw [norm_mul, Complex.norm_of_nonneg ht]
      exact (mul_le_of_le_one_left ht (hR _ List.mem_cons_self)).trans_lt ht'
    have hne : 1-r*(t:ℂ) ≠ 0 := sub_ne_zero.mpr (fun h => hr.ne (h ▸ norm_one))
    have H := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hr)
    have H' : HasSum (fun n : ℕ => (r^n).re * t^n / n) (Real.log ‖(1-r*(t:ℂ))⁻¹‖) := by
      simpa only [mul_pow, ← Complex.ofReal_pow, ← Complex.ofReal_natCast, Complex.div_ofReal_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.neg_re,
        Complex.log_re, norm_inv, Real.log_inv] using H
    have ih' := ih (fun a ha => hR a (List.mem_cons_of_mem _ ha))
    have hn : localFactor R t ≠ 0 := by
      apply List.prod_ne_zero
      intro h
      obtain ⟨a,ha,he⟩ := List.mem_map.mp h
      have H : ‖a*(t:ℂ)‖ < 1 := by
        rw [norm_mul, Complex.norm_of_nonneg ht]
        exact (mul_le_of_le_one_left ht (hR _ (List.mem_cons_of_mem _ ha))).trans_lt ht'
      exact H.ne ((sub_eq_zero.mp (inv_eq_zero.mp he)) ▸ norm_one)
    rw [show localFactor (r :: R) t = (1-r*(t:ℂ))⁻¹ * localFactor R t from rfl, norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr (inv_ne_zero hne)) (norm_ne_zero_iff.mpr hn)]
    simpa only [localTrace, localFactor, List.map_cons, List.sum_cons, List.prod_cons,
      Complex.add_re, add_mul, add_div] using H'.add ih'

private theorem localFactor_mono (R : List ℂ) (hR : ∀ r ∈ R, ‖r‖ ≤ 1)
    (htrace : ∀ n, 0 ≤ (localTrace R n).re) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < 1) :
    ‖localFactor R u‖ ≤ ‖localFactor R v‖ := by
  have H := localFactor_logSeries R hR hu (huv.trans_lt hv)
  have H' := localFactor_logSeries R hR (hu.trans huv) hv
  have h := H.summable.tsum_le_tsum (g := fun n : ℕ => (localTrace R n).re * v^n / n)
    (fun n => div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu huv n)
        (htrace n)) (Nat.cast_nonneg _)) H'.summable
  rw [H.tsum_eq,H'.tsum_eq] at h
  by_cases hn : localFactor R v = 0
  · exfalso
    have hnil := List.prod_eq_zero_iff.mp hn
    obtain ⟨a,ha,he⟩ := List.mem_map.mp hnil
    have H : ‖a*(v:ℂ)‖ < 1 := by
      rw [norm_mul, Complex.norm_of_nonneg (hu.trans huv)]
      exact (mul_le_of_le_one_left (hu.trans huv) (hR _ ha)).trans_lt hv
    exact H.ne ((sub_eq_zero.mp (inv_eq_zero.mp he)) ▸ norm_one)
  by_cases hn' : localFactor R u = 0
  · simp [hn']
  exact (Real.log_le_log_iff (norm_pos_iff.mpr hn') (norm_pos_iff.mpr hn)).mp h

/-- Nonnegative prime-power traces make the norm of each local factor at least
one on the real axis. The constant term in the local logarithm is zero. -/
theorem one_le_eulerFactor_norm_of_prime_traces (roots : ℕ → List ℂ) (p : Nat.Primes)
    (hR : ∀ r ∈ roots p, ‖r‖ ≤ 1)
    (htrace : ∀ n : ℕ, 0 ≤ ((roots p).map fun r => r^n).sum.re)
    {x : ℝ} (hx : 1 < x) : 1 ≤ ‖symmetricSquareEulerFactor roots p (x:ℂ)‖ := by
  let t := (p:ℝ)^(-x)
  have ht : 0 ≤ t := Real.rpow_nonneg (by positivity) _
  have ht' : t < 1 := Real.rpow_lt_one_of_one_lt_of_neg
    (by exact_mod_cast p.property.one_lt) (by linarith)
  have h := localFactor_mono (roots p) hR htrace (u := 0) le_rfl ht ht'
  have h₀ : localFactor (roots p) 0 = 1 := by simp [localFactor]
  rw [h₀,norm_one] at h
  simpa [symmetricSquareEulerFactor,localFactor,t,Complex.ofReal_cpow (Nat.cast_nonneg (p:ℕ))] using h

/-- Nonnegative prime-power traces imply the required logarithmic derivative sign at
every real point of absolute convergence. All convergence hypotheses concern the Euler
product itself; no differentiated Euler product is assumed. -/
theorem watkins_logDeriv_nonpos_of_prime_traces {F : ℂ → ℂ} (roots : ℕ → List ℂ)
    (hR : ∀ p, Nat.Prime p → ∀ r ∈ roots p, ‖r‖ ≤ 1)
    (htrace : ∀ p, Nat.Prime p → ∀ k : ℕ, 0 ≤ ((roots p).map fun r => r^k).sum.re)
    (hprod : ∀ x : ℝ, 1 < x → HasProd (fun p : Nat.Primes =>
      symmetricSquareEulerFactor roots p (x:ℂ)) (F (x:ℂ)))
    {σ : ℝ} (hσ : 1 < σ) :
    (logDeriv F (σ:ℂ)).re ≤ 0 := by
  by_cases hn : F (σ:ℂ) = 0
  · simp [logDeriv_apply, hn]
  by_cases hF : DifferentiableAt ℂ F (σ:ℂ)
  swap
  · simp [logDeriv_apply, deriv_zero_of_not_differentiableAt hF]
  have hmono : AntitoneOn (fun x : ℝ => ‖F (x:ℂ)‖) (Ioi 1) := by
    intro u hu v hv huv
    apply le_of_tendsto_of_tendsto' (hprod v hv).norm (hprod u hu).norm
    intro S
    simp only [norm_prod]
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro p hp
    have hbase : (1:ℝ) < p := by exact_mod_cast p.property.one_lt
    have hp' : (0:ℝ) ≤ p := by positivity
    have he (x : ℝ) : ‖symmetricSquareEulerFactor roots p (x:ℂ)‖ =
        ‖localFactor (roots p) ((p:ℝ)^(-x))‖ := by
      simp [symmetricSquareEulerFactor, localFactor, Complex.ofReal_cpow hp']
    rw [he,he]
    exact localFactor_mono _ (hR p p.property) (htrace p p.property) (Real.rpow_nonneg hp' _)
      (Real.rpow_le_rpow_of_exponent_le hbase.le (neg_le_neg huv))
      (Real.rpow_lt_one_of_one_lt_of_neg hbase (by change 1 < u at hu; linarith))
  let f (z : ℂ) := F z / F (σ:ℂ)
  have hf : HasDerivAt f (logDeriv F (σ:ℂ)) (σ:ℂ) := hF.hasDerivAt.div_const _
  have hf₁ : f (σ:ℂ) = 1 := div_self hn
  have hd := (hf.clog (hf₁ ▸ Complex.one_mem_slitPlane)).real_of_complex
  rw [hf₁, div_one] at hd
  have h₀ : ∀ x ∈ Ioi (1:ℝ), F (x:ℂ) ≠ 0 → 0 < ‖F (x:ℂ)‖ := fun _ _ => norm_pos_iff.mpr
  let U := Ioi (1:ℝ) ∩ {x : ℝ | F (x:ℂ) ≠ 0}
  have hU : U ∈ 𝓝 σ := inter_mem (Ioi_mem_nhds hσ)
    ((hF.continuousAt.comp Complex.continuous_ofReal.continuousAt).eventually_ne hn)
  have hall : AntitoneOn (fun x : ℝ => (Complex.log (f (x:ℂ))).re) U := by
    intro x hx y hy hxy
    simp only [Complex.log_re, f, norm_div]
    apply Real.log_le_log (div_pos (h₀ _ hy.1 hy.2) (norm_pos_iff.mpr hn))
    exact div_le_div_of_nonneg_right (hmono hx.1 hy.1 hxy) (norm_nonneg _)
  have h := hall.derivWithin_nonpos (x := σ)
  rw [derivWithin_of_mem_nhds hU, hd.deriv] at h
  exact h

/-- Inverse roots of the auxiliary product at a single prime. -/
def watkinsAuxiliaryRoots (R₂ R₄ : List ℂ) : List ℂ :=
  [1,1] ++ R₂ ++ R₂ ++ R₂ ++ R₄

/-- Positivity at every unramified prime, for all exponents including zero. -/
theorem watkinsAuxiliaryRoots_good (a : ℂ) (ha : ‖a‖ = 1) (k : ℕ) :
    0 ≤ ((watkinsAuxiliaryRoots [1,a,conj a] [1,a,conj a,a^2,(conj a)^2]).map
      fun r => r^k).sum.re := by
  have h := congrArg Complex.re (watkins_good_prime_trace (a^k) (by simp [ha]))
  have h₂ : (a^2)^k = (a^k)^2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have h₃ : ((conj a)^2)^k = ((conj a)^k)^2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  simp only [watkinsAuxiliaryRoots, List.cons_append, List.nil_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, one_pow, add_zero, Complex.add_re,
    Complex.one_re, h₂, h₃] 
  simp only [Complex.ofReal_re] at h
  norm_num [← map_pow, Complex.add_re, Complex.mul_re] at h ⊢
  linarith [sq_nonneg (2+2*(a^k).re)]

/-- Even symmetric powers at a Steinberg prime have nonnegative real roots. -/
theorem watkinsAuxiliaryRoots_steinberg (a : ℝ) (ha : 0 ≤ a) (k : ℕ) :
    0 ≤ ((watkinsAuxiliaryRoots [(a:ℂ)] [((a:ℂ)^2)]).map fun r => r^k).sum.re := by
  simp [watkinsAuxiliaryRoots, ← Complex.ofReal_pow]
  positivity

/-- For potentially good reduction the Frobenius trace on inertia invariants is
the average over the finite inertia image. A unitary normalized Frobenius
coset gives a nonnegative auxiliary trace term by term in this average. -/
theorem watkins_trace_nonneg_of_inertia_average {ι : Type*} [Fintype ι]
    (root : ι → ℂ) (hroot : ∀ i, ‖root i‖ = 1) (T : ℂ)
    (hT : T = (Fintype.card ι : ℂ)⁻¹ * ∑ i,
      (2 + 3*(1 + root i + conj (root i)) +
       (1 + root i + conj (root i) + (root i)^2 + (conj (root i))^2))) :
    0 ≤ T.re := by
  classical
  rw [hT]
  simp_rw [watkins_good_prime_trace _ (hroot _)]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ => sq_nonneg _)

/-- Positivity of the local traces gives the Euler-product sign for the specific
degree-sixteen function used in the non-CM zero-free argument. -/
theorem watkins_auxiliary_logDeriv_nonpos {L L₄ : ℂ → ℂ} (R₂ R₄ : ℕ → List ℂ)
    (h₂ : ∀ x : ℝ, 1 < x → HasProd (fun p : Nat.Primes =>
      symmetricSquareEulerFactor R₂ p (x:ℂ)) (L (x:ℂ)))
    (h₄ : ∀ x : ℝ, 1 < x → HasProd (fun p : Nat.Primes =>
      symmetricSquareEulerFactor R₄ p (x:ℂ)) (L₄ (x:ℂ)))
    (hr₂ : ∀ p, Nat.Prime p → ∀ r ∈ R₂ p, ‖r‖ ≤ 1)
    (hr₄ : ∀ p, Nat.Prime p → ∀ r ∈ R₄ p, ‖r‖ ≤ 1)
    (ht : ∀ p, Nat.Prime p → ∀ k : ℕ,
      0 ≤ ((watkinsAuxiliaryRoots (R₂ p) (R₄ p)).map fun r => r^k).sum.re)
    {σ : ℝ} (hσ : 1 < σ) : (logDeriv (watkinsAuxiliaryProduct L L₄) (σ:ℂ)).re ≤ 0 := by
  apply watkins_logDeriv_nonpos_of_prime_traces (fun p => watkinsAuxiliaryRoots (R₂ p) (R₄ p)) _ ht _ hσ
  · intro p hp r hr
    simp only [watkinsAuxiliaryRoots, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with ((((h | h) | h) | h) | h) | h
    · simp [h]
    · simp [h]
    · exact hr₂ p hp r h
    · exact hr₂ p hp r h
    · exact hr₂ p hp r h
    · exact hr₄ p hp r h
  · intro x hx
    have hζ := riemannZeta_eulerProduct_hasProd (s := (x:ℂ)) hx
    have H := ((((hζ.mul hζ).mul (h₂ x hx)).mul (h₂ x hx)).mul (h₂ x hx)).mul (h₄ x hx)
    convert H using 1
    · funext p
      simp [symmetricSquareEulerFactor, watkinsAuxiliaryRoots, mul_assoc]
    · change riemannZeta (x:ℂ)^2 * L (x:ℂ)^3 * L₄ (x:ℂ) = _
      ring

end
end AbcLFunctions
