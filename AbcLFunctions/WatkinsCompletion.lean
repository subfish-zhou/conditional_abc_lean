import AbcLFunctions.WatkinsExplicitFormula
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

/-! Non-CM completion of ζ² (Sym²)³ Sym⁴ in the unitary normalization. -/

namespace AbcLFunctions
open Complex Set
noncomputable section

def watkinsConductorLog (Q Q₄ : ℝ) :=
  (3/2)*Real.log Q + (1/2)*Real.log Q₄ - Real.log (32*Real.pi^8)

/-- Archimedean factor, exponential conductor factor, and the two double pole clearings. -/
def watkinsCompletionFactor (Q Q₄ : ℝ) (z : ℂ) :=
  z^2 * (z-1)^2 * Complex.exp (z * (watkinsConductorLog Q Q₄ : ℂ)) *
    Gamma (z/2)^3 * Gamma (z+1)^4 * Gamma ((z+1)/2)^3 * Gamma (z+2)

private theorem gamma_analyticAt_right {z : ℂ} (hz : 0 < z.re) : AnalyticAt ℂ Gamma z := by
  apply DifferentiableOn.analyticAt (s := {w : ℂ | 0 < w.re}) _
    ((isOpen_lt continuous_const continuous_re).mem_nhds hz)
  exact fun _ h => (hasDerivAt_Gamma_of_re_pos h).differentiableAt.differentiableWithinAt

set_option maxHeartbeats 800000 in
theorem watkinsCompletionFactor_analytic (Q Q₄ : ℝ) {z : ℂ} (hz : 0 < z.re) :
    AnalyticAt ℂ (watkinsCompletionFactor Q Q₄) z := by
  have h₀ : AnalyticAt ℂ (fun w : ℂ => Gamma (w/2)) z :=
    (gamma_analyticAt_right (z := z/2) (by simpa [div_ofNat_re] using half_pos hz)).comp (f := fun w : ℂ => w/2) (show AnalyticAt ℂ (fun w : ℂ => w/2) z by fun_prop)
  have h₁ : AnalyticAt ℂ (fun w : ℂ => Gamma (w+1)) z :=
    (gamma_analyticAt_right (z := z+1) (by simp; linarith)).comp (f := fun w : ℂ => w+1) (show AnalyticAt ℂ (fun w : ℂ => w+1) z by fun_prop)
  have h₂ : AnalyticAt ℂ (fun w : ℂ => Gamma ((w+1)/2)) z :=
    (gamma_analyticAt_right (z := (z+1)/2) (by simp [div_ofNat_re]; linarith)).comp (f := fun w : ℂ => (w+1)/2) (show AnalyticAt ℂ (fun w : ℂ => (w+1)/2) z by fun_prop)
  have h₃ : AnalyticAt ℂ (fun w : ℂ => Gamma (w+2)) z :=
    (gamma_analyticAt_right (z := z+2) (by simp; linarith)).comp (f := fun w : ℂ => w+2) (show AnalyticAt ℂ (fun w : ℂ => w+2) z by fun_prop)
  unfold watkinsCompletionFactor
  fun_prop

theorem watkinsCompletionFactor_ne_zero (Q Q₄ : ℝ) {x : ℝ} (hx : 0 < x) (hx' : x ≠ 1) :
    watkinsCompletionFactor Q Q₄ (x:ℂ) ≠ 0 := by
  unfold watkinsCompletionFactor
  have hx₁ : (x:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hx')
  have H (z : ℂ) (hz : 0 < z.re) := Gamma_ne_zero_of_re_pos hz
  simp only [ne_eq, mul_eq_zero, pow_eq_zero_iff', OfNat.ofNat_ne_zero, not_false_eq_true, and_true, not_or]
  exact ⟨⟨⟨⟨⟨⟨ofReal_ne_zero.mpr hx.ne', hx₁⟩, Complex.exp_ne_zero _⟩, H _ (by simp [div_ofNat_re]; linarith)⟩, H _ (by simp; linarith)⟩, H _ (by simp [div_ofNat_re]; linarith)⟩, H _ (by simp; linarith)⟩

private theorem gamma_logderiv_real {x : ℝ} (hx : 0 < x) :
    (logDeriv Gamma (x:ℂ)).re = deriv (Real.log ∘ Real.Gamma) x := by
  have hd := (gamma_analyticAt_right (z := (x:ℂ)) hx).differentiableAt.hasDerivAt
  have hr : HasDerivAt Real.Gamma (deriv Gamma (x:ℂ)).re x := by
    simpa only [Gamma_ofReal, ofReal_re] using hd.real_of_complex
  rw [((Real.hasDerivAt_log (Real.Gamma_pos_of_pos hx).ne').comp x hr).deriv,
    logDeriv_apply, Gamma_ofReal, Complex.div_ofReal_re]
  ring

theorem watkinsCompletionFactor_logDeriv (Q Q₄ : ℝ) {x : ℝ} (hx : 1 < x) :
    (logDeriv (watkinsCompletionFactor Q Q₄) (x:ℂ)).re =
      2/(x-1) + 2/x + watkinsConductorLog Q Q₄ + watkinsGammaDerivative x := by
  let a : ℂ := x
  let κ : ℂ := watkinsConductorLog Q Q₄
  have h₀ : 0 < x := by linarith
  have hdiv : 0 < (a/2).re := by simp [a,div_ofNat_re]; linarith
  have hadd : 0 < (a+1).re := by simp [a]; linarith
  have hhalf : 0 < ((a+1)/2).re := by simp [a,div_ofNat_re]; linarith
  have htwo : 0 < (a+2).re := by simp [a]; linarith
  have hgamma {g : ℂ → ℂ} {d : ℂ} (hd : HasDerivAt g d a) (hg : 0 < (g a).re) :
      HasDerivAt (fun s => Gamma (g s)) (Gamma (g a) * (logDeriv Gamma (g a) * d)) a := by
    change HasDerivAt (Gamma ∘ g) _ a
    convert ((gamma_analyticAt_right hg).differentiableAt.hasDerivAt.comp a hd) using 1
    rw [logDeriv_apply]; field_simp [Gamma_ne_zero_of_re_pos hg]
  have mult {f g : ℂ → ℂ} {u v : ℂ} (hf : HasDerivAt f (f a * u) a) (hg : HasDerivAt g (g a * v) a) :
      HasDerivAt (fun s => f s * g s) ((f a*g a)*(u+v)) a := by
    convert hf.mul hg using 1; ring
  have power {f : ℂ → ℂ} {u : ℂ} (hf : HasDerivAt f (f a*u) a) (n : ℕ) :
      HasDerivAt (fun s => f s ^ n) (f a ^ n * (n*u)) a := by
    cases n with
    | zero => simpa using hasDerivAt_const a (1:ℂ)
    | succ n => convert hf.pow (n+1) using 1; push_cast; simp only [pow_succ]; ring
  have H₀ : HasDerivAt (fun s : ℂ => s) (a * (1/a)) a := by
    have ha : a ≠ 0 := ofReal_ne_zero.mpr h₀.ne'
    rw [mul_one_div_cancel ha]
    exact hasDerivAt_id a
  have H₁ : HasDerivAt (fun s : ℂ => s-1) ((a-1)*(1/(a-1))) a := by
    have ha : a-1 ≠ 0 := sub_ne_zero.mpr (by dsimp [a]; exact_mod_cast hx.ne')
    simpa [ha] using (hasDerivAt_id a).sub_const 1
  have H₂ : HasDerivAt (fun s : ℂ => Complex.exp (s*κ)) (Complex.exp (a*κ)*κ) a := by
    simpa using ((hasDerivAt_id a).mul_const κ).cexp
  have h := mult (mult (mult (mult (mult (mult (power H₀ 2) (power H₁ 2)) H₂)
    (power (hgamma ((hasDerivAt_id a).div_const 2) hdiv) 3))
    (power (hgamma ((hasDerivAt_id a).add_const 1) hadd) 4))
    (power (hgamma (((hasDerivAt_id a).add_const 1).div_const 2) hhalf) 3))
    (hgamma ((hasDerivAt_id a).add_const 2) htwo)
  have hne := watkinsCompletionFactor_ne_zero Q Q₄ h₀ hx.ne'
  change HasDerivAt (watkinsCompletionFactor Q Q₄) (watkinsCompletionFactor Q Q₄ a * _) a at h
  change (logDeriv (watkinsCompletionFactor Q Q₄) a).re = _
  rw [logDeriv_apply, h.deriv]
  change ((watkinsCompletionFactor Q Q₄ (x:ℂ) * _) / watkinsCompletionFactor Q Q₄ (x:ℂ)).re = _
  rw [mul_div_cancel_left₀ _ hne]
  dsimp [a,κ]
  norm_cast
  norm_num [Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
  unfold watkinsGammaDerivative
  rw [← gamma_logderiv_real (x := x/2) (by linarith), ← gamma_logderiv_real (x := x+1) (by linarith),
    ← gamma_logderiv_real (x := (x+1)/2) (by linarith), ← gamma_logderiv_real (x := x+2) (by linarith)]
  push_cast
  have hnorm : normSq (-1+(x:ℂ)) = (-1+x)^2 := by
    simp [Complex.normSq_apply, pow_two]
  have hc : x*(normSq (-1+(x:ℂ)))⁻¹ - (normSq (-1+(x:ℂ)))⁻¹ = (-1+x)⁻¹ := by
    rw [hnorm]; field_simp [show -1+x ≠ 0 by linarith]; ring
  rw [show (x:ℂ)-1 = -1+(x:ℂ) by ring]
  linear_combination 2*hc

end
end AbcLFunctions
