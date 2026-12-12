import AbcLFunctions.JacobiSigmaThreeTruncation
import AbcLFunctions.JacobiParabolicPoisson

namespace AbcLFunctions.HeathBrown
open scoped FourierTransform SchwartzMap
noncomputable section

/-- Sum along the c variable of a fixed signed branch h=αbc². -/
def sigmaThreeBranch (W : 𝓢(ℝ,ℂ)) (A : ℝ) (q : ℕ) (α : ℤ) (b : ℕ) : ℂ :=
  ∑' c : ℕ+,sigmaThreeFrequency W A q (α*(b:ℤ)*(c:ℕ)^2)

theorem sigmaThree_branch_eq {A : ℝ} (hA : 0<A) {q b : ℕ} (hq : 1<q) (hb : 0<b)
    (α : ℤ) (W : 𝓢(ℝ,ℂ)) :
    let X := Real.sqrt (1/((b:ℝ)*A))
    sigmaThreeBranch W A q α b = (jacobiSym (α*b) q:ℂ)*
      ∑' c : ℕ,if q.Coprime c then (𝓕 W) ((α:ℝ)*((c:ℝ)/X)^2) else 0 := by
  intro X
  have hx : X^2=1/((b:ℝ)*A) := Real.sq_sqrt (by positivity)
  have hz : (if q.Coprime 0 then (𝓕 W) ((α:ℝ)*((0:ℝ)/X)^2) else 0)=0 := by
    simp [show q≠1 by omega]
  let g (c : ℕ) : ℂ := if q.Coprime c then (𝓕 W) ((α:ℝ)*((c:ℝ)/X)^2) else 0
  change sigmaThreeBranch W A q α b = (jacobiSym (α*b) q:ℂ)*∑' c,g c
  rw [←tsum_pnat_eq_tsum_of_eq_zero (f:=g) (by simpa only [g,Nat.cast_zero] using hz),←tsum_mul_left]
  apply tsum_congr
  intro c
  have harg : ((α*(b:ℤ)*(c:ℕ)^2:ℤ):ℝ)*A = (α:ℝ)*((c:ℕ)/X)^2 := by
    push_cast
    rw [div_pow,hx,div_div_eq_mul_div,div_one]
    ring
  simp only [g,sigmaThreeFrequency,harg,jacobiSym.mul_left]
  by_cases hc : q.Coprime (c:ℕ)
  · have hcc : (c:ℤ).gcd q=1 := by simpa only [Int.gcd_natCast_natCast] using hc.symm
    rw [jacobiSym.sq_one' hcc,ite_eq_left hc,Int.mul_one,Int.cast_mul]
    ring
  · have hcc : (c:ℤ).gcd q≠1 := by
      simpa only [Int.gcd_natCast_natCast] using (fun h => hc (Nat.Coprime.symm h))
    rw [jacobiSym.pow_left,(jacobiSym.eq_zero_iff (a:=(c:ℤ))).mpr ⟨by omega,hcc⟩,ite_eq_right hc]
    simp

/-- The second Poisson formula on an actual (α,b) branch of Σ₃. The
analytic zero mode and both divisor corrections have the common factor 1/2. -/
theorem sigmaThree_branch_poisson (W : 𝓢(ℝ,ℂ)) {α : ℤ} (hα : α≠0)
    {D : ℝ} (hD : 0<D) :
    let V := parabolicRestriction (𝓕 W) (Int.cast_ne_zero.mpr hα : (α:ℝ)≠0)
    let z := (𝓕 V) 0
    ∃ C : ℝ,0<C ∧ ∀ {A : ℝ} {q b : ℕ}, 0<A → 1<q → 0<b →
      ∀ U Y J L : ℝ, let X := Real.sqrt (1/((b:ℝ)*A))
      0<U → U≤X → X≤Y → 0<J → J≤X/U → J≤Y/X → (Y/X)^2≤L →
      ‖sigmaThreeBranch W A q α b -
        (jacobiSym (α*b) q:ℂ)*((((q.totient:ℂ)/q)*X*z +
          parabolicPoissonCorrection q V z X U Y L)/2)‖ ≤ C*X/J^D := by
  intro V z
  obtain ⟨C,hC,H⟩ := parabolic_coprime_poisson_error (𝓕 W) (Int.cast_ne_zero.mpr hα) hD
  refine ⟨C,hC,?_⟩
  intro A q b hA hq hb U Y J L X hu hx hy hj hju hjy hl
  rw [sigmaThree_branch_eq hA hq hb,←mul_sub,norm_mul]
  have hχ : ‖(jacobiSym (α*b) q:ℂ)‖≤1 := by
    rcases jacobiSym.trichotomy (α*b) q with t|t|t <;> rw [t] <;> norm_num
  exact (mul_le_of_le_one_left (norm_nonneg _) hχ).trans
    (H q hq U X Y J L hu hx hy hj hju hjy hl)

end
end AbcLFunctions.HeathBrown
