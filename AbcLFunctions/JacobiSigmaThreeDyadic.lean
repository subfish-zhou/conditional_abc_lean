import AbcLFunctions.JacobiSigmaThreeLow

namespace AbcLFunctions.HeathBrown
open MeasureTheory
open scoped SchwartzMap FourierTransform
noncomputable section

/-- An entire dyadic block in b and in the two shortened columns has the
same cutoffs U,Y,L. Only X depends on the individual conductor and row. -/
theorem sigmaThree_branch_dyadic (W : 𝓢(ℝ,ℂ)) {α : ℤ} (hα : α≠0)
    {D a₀ : ℝ} (hD : 0<D) (ha₀ : 0<a₀) (hW : ∀ x : ℝ,x<a₀ → W x=0) :
    let V := parabolicRestriction (𝓕 W) (Int.cast_ne_zero.mpr hα : (α:ℝ)≠0)
    let z := ((1-(Real.sign (α:ℝ):ℂ)*Complex.I)/(Real.sqrt |(α:ℝ)|:ℂ))*
      ∫ x in Set.Ioi (0:ℝ),W (x^2)
    ∃ C : ℝ,0<C ∧ ∀ {M Q B t : ℝ} {q e b : ℕ},0<M → 0<Q → 0<B → 1≤t →
      1<q → 0<e → B≤(b:ℝ) → (b:ℝ)≤2*B → Q^2≤q → (q:ℝ)≤4*Q^2 →
      let A := M/e/q
      let X := Real.sqrt (1/((b:ℝ)*A))
      let S := Real.sqrt ((e:ℝ)*Q^2/(M*B))
      ‖sigmaThreeBranch W A q α b - (jacobiSym (α*b) q:ℂ)*
        ((((q.totient:ℂ)/q)*X*z+parabolicPoissonCorrection q V z X (S/(2*t)) (2*S*t) ((4*t)^2))/2)‖ ≤
        C*S/t^D := by
  intro V z
  obtain ⟨C,hC,H⟩ := sigmaThree_branch_poisson W hα hD
  refine ⟨2*C,by positivity,?_⟩
  intro M Q B t q e b hM hQ hB ht hq he hb hb' hqc hqc' A X S
  have hbp := hB.trans_le hb
  have hep : 0<(e:ℝ) := Nat.cast_pos.mpr he
  have hqp : 0<(q:ℝ) := Nat.cast_pos.mpr (by omega)
  have hA : 0<A := div_pos (div_pos hM hep) hqp
  have hX : 0<X := Real.sqrt_pos.mpr (by positivity)
  have hS : 0<S := Real.sqrt_pos.mpr (by positivity)
  have htp := zero_lt_one.trans_le ht
  have hx2 : X^2=(e:ℝ)*q/(M*b) := by
    rw [Real.sq_sqrt (by positivity : 0≤1/((b:ℝ)*A))]
    dsimp [A];field_simp
  have hs2 : S^2=(e:ℝ)*Q^2/(M*B) := Real.sq_sqrt (by positivity)
  have hsx : S≤2*X := by
    apply (sq_le_sq₀ hS.le (by positivity)).mp
    rw [mul_pow,hx2,hs2]
    field_simp
    have h₁ := mul_le_mul hqc hb' (by positivity) (by positivity : 0≤(q:ℝ))
    nlinarith only [h₁,mul_nonneg hqp.le hB.le]
  have hxs : X≤2*S := by
    apply (sq_le_sq₀ hX.le (by positivity)).mp
    rw [mul_pow,hx2,hs2]
    field_simp
    exact (mul_le_mul hqc' hb hB.le (by positivity)).trans_eq (by ring)
  let U := S/(2*t)
  let Y := 2*S*t
  have hu : 0<U := by dsimp [U]; positivity
  have hyt : t*X≤Y := by simpa only [Y,mul_comm t] using mul_le_mul_of_nonneg_right hxs htp.le
  have hxut : t*U≤X := by dsimp only [U];field_simp;linarith only [hsx]
  have hfreq : (Y/X)^2≤(4*t)^2 := by
    apply pow_le_pow_left₀ (by dsimp [Y]; positivity)
    apply (div_le_iff₀ hX).mpr
    dsimp only [Y]
    nlinarith only [mul_le_mul_of_nonneg_right hsx htp.le]
  have hh := H hA hq (Nat.cast_pos.mp hbp) U Y t ((4*t)^2) hu
    ((le_mul_of_one_le_left hu.le ht).trans hxut)
    ((le_mul_of_one_le_left hX.le ht).trans hyt) htp ((le_div_iff₀ hu).mpr hxut)
    ((le_div_iff₀ hX).mpr hyt) hfreq
  rw [parabolic_fourier_zero_mode W (Int.cast_ne_zero.mpr hα) ha₀ hW] at hh
  apply hh.trans
  exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hxs hC.le).trans_eq (by ring)) (by positivity)

end
end AbcLFunctions.HeathBrown
