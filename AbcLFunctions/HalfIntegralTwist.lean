import AbcLFunctions.HalfIntegralRankin
import AbcLFunctions.AdjointTwistComparison

namespace AbcLFunctions.RankinSelberg
noncomputable section

private theorem satake_sign (α β α' β' e : ℂ) (hab : α*β=1) (hab' : α'*β'=1)
    (he : e^2=1) (htr : α'+β'=e*(α+β)) (j : ℕ) :
    satakeCoefficient α' β' j = e^j * satakeCoefficient α β j := by
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one => simpa [satakeCoefficient_succ] using htr
  | more j h₀ h₁ =>
    rw [satakeCoefficient_hecke_recurrence _ _ hab',satakeCoefficient_hecke_recurrence _ _ hab,
      h₀,h₁,htr,pow_add e j 2,he,mul_one,pow_succ]
    linear_combination (e^j*(α+β)*satakeCoefficient α β (j+1))*(he)

/-- Changing the signs of both the discriminant and the elliptic twist preserves
the weight in the actual Rankin series. This covers the positive-d comparison. -/
theorem lastSquareWeight_neg_twist (F : TateLevelFrickeForms) (E : RationalCurve)
    (d : ℤ) (m : ℕ) (hm : m ≠ 0) (hc : m.Coprime (2*curveAlgorithmicConductor E)) :
    let P := F.paperDoubleDirichlet.inputs
    lastSquareWeight P (twistAt E (-1)) (-d) m = lastSquareWeight P E d m := by
  let P := F.paperDoubleDirichlet.inputs
  let W := twistAt E (-1)
  have hn : (-1:ℤ) ≠ 0 := by decide
  change primePowerProduct _ m = primePowerProduct _ m
  rw [primePowerProduct_apply _ hm, primePowerProduct_apply _ hm]
  apply Finset.prod_congr rfl
  intro p hpm
  have hp := Nat.prime_of_mem_primeFactors hpm
  have hc₁ := hc.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hpm)
  have hodd : p ≠ 2 := by
    rintro rfl
    exact (hp.coprime_iff_not_dvd.mp hc₁) (dvd_mul_right 2 _)
  have hc₂ : p.Coprime (2*curveAlgorithmicConductor W) := by
    rw [Nat.coprime_mul_iff_right]
    refine ⟨(Nat.coprime_mul_iff_right.mp hc₁).1, hp.coprime_iff_not_dvd.mpr ?_⟩
    obtain ⟨v,hv⟩ := rationalPlacePrime_cover p hp
    rw [←hv]
    apply (rationalPlaceGoodAt_iff_not_dvd_curveAlgorithmicConductor _ v).mp
    change rationalPlaceGoodAt (twistAt E (-1)) v
    rw [twistAt_of_ne_zero _ hn]
    apply (rationalPlaceGoodAt_quadraticTwist_iff E hn v (by rwa [hv]) (by simp)).mpr
    apply (rationalPlaceGoodAt_iff_not_dvd_curveAlgorithmicConductor _ v).mpr
    rw [hv]
    exact hp.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_right.mp hc₁).2
  have htrace := rationalLFunction_quadraticTwist_eq_jacobi_mul E hn (by simp)
    (dvd_mul_right 2 _) hc₁ (fun v hv => (rationalPlaceGoodAt_iff_not_dvd_curveAlgorithmicConductor E v).mpr
      (fun h => ((rationalPlacePrime_prime v).coprime_iff_not_dvd.mp hv) (dvd_mul_of_dvd_right h _)))
  let e : ℝ := jacobiSym (-1) p
  have he : e^2 = 1 := by dsimp only [e]; exact_mod_cast jacobiSym.sq_one (a := -1) (b := p) (by simp)
  have hek : (e:ℂ)^2=1 := by exact_mod_cast he
  have hc' : (Real.sqrt p:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.pos)).ne'
  have hr : P.alpha W p + P.beta W p = (e:ℂ)*(P.alpha E p+P.beta E p) := by
    apply mul_left_cancel₀ hc'
    rw [P.satake_trace W p hp hc₂,mul_left_comm _ (e:ℂ),P.satake_trace E p hp hc₁]
    change ((twistAt E (-1)).val.LFunction p:ℂ) = _
    rw [twistAt_of_ne_zero _ hn,htrace,Int.cast_mul]
    simp [e]
  let L (G : RationalCurve) (j : ℕ) := (satakeCoefficient (P.alpha G p) (P.beta G p) j).re
  have hL (j) : L W j = e^j*L E j := by
    have H := satake_sign _ _ _ _ _ (P.satake_product E p hp hc₁)
      (P.satake_product W p hp hc₂) hek hr j
    rw [←Complex.ofReal_pow] at H
    simpa only [L,Complex.re_ofReal_mul] using congrArg Complex.re H
  let γ := (jacobiSym d p:ℝ)/Real.sqrt p
  have hd : (jacobiSym (-d) p:ℝ)/Real.sqrt p = e*γ := by
    rw [show -d = (-1:ℤ)*d by ring,jacobiSym.mul_left,Int.cast_mul]
    dsimp [e,γ]
    ring
  let j := m.factorization p
  change lastCorrection (L W) ((jacobiSym (-d) p:ℝ)/Real.sqrt p) j = lastCorrection (L E) γ j
  rw [hd]
  cases j with
  | zero => simp [lastCorrection,previousHecke,L]
  | succ j =>
    simp only [lastCorrection,previousHecke,hL,pow_succ e j]
    have he' : (e^j)^2 = 1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,he,one_pow]
    calc
      _ = (e^j)^2*e^2*(L E (j+1)-γ*L E j)^2 := by ring
      _ = _ := by rw [he',he]; ring

end
end AbcLFunctions.RankinSelberg
