import AbcLFunctions.UniformCentralConvexity
import AbcLFunctions.EllipticReflection

namespace AbcLFunctions
open Filter Complex
open scoped Topology
noncomputable section

/-- At every positive integer, including powers of bad primes, the unitary normalization
of the actual Hasse–Weil coefficient satisfies the degree-two Ramanujan divisor bound. -/
theorem chandee_normalized_coefficient_bound (E : RationalCurve) {n : ℕ} (hn : 0 < n) :
    ‖(E.val.LFunction n : ℂ)/(Real.sqrt n:ℂ)‖ ≤ (n.divisors.card:ℝ) := by
  have hr : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  rw [norm_div,Complex.norm_of_nonneg hr.le,div_le_iff₀ hr]
  exact norm_rationalLFunction_le_divisors_sqrt E n

/-- The weight-two unitary gamma factor has the two fixed real shifts of Chandee §2. -/
theorem ellipticGammaFactor_chandee (s : ℂ) :
    ellipticGammaFactor s = (Gammaℝ (s+1/2)*Gammaℝ (s+3/2))/2 := by
  rw [show s+3/2 = (s+1/2)+1 by ring,Gammaℝ_mul_Gammaℝ_add_one]
  rfl

private theorem chandee_exponent_eventually_le {η : ℝ} (hη : 0 < η) :
    ∃ Y : ℝ, 10 ≤ Y ∧ ∀ y ≥ Y, (46/25:ℝ)/y^2+(3/8:ℝ)/y ≤ η := by
  have hi : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h := (((hi.pow 2).const_mul (46/25:ℝ)).add (hi.const_mul (3/8:ℝ)))
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at h
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (h.eventually_le_const hη)
  refine ⟨max 10 Y,le_max_left ..,fun y hy => ?_⟩
  simpa [div_eq_mul_inv] using hY y ((le_max_right ..).trans hy)

/-- Chandee Corollary 1.3, specialized to weight two, implies the full conductor
subpower bound. Only its explicitly stated large-conductor estimate is an input.
The bounded range is covered by the existing uniform convexity theorem. -/
theorem TateLevelFrickeForms.frey_twist_subpower_of_chandee_corollary (F : TateLevelFrickeForms)
    (hLarge : ∀ (t : AbcTriple) (k : ℤ), SquarefreeTwist k →
      let E := twistAt (freyCurve t) k
      let c := 4*(curveAlgorithmicConductor E:ℝ)
      10 ≤ Real.log (Real.log c) → ‖F.bsdInvariants.lFunction E 1‖ ≤
        Real.exp ((46/25)*Real.log c/(Real.log (Real.log c))^2+
          (3/8)*Real.log c/Real.log (Real.log c))) :
    ∀ η : ℝ, 0 < η → ∃ B : ℝ, 0 < B ∧ ∀ (t : AbcTriple) (k : ℤ), SquarefreeTwist k →
      let E := twistAt (freyCurve t) k
      ‖F.bsdInvariants.lFunction E 1‖ ≤ B*(curveAlgorithmicConductor E:ℝ)^η := by
  intro η hη
  obtain ⟨Y,hY,he⟩ := chandee_exponent_eventually_le hη
  let forms : RationalFrickeForms F.bsdInvariants := F.toRationalFrickeForms _ _ _
  obtain ⟨A,hA,hconv⟩ := forms.uniform_central_convexity (δ := 3/4) (by norm_num)
  let M := A*Real.exp (Real.exp Y)
  let C := max M ((4:ℝ)^η)
  have hC : 0 < C := lt_of_lt_of_le (by positivity : 0 < (4:ℝ)^η) (le_max_right ..)
  refine ⟨C,hC,fun t k hk => ?_⟩
  let E := twistAt (freyCurve t) k
  let N : ℝ := curveAlgorithmicConductor E
  let c := 4*N
  let y := Real.log (Real.log c)
  have hN₁ : 1 ≤ N := by dsimp only [N]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (curveAlgorithmicConductor_ne_zero E)
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have hc : 1 < c := by dsimp only [c]; linarith
  have hlog := Real.log_pos hc
  change ‖F.bsdInvariants.lFunction E 1‖ ≤ C*N^η
  by_cases hy : Y ≤ y
  · have hmain := hLarge t k hk (hY.trans hy)
    change ‖F.bsdInvariants.lFunction E 1‖ ≤ Real.exp ((46/25)*Real.log c/y^2+(3/8)*Real.log c/y) at hmain
    apply hmain.trans
    calc
      _ ≤ Real.exp (Real.log c*η) := by
        apply Real.exp_le_exp.mpr
        convert mul_le_mul_of_nonneg_left (he y hy) hlog.le using 1; ring
      _ = (4:ℝ)^η*N^η := by
        rw [← Real.rpow_def_of_pos (zero_lt_one.trans hc)]
        exact Real.mul_rpow (by norm_num) hN.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg hN.le _)
  · have h₁ := Real.exp_le_exp.mpr (le_of_not_ge hy)
    change Real.exp (Real.log (Real.log c)) ≤ Real.exp Y at h₁
    rw [Real.exp_log hlog] at h₁
    have h₂ := Real.exp_le_exp.mpr h₁
    rw [Real.exp_log (zero_lt_one.trans hc)] at h₂
    have hNcap : N ≤ Real.exp (Real.exp Y) := (show N ≤ c by dsimp only [c]; linarith).trans h₂
    have hE := hconv E
    change ‖F.bsdInvariants.lFunction E 1‖ ≤ A*N^(1/4+3/4:ℝ) at hE
    norm_num at hE
    exact hE.trans ((mul_le_mul_of_nonneg_left hNcap hA.le).trans
      ((le_max_left M ((4:ℝ)^η)).trans (le_mul_of_one_le_right hC.le
        (Real.one_le_rpow hN₁ hη.le))))

end
end AbcLFunctions
