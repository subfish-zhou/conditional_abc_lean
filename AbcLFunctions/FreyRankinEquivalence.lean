import AbcLFunctions.FreyHeathBrownBoundary
import AbcLFunctions.RankinSectorStrip

namespace AbcLFunctions
open RankinSelberg
noncomputable section

/-- Proposition 3.5 on any chosen Frey subfamily, including unbounded levels. -/
theorem TateLevelFrickeForms.frey_proposition3_5_of_large_sieve (F : TateLevelFrickeForms)
    (HB : HeathBrownQuadraticLargeSieve) {ι : Type*} (family : ι → AbcTriple) :
    let E := fun i => freyCurve (family i)
    let D := F.paperDoubleDirichlet
    let N := fun i => (curveAlgorithmicConductor (E i):ℝ)
    LineBound N (fun i z => D.Z (E i) (1/2) (1/2+z)) 0 ↔
    LineBound N (fun i z => actualRankinContinuation D (E i) (1/2+z)) 0 := by
  apply sector_proposition3_5_of_narrow_outer_bound F.paperSectors F.conductor_dvd_twice
    (fun i => freyCurve (family i))
  obtain ⟨L,hL,k,hl⟩ := F.paper_scalar_left_of_large_sieve HB
    (ρ := 1/8) (ε := 1/32) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨R,hR,hr⟩ := F.paper_scalar_right_of_large_sieve HB
    (ρ := 1/8) (ε := 1/32) (by norm_num) (by norm_num)
  refine ⟨max L R,hL.trans_le (le_max_left ..),k,fun i w hw => ?_⟩
  let t := family i
  let N := (curveAlgorithmicConductor (freyCurve t):ℝ)
  have hN : 1 ≤ N := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (curveAlgorithmicConductor_ne_zero _))
  have hp (a : ℝ) (ha : a ≤ 10) : N^a ≤ N^(10:ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num; exact ha)
  change ‖F.paperDoubleDirichlet.Z (freyCurve t) (1/2) w‖ ≤ max L R*N^10*(1+|w.im|)^k
  rcases hw with hw | hw
  · exact (hl t w hw).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_left ..) (hp _ (by norm_num)) (by positivity) (hL.trans_le (le_max_left ..)).le)
      (by positivity))
  · have hb := (hr t w (by rw [hw]; norm_num)).2.2
    exact hb.trans ((mul_le_mul (le_max_right ..) (hp _ (by norm_num)) (by positivity)
      (hR.trans_le (le_max_right ..)).le).trans (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by linarith [abs_nonneg w.im]))))

end
end AbcLFunctions
