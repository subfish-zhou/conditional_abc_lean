import AbcLFunctions.FreyLeftTripleMatrix
import AbcLFunctions.FreyCentralBAB
import AbcLFunctions.FreySectorScalarRows
import AbcLFunctions.FreyScalarRightMoment
import AbcLFunctions.FreySectorStrip
import AbcLFunctions.FreyResidueLower

namespace AbcLFunctions
open DirichletSide
noncomputable section

/-- The two sign rows of the actual Frey series give the left boundary in §4.2. -/
theorem TateLevelFrickeForms.paper_scalar_left_of_large_sieve (F : TateLevelFrickeForms)
    (HB : HeathBrownQuadraticLargeSieve) {ρ ε : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1/4)
    (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∃ k : ℕ, ∀ (t : AbcTriple) (w : ℂ), w.re = -ρ →
      ‖F.paperDoubleDirichlet.Z (freyCurve t) (1/2) w‖ ≤
        B*(curveAlgorithmicConductor (freyCurve t):ℝ)^(3/2+4*ρ+ε)*(1+|w.im|)^k := by
  obtain ⟨k, hmatrix⟩ := frey_left_triple_matrix_uniform F
  obtain ⟨M, hM, hm⟩ := hmatrix (ε/2) (half_pos hε)
  obtain ⟨R, hR, hr⟩ := F.paper_character_right_of_large_sieve HB hρ (half_pos hε)
  refine ⟨M*R, mul_pos hM hR, k, fun t w hw => ?_⟩
  let E := freyCurve t
  let N : ℝ := curveAlgorithmicConductor E
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero E))
  have hp : LocalFactors.polarFactor (1/2,w) ≠ 0 := by
    have h₀ : w ≠ 0 := by
      intro he
      simp [he] at hw
      linarith
    have h₁ : w ≠ 1 := by
      intro he
      simp [he] at hw
      linarith
    rw [central_polarFactor]
    exact mul_ne_zero (pow_ne_zero _ h₀) (pow_ne_zero _ (sub_ne_zero.mpr h₁))
  apply F.paper_Z_norm_le_of_sign_rows E _ _ hp
  intro b
  let ξ := ellipticSignCharacter (I := F.bsdInvariants) E b
  let u : CurveCharacterVector F.bsdInvariants E :=
    fun ψ η => F.paperCharacterRegularization E (1/2,1-w) ψ η / LocalFactors.polarFactor (1/2,1-w)
  have hu (ψ η) : ‖u ψ η‖ ≤ R*N^(1/2+ε/2) := hr t ψ η (1-w) (by simp [Complex.sub_re,hw])
  have h := hm ρ hρ.le hρ'.le t ξ w hw u (R*N^(1/2+ε/2)) (by positivity) hu
  have eq := congrArg (fun v : CurveCharacterVector F.bsdInvariants E => v 0 ξ)
    (F.paper_normalized_central_bab E w (by linarith))
  apply (congrArg norm eq).le.trans (h.trans ?_)
  change M*(1+|w.im|)^k*N^(1+4*ρ+ε/2)*(R*N^(1/2+ε/2)) ≤
    M*R*N^(3/2+4*ρ+ε)*(1+|w.im|)^k
  rw [show (3/2+4*ρ+ε : ℝ) = (1+4*ρ+ε/2)+(1/2+ε/2) by ring,
    Real.rpow_add hN (1+4*ρ+ε/2) (1/2+ε/2)]
  exact le_of_eq (by ring)

/-- Both scalar boundaries for the canonical Frey series under the quadratic large sieve. -/
theorem TateLevelFrickeForms.paper_frey_boundary_of_large_sieve (F : TateLevelFrickeForms)
    (HB : HeathBrownQuadraticLargeSieve) :
    FreyBoundaryEstimates F.paperDoubleDirichlet (3/2) (1/4) := by
  refine ⟨1, zero_le_one, fun ρ hρ hρ' ν hν _ => ?_⟩
  obtain ⟨L,hL,k,hl⟩ := F.paper_scalar_left_of_large_sieve HB hρ hρ' hν
  obtain ⟨R,hR,hr⟩ := F.paper_scalar_right_of_large_sieve HB hρ hν
  refine ⟨max L R, hL.trans_le (le_max_left ..), k, fun t y => ?_⟩
  change _ ≤ max L R*(curveAlgorithmicConductor (freyCurve t):ℝ)^(3/2+4*ρ+1*ν)*(1+|y|)^k ∧
    _ ≤ max L R*(curveAlgorithmicConductor (freyCurve t):ℝ)^(1/4+1*ν)*(1+|y|)^k
  rw [one_mul]
  constructor
  · apply (hl t ⟨-ρ,y⟩ rfl).trans
    gcongr
    exact le_max_left .. 
  · apply (hr t ⟨1+ρ,y⟩ le_rfl).2.2.trans
    calc
      _ ≤ max L R*(curveAlgorithmicConductor (freyCurve t):ℝ)^(1/4+ν) := by
        gcongr
        exact le_max_right ..
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [abs_nonneg y]))

/-- The non-GRH critical-line exponent of §4.2 for the paper's Frey series. -/
theorem TateLevelFrickeForms.paper_frey_seven_eighths_of_large_sieve (F : TateLevelFrickeForms)
    (HB : HeathBrownQuadraticLargeSieve) : FreyLindelofBound F.paperDoubleDirichlet (7/8) :=
  freyLindelofBound_seven_eighths
    (F.paperSectors.freyClearedStripFiniteOrder F.conductor_dvd_twice)
    (F.paper_frey_boundary_of_large_sieve HB)

/-- With the lower bound for the explicit Frey residue and Hypothesis 1.1,
the large sieve gives the exponent 11/4 in (4.3). -/
theorem TateLevelFrickeForms.paper_eleven_fourths_of_large_sieve (F : TateLevelFrickeForms)
    (HB : HeathBrownQuadraticLargeSieve) (hBSD : F.Hypothesis11)
    (lower : ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ t : AbcTriple,
      c * (curveAlgorithmicConductor (freyCurve t) : ℝ)^(-δ) ≤ F.incompleteAdjointResidue (freyCurve t)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ t : AbcTriple,
      (t.c : ℝ) ≤ C * (t.rad : ℝ) ^ (11/4+ε) := by
  let M : FirstMomentInputs F.paperDoubleDirichlet := .ofFrickeForms F.bsdFrickeForms
    curveAlgorithmicConductor_dvd_leastIntegralDiscriminant F.incompleteAdjointResidue
    F.incompleteAdjointResidueClasses (F.paperSectors.centralFiniteOrder F.conductor_dvd_twice)
  exact abc_eleven_fourths_of_frey_boundary M lower (F.freyEstimates _ _ _)
    (F.bsdInvariants_hypothesis11 hBSD) (F.paperSectors.freyClearedStripFiniteOrder F.conductor_dvd_twice)
    (F.paper_frey_boundary_of_large_sieve HB)

end
end AbcLFunctions
