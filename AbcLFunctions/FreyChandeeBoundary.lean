import AbcLFunctions.FreyHeathBrownBoundary
import AbcLFunctions.FreyChandeeRight

namespace AbcLFunctions
open DirichletSide
noncomputable section

/-- The right boundary estimate needed from the twist bound of Chandee in §4.2. -/
def TateLevelFrickeForms.SubpowerCharacterRightBoundary (F : TateLevelFrickeForms) : Prop :=
  ∀ ρ ε : ℝ, 0 < ρ → ρ < 1/4 → 0 < ε → ∃ R : ℝ, 0 < R ∧
    ∀ (t : AbcTriple) (w : ℂ), w.re = 1+ρ →
      ∀ ψ ξ, ‖F.paperCharacterRegularization (freyCurve t) (1/2,w) ψ ξ /
        LocalFactors.polarFactor (1/2,w)‖ ≤ R*(curveAlgorithmicConductor (freyCurve t):ℝ)^ε

theorem TateLevelFrickeForms.paper_character_subpower_of_chandee (F : TateLevelFrickeForms)
    (hTwist : F.FreyChandeeTwistBound) : F.SubpowerCharacterRightBoundary := by
  intro ρ ε hρ _ hε
  obtain ⟨R,hR,hr⟩ := F.paper_character_right_of_chandee hTwist hρ hε
  exact ⟨R,hR,fun t w hw ψ ξ => hr t ψ ξ w hw.ge⟩

/-- A subpower bound for the actual character rows on the right supplies both
scalar boundaries in the GRH branch, with the three-reflection loss on the left. -/
theorem TateLevelFrickeForms.paper_frey_boundary_of_character_subpower (F : TateLevelFrickeForms)
    (hRight : F.SubpowerCharacterRightBoundary) :
    FreyBoundaryEstimates F.paperDoubleDirichlet 1 0 := by
  obtain ⟨k,hmatrix⟩ := frey_left_triple_matrix_uniform F
  refine ⟨1,zero_le_one, fun ρ hρ hρ' ν hν _ => ?_⟩
  obtain ⟨M,hM,hm⟩ := hmatrix (ν/2) (half_pos hν)
  obtain ⟨R,hR,hr⟩ := hRight ρ (ν/2) hρ hρ' (half_pos hν)
  let C := max (M*R) R
  have hC : 0 < C := hR.trans_le (le_max_right ..)
  refine ⟨C,hC,k,fun t y => ?_⟩
  let E := freyCurve t
  let N : ℝ := curveAlgorithmicConductor E
  let w : ℂ := ⟨-ρ,y⟩
  let v : ℂ := ⟨1+ρ,y⟩
  have hN₁ : 1 ≤ N := by
    dsimp only [N]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (curveAlgorithmicConductor_ne_zero E)
  have hN := zero_lt_one.trans_le hN₁
  have hp (z : ℂ) (hz : z.re < 0 ∨ 1 < z.re) : LocalFactors.polarFactor (1/2,z) ≠ 0 := by
    have h₀ : z ≠ 0 := fun he => by norm_num [he] at hz
    have h₁ : z ≠ 1 := fun he => by norm_num [he] at hz
    rw [central_polarFactor]
    exact mul_ne_zero (pow_ne_zero _ h₀) (pow_ne_zero _ (sub_ne_zero.mpr h₁))
  have hv : v.re = 1+ρ := rfl
  have hw : w.re = -ρ := rfl
  have hH : 1 ≤ (1+|y|)^k := one_le_pow₀ (by linarith [abs_nonneg y])
  change ‖F.paperDoubleDirichlet.Z E (1/2) w‖ ≤ C*N^(1+4*ρ+1*ν)*(1+|y|)^k ∧
    ‖F.paperDoubleDirichlet.Z E (1/2) v‖ ≤ C*N^(0+1*ν)*(1+|y|)^k
  rw [one_mul,zero_add]
  constructor
  · apply F.paper_Z_norm_le_of_sign_rows E _ _ (hp w (Or.inl (by rw [hw]; linarith)))
    intro b
    let ξ := ellipticSignCharacter (I := F.bsdInvariants) E b
    let u : CurveCharacterVector F.bsdInvariants E := fun ψ η =>
      F.paperCharacterRegularization E (1/2,1-w) ψ η / LocalFactors.polarFactor (1/2,1-w)
    have hu (ψ η) : ‖u ψ η‖ ≤ R*N^(ν/2) :=
      hr t (1-w) (by simp [Complex.sub_re,hw]) ψ η
    have h := hm ρ hρ.le hρ'.le t ξ w hw u (R*N^(ν/2)) (by positivity) hu
    have eq := congrArg (fun V : CurveCharacterVector F.bsdInvariants E => V 0 ξ)
      (F.paper_normalized_central_bab E w (by rw [hw]; linarith))
    apply (congrArg norm eq).le.trans (h.trans ?_)
    change M*(1+|y|)^k*N^(1+4*ρ+ν/2)*(R*N^(ν/2)) ≤ C*N^(1+4*ρ+ν)*(1+|y|)^k
    calc
      _ = M*R*N^(1+4*ρ+ν)*(1+|y|)^k := by
        rw [show 1+4*ρ+ν = (1+4*ρ+ν/2)+(ν/2) by ring,Real.rpow_add hN (1+4*ρ+ν/2) (ν/2)]
        ring
      _ ≤ _ := by gcongr; exact le_max_left ..
  · apply F.paper_Z_norm_le_of_sign_rows E _ _ (hp v (Or.inr (by rw [hv]; linarith)))
    intro b
    apply (hr t _ hv 0 (ellipticSignCharacter E b)).trans
    calc
      R*N^(ν/2) ≤ C*N^ν := mul_le_mul (le_max_right ..)
        (Real.rpow_le_rpow_of_exponent_le hN₁ (half_le_self hν.le)) (by positivity) hC.le
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hH

theorem TateLevelFrickeForms.paper_frey_half_of_character_subpower (F : TateLevelFrickeForms)
    (hRight : F.SubpowerCharacterRightBoundary) : FreyLindelofBound F.paperDoubleDirichlet (1/2) :=
  freyLindelofBound_half (F.paperSectors.freyClearedStripFiniteOrder F.conductor_dvd_twice)
    (F.paper_frey_boundary_of_character_subpower hRight)

/-- The exponent 2 in (4.3) from the subpower character right boundary. -/
theorem TateLevelFrickeForms.paper_two_of_character_subpower (F : TateLevelFrickeForms)
    (hRight : F.SubpowerCharacterRightBoundary) (hBSD : F.Hypothesis11)
    (lower : ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ t : AbcTriple,
      c * (curveAlgorithmicConductor (freyCurve t) : ℝ)^(-δ) ≤ F.incompleteAdjointResidue (freyCurve t)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ t : AbcTriple,
      (t.c : ℝ) ≤ C * (t.rad : ℝ) ^ (2+ε) := by
  let M : FirstMomentInputs F.paperDoubleDirichlet := .ofFrickeForms F.bsdFrickeForms
    curveAlgorithmicConductor_dvd_leastIntegralDiscriminant F.incompleteAdjointResidue
    F.incompleteAdjointResidueClasses (F.paperSectors.centralFiniteOrder F.conductor_dvd_twice)
  exact abc_two_of_frey_boundary M lower (F.freyEstimates _ _ _) (F.bsdInvariants_hypothesis11 hBSD)
    (F.paperSectors.freyClearedStripFiniteOrder F.conductor_dvd_twice)
    (F.paper_frey_boundary_of_character_subpower hRight)

/-- The central-line estimate from Chandee's stated bound for the quadratic twists. -/
theorem TateLevelFrickeForms.paper_frey_half_of_chandee (F : TateLevelFrickeForms)
    (hTwist : F.FreyChandeeTwistBound) : FreyLindelofBound F.paperDoubleDirichlet (1/2) :=
  F.paper_frey_half_of_character_subpower (F.paper_character_subpower_of_chandee hTwist)

/-- The exponent 2 from Chandee's twist bound and the explicit lower bound on the residue. -/
theorem TateLevelFrickeForms.paper_two_of_chandee (F : TateLevelFrickeForms)
    (hTwist : F.FreyChandeeTwistBound) (hBSD : F.Hypothesis11)
    (lower : ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ t : AbcTriple,
      c * (curveAlgorithmicConductor (freyCurve t) : ℝ)^(-δ) ≤ F.incompleteAdjointResidue (freyCurve t)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ t : AbcTriple,
      (t.c : ℝ) ≤ C * (t.rad : ℝ) ^ (2+ε) :=
  F.paper_two_of_character_subpower (F.paper_character_subpower_of_chandee hTwist) hBSD lower

end
end AbcLFunctions
