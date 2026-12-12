import AbcLFunctions.FreySectorScalarRows

namespace AbcLFunctions
open Finset DirichletSide
noncomputable section

/-- The external central-value estimate cited from Chandee in §4.2, with one constant for
all Frey triples, auxiliary twists and admissible positive squarefree twisting indices. -/
def TateLevelFrickeForms.FreyChandeeTwistBound (F : TateLevelFrickeForms) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ (t : AbcTriple) (κ : ℤ), SquarefreeTwist κ →
    κ.natAbs ∣ 2*curveAlgorithmicConductor (freyCurve t) →
    ∀ d : ℕ, Squarefree d → d.Coprime (2*curveAlgorithmicConductor (freyCurve t)) →
      let W := twistAt (freyCurve t) κ
      ‖F.bsdInvariants.lFunction (twistAt W (d:ℤ)) 1‖ ≤
        C*((curveAlgorithmicConductor W : ℝ)*(d:ℝ)^2)^η

/-- Absolute convergence and subpower conductor bounds for the central character series. -/
theorem TateLevelFrickeForms.frey_character_series_of_chandee (F : TateLevelFrickeForms)
    (hTwist : F.FreyChandeeTwistBound) {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (t : AbcTriple)
      (ξ : DirichletCharacter ℂ (residueClassModulus F.bsdInvariants (freyCurve t)))
      (weight : ℕ → ℂ), (∀ n, ‖weight n‖ ≤ 1) → ∀ w : ℂ, 1+ρ ≤ w.re →
      let a r := characterEllipticTerm F.bsdInvariants.dirichletInputs (freyCurve t)
        (characterTwistParameter ξ) weight r (1/2,w)
      Summable (fun r => ‖a r‖) ∧ ∑' r, ‖a r‖ ≤ B*(curveAlgorithmicConductor (freyCurve t):ℝ)^ε := by
  classical
  let η := min (ρ/4) (ε/3)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηρ : 2*η < ρ := by linarith [show η ≤ ρ/4 from min_le_left ..]
  have hηε : 3*η ≤ ε := by linarith [show η ≤ ε/3 from min_le_right ..]
  obtain ⟨L,hL,hcentral⟩ := hTwist η hη
  obtain ⟨K,hK,hinc⟩ := norm_rationalIncompleteL_central_le F hη
  let A := K*L*((2:ℝ)^15)^η
  have hA : 0 < A := by dsimp [A]; positivity
  apply frey_character_right_series_of_dyadic F hρ (by positivity : 0 ≤ 2*η) hηρ hA
  intro t ξ j rows hr
  let E := freyCurve t
  let κ := characterTwistParameter ξ
  let W := twistAt E κ
  let N : ℝ := curveAlgorithmicConductor E
  let D : ℝ := (2:ℝ)^j
  have hD : 0 < D := by dsimp [D]; positivity
  have hN₁ : 1 ≤ N := by dsimp only [N]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (curveAlgorithmicConductor_ne_zero E)
  have hN := zero_lt_one.trans_le hN₁
  have hκ : SquarefreeTwist κ := by
    have hs : Squarefree κ.natAbs := by
      rw [show κ.natAbs = _ from characterTwistParameter_natAbs ξ]
      exact squarefree_squarefreePart _
    exact ⟨Int.natAbs_ne_zero.mp hs.ne_zero,hs⟩
  have hQ : (curveAlgorithmicConductor W:ℝ) ≤ (2:ℝ)^13*N^2 := by
    dsimp only [N,W,E,κ]
    exact_mod_cast frey_characterTwist_conductor_bound F t ξ
  have hpoint (d : ℕ) (hd : d ∈ rows) :
      ‖rationalIncompleteL F.bsdInvariants E (κ*(d:ℤ)) (1/2)‖ ≤ A*N^ε*D^(2*η) := by
    obtain ⟨hs,hc,_,hu⟩ := hr d hd
    have hd' : (d:ℝ) ≤ 2*D := by
      rw [pow_succ,mul_comm] at hu
      dsimp only [D]
      exact_mod_cast hu.le
    have hq : (curveAlgorithmicConductor W:ℝ)*(d:ℝ)^2 ≤ (2:ℝ)^15*N^2*D^2 := by
      calc
        _ ≤ ((2:ℝ)^13*N^2)*(2*D)^2 := mul_le_mul hQ
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hd' 2) (by positivity) (by positivity)
        _ = _ := by ring
    have h := hcentral t κ hκ (characterTwistParameter_abs_dvd_two_conductor E ξ) d hs hc
    have he := twistAt_twistAt_eq_product E hκ.1 (Int.natCast_ne_zero.mpr hs.ne_zero)
    calc
      _ ≤ K*N^η*‖F.bsdInvariants.lFunction (twistAt W (d:ℤ)) 1‖ := by
        rw [show twistAt W (d:ℤ) = _ from he]
        exact hinc E _
      _ ≤ K*N^η*(L*(((2:ℝ)^15*N^2)*D^2)^η) :=
        mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hq hη.le) hL.le)) (by positivity)
      _ = A*N^(3*η)*D^(2*η) := by
        rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast_mul hD.le,← Real.rpow_natCast_mul hN.le,
          show 3*η = η+2*η by ring,Real.rpow_add hN]
        dsimp only [A]
        push_cast
        ring
      _ ≤ _ := by gcongr
  have hsub : rows ⊆ Ico (2^j) (2^(j+1)) := fun d hd => mem_Ico.mpr (hr d hd).2.2
  have hcardNat : rows.card ≤ 2^j := by
    have hc := card_le_card hsub
    rw [Nat.card_Ico,pow_succ] at hc
    omega
  have hcard : (rows.card : ℝ) ≤ D := by dsimp only [D]; exact_mod_cast hcardNat
  calc
    _ ≤ ∑ d ∈ rows, A*N^ε*D^(2*η) := sum_le_sum hpoint
    _ = (rows.card : ℝ)*(A*N^ε*D^(2*η)) := by simp
    _ ≤ D*(A*N^ε*D^(2*η)) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by change _ = A*N^ε*D^(1+2*η); rw [Real.rpow_add hD,Real.rpow_one]; ring

/-- The sections selected by analytic continuation agree with the absolutely convergent
series, uniformly throughout the right half-plane and in both character indices. -/
theorem TateLevelFrickeForms.paper_character_right_of_chandee (F : TateLevelFrickeForms)
    (hTwist : F.FreyChandeeTwistBound) {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (t : AbcTriple)
      (ψ ξ : ProjectionChar (CurveResidueClasses F.bsdInvariants (freyCurve t)))
      (w : ℂ), 1+ρ ≤ w.re →
        ‖F.paperCharacterRegularization (freyCurve t) (1/2,w) ψ ξ / LocalFactors.polarFactor (1/2,w)‖ ≤
          B*(curveAlgorithmicConductor (freyCurve t):ℝ)^ε :=
  F.paper_character_right_of_series (fun _ h => F.frey_character_series_of_chandee hTwist h hε) hρ

/-- The same constant bounds the scalar average over the two sign rows. -/
theorem TateLevelFrickeForms.paper_scalar_right_of_chandee (F : TateLevelFrickeForms)
    (hTwist : F.FreyChandeeTwistBound) {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (t : AbcTriple) (w : ℂ), 1+ρ ≤ w.re →
      ‖F.paperDoubleDirichlet.Z (freyCurve t) (1/2) w‖ ≤ B*(curveAlgorithmicConductor (freyCurve t):ℝ)^ε := by
  obtain ⟨B,hB,hr⟩ := F.paper_character_right_of_chandee hTwist hρ hε
  refine ⟨B,hB,fun t w hw => ?_⟩
  have hw' : 1 < w.re := by linarith
  have hn : w ≠ 0 := fun he => by norm_num [he] at hw'
  have ho : 1-w ≠ 0 := sub_ne_zero.mpr (fun he => by simp [← he] at hw')
  apply F.paper_Z_norm_le_of_sign_rows _ _ _ _ _ (fun b => hr t 0 _ w hw)
  have he : LocalFactors.polarFactor (1/2,w) = (w*(1-w))^2 := by
    unfold LocalFactors.polarFactor LocalFactors.polarCoordinate; dsimp; ring
  rw [he]
  exact pow_ne_zero _ (mul_ne_zero hn ho)

end
end AbcLFunctions
