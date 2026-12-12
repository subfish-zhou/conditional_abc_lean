import AbcLFunctions.Remark42Tail

/-! The averaged Sha estimate in Remark 4.2 and its large-conductor height bound. -/
namespace AbcLFunctions
open Finset
noncomputable section

/-- The exact rank-zero BSD identity, without a pointwise bound on Sha. -/
def Remark42BSD (I : CurveInvariants) : Prop :=
  ∀ E, I.centralValue E ≠ 0 → I.centralValue E =
    (I.shaOrder E : ℝ) * minimalDifferentialPeriod E * I.tamagawaProduct E / (I.torsionOrder E : ℝ)^2

/-- For a rational elliptic curve, rank zero with finite generation says
that its rational point group is finite. -/
def Remark42AverageSha (I : CurveInvariants) (u : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ A : ℝ, 0 < A ∧ ∀ (t : AbcTriple) (s : Finset ℤ),
    let E := freyCurve t
    let N := (I.conductor E : ℝ)
    let Y := N^u
    (∀ d ∈ s, TwistAdmissible (I.conductor E) d ∧ (d.natAbs : ℝ) < Y ∧
      Finite (twistAt E d).val.toAffine.Point) →
    ∑ d ∈ s, (I.shaOrder (twistAt E d) : ℝ) ≤ A * N^(1/2+δ) * Y^(3/2:ℝ)

/-- Uniform pointwise BSD estimate with the Sha order kept as a factor. -/
private theorem weighted_central_bsd {I : CurveInvariants} (D : DoubleDirichlet I)
    (hF : FreyEstimates I) (bsd : Remark42BSD I) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (t : AbcTriple) (d : ℤ), TwistAdmissible (I.conductor (freyCurve t)) d →
      (D.inputs.incompleteCentral (freyCurve t) d)*((d.natAbs : ℝ)*(t.c : ℝ))^(1/2-δ) ≤
        A * (I.conductor (freyCurve t) : ℝ)^δ * I.shaOrder (twistAt (freyCurve t) d) := by
  let F := freyArithmetic I
  have est : F.Estimates := hF.toArithmetic
  obtain ⟨P,hP,hperiod⟩ := est.period_le
  obtain ⟨A,hA,htam⟩ := F.log_mul_tamagawa_le est hδ
  obtain ⟨B,hB,homit⟩ := rationalCanonicalOmittedEulerProduct_uniform_lower hδ
  refine ⟨P*A/B, by positivity, ?_⟩
  intro t d hd
  let E := freyCurve t
  let W := twistAt E d
  let N : ℝ := I.conductor E
  let v := (d.natAbs : ℝ)*(t.c : ℝ)
  let L := D.inputs.incompleteCentral E d
  let G := rationalCanonicalOmittedEulerProduct W (2*I.conductor E)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast I.conductor_pos E
  have hadm : F.admissible t d := ⟨hd.1,hd.2.1⟩
  have hx : 0 < v := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hd.1)))
    (Nat.cast_pos.mpr t.c_pos)
  have he : I.centralValue W = G*L := rational_restoreEuler D.inputs E hd
  have hL : 0 ≤ L := remark42_incomplete_nonneg_of_bsd D bsd E d hd
  have hpr := hperiod t d hadm
  change minimalDifferentialPeriod W ≤ P * Real.log (2*(t.c:ℝ)) / v^(1/2:ℝ) at hpr
  have hta := htam t d hadm
  change Real.log (2*(t.c:ℝ)) * I.tamagawaProduct W ≤ A*v^δ at hta
  have htors : (1:ℝ) ≤ (I.torsionOrder W : ℝ)^2 :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ I.torsionOrder W from I.torsionOrder_pos W))
  have hbsd : I.centralValue W ≤ (I.shaOrder W : ℝ) * minimalDifferentialPeriod W * I.tamagawaProduct W := by
    by_cases hv : I.centralValue W = 0
    · rw [hv]
      have := minimalDifferentialPeriod_nonneg W
      positivity
    · rw [bsd W hv]
      exact div_le_self (by have := minimalDifferentialPeriod_nonneg W; positivity) htors
  have hlower : B*N^(-δ)*L ≤ I.centralValue W := by
    rw [he]
    exact mul_le_mul_of_nonneg_right (homit W _ (I.conductor_pos E)) hL
  have hfull : I.centralValue W * v^(1/2:ℝ) ≤ (I.shaOrder W : ℝ)*P*A*v^δ := calc
    _ ≤ ((I.shaOrder W : ℝ) * minimalDifferentialPeriod W * I.tamagawaProduct W) * v^(1/2:ℝ) :=
      mul_le_mul_of_nonneg_right hbsd (Real.rpow_nonneg hx.le _)
    _ = (I.shaOrder W : ℝ)* (minimalDifferentialPeriod W*v^(1/2:ℝ)) * I.tamagawaProduct W := by ring
    _ ≤ (I.shaOrder W : ℝ)* (P*Real.log (2*(t.c:ℝ))) * I.tamagawaProduct W := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((le_div_iff₀ (Real.rpow_pos_of_pos hx _)).mp hpr) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ = (I.shaOrder W : ℝ)*P*(Real.log (2*(t.c:ℝ))*I.tamagawaProduct W) := by ring
    _ ≤ _ := by
      simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left hta (show 0 ≤ (I.shaOrder W : ℝ)*P by positivity))
  have hh := (mul_le_mul_of_nonneg_right hlower (Real.rpow_nonneg hx.le (1/2:ℝ))).trans hfull
  change L*v^(1/2-δ) ≤ P*A/B*N^δ*I.shaOrder W
  rw [Real.rpow_sub hx]
  rw [Real.rpow_neg hN.le, inv_eq_one_div] at hh
  have hNv := Real.rpow_pos_of_pos hN δ
  have hxv := Real.rpow_pos_of_pos hx δ
  field_simp at hh ⊢
  nlinarith only [hh]

/-- Bound the positive window in Remark 4.2 using the average order of Sha
on rank-zero twists. The rank implication is the arithmetic input linking
analytic nonvanishing to the finite rational point group. -/
theorem remark42_weighted_window_sha {I : CurveInvariants} (D : DoubleDirichlet I)
    (hF : FreyEstimates I) (bsd : Remark42BSD I)
    (hrank : ∀ E, I.centralValue E ≠ 0 → Finite E.val.toAffine.Point)
    {u : ℝ} (avg : Remark42AverageSha I u) {δ : ℝ} (hδ : 0 < δ) (hs : δ < 1/2) (T : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : AbcTriple, let E := freyCurve t
      let N := (I.conductor E : ℝ)
      let Y := N^u
      let q := 1/2-δ
      ((t.c : ℝ)*Y)^q * (∑ d ∈ remark42Window D E (Y/2) T, D.inputs.incompleteCentral E d) ≤
        A * N^(1/2+2*δ) * Y^(3/2:ℝ) := by
  obtain ⟨K,hK,hpoint⟩ := weighted_central_bsd D hF bsd hδ
  obtain ⟨A,hA,hsum⟩ := avg δ hδ
  let q := 1/2-δ
  let G := (2*(T : ℝ)^2)^q
  have hG : 0 ≤ G := Real.rpow_nonneg (by positivity) _
  refine ⟨G*K*A, by positivity, ?_⟩
  intro t E N Y _
  let U := remark42Window D E (Y/2) T
  have hN : 0 < N := by dsimp [N]; exact_mod_cast I.conductor_pos E
  have hc : 0 ≤ (t.c : ℝ) := Nat.cast_nonneg _
  have hq : 0 < q := sub_pos.mpr hs
  have hmem (d : ℤ) (hd : d ∈ U) := (mem_filter.mp hd).2
  have hadm (d : ℤ) (hd : d ∈ U) := remark42Window_admissible D E (Y/2) T hd
  have hfinite (d : ℤ) (hd : d ∈ U) : Finite (twistAt E d).val.toAffine.Point := by
    apply hrank
    rw [rational_restoreEuler D.inputs E (hadm d hd)]
    obtain ⟨B,hB,h⟩ := rationalCanonicalOmittedEulerProduct_uniform_lower (by norm_num : (0:ℝ)<1)
    have hp := (mul_pos hB (Real.rpow_pos_of_pos hN (-1))).trans_le (h (twistAt E d) _ (I.conductor_pos E))
    exact (mul_pos hp (hmem d hd).2.2).ne'
  have hsum' := hsum t U (fun d hd => ⟨hadm d hd, by linarith only [(hmem d hd).2.1], hfinite d hd⟩)
  change _ ≤ A*N^(1/2+δ)*Y^(3/2:ℝ) at hsum'
  change ((t.c:ℝ)*Y)^q * (∑ d ∈ U, D.inputs.incompleteCentral E d) ≤ _
  calc
    _ = ∑ d ∈ U, ((t.c:ℝ)*Y)^q * D.inputs.incompleteCentral E d := mul_sum ..
    _ ≤ ∑ d ∈ U, G*K*N^δ * (I.shaOrder (twistAt E d) : ℝ) := by
      apply sum_le_sum
      intro d hd
      let v := (d.natAbs : ℝ)*(t.c:ℝ)
      have hv : 0 ≤ v := by dsimp [v]; positivity
      have hscale : (t.c:ℝ)*Y ≤ (2*(T:ℝ)^2)*v := by
        have hx := (hmem d hd).1
        dsimp [v]
        nlinarith only [mul_le_mul_of_nonneg_right hx.le hc]
      have hp := Real.rpow_le_rpow (mul_nonneg hc (Real.rpow_nonneg hN.le _)) hscale hq.le
      rw [Real.mul_rpow (by positivity) hv] at hp
      have hval := hpoint t d (hadm d hd)
      calc
        _ ≤ (G*v^q)*D.inputs.incompleteCentral E d :=
          mul_le_mul_of_nonneg_right hp (hmem d hd).2.2.le
        _ = G*(D.inputs.incompleteCentral E d*v^q) := by ring
        _ ≤ G*(K*N^δ*I.shaOrder (twistAt E d)) := mul_le_mul_of_nonneg_left hval hG
        _ = _ := by ring
    _ = G*K*N^δ * ∑ d ∈ U, (I.shaOrder (twistAt E d) : ℝ) := (mul_sum ..).symm
    _ ≤ G*K*N^δ * (A*N^(1/2+δ)*Y^(3/2:ℝ)) := mul_le_mul_of_nonneg_left hsum' (by positivity)
    _ = _ := by
      rw [show 1/2+2*δ = δ+(1/2+δ) by ring, Real.rpow_add hN δ (1/2+δ)]
      ring

/-- The large-conductor height inequality in the last line of Remark 4.2.
The lower bound on the residue is needed only on the Frey family. -/
theorem remark42_height_large_conductor {I : CurveInvariants} (D : DoubleDirichlet I)
    (M : FirstMomentInputs D) (hLin : Hypothesis12 D) (hF : FreyEstimates I)
    (bsd : Remark42BSD I) (hrank : ∀ E, I.centralValue E ≠ 0 → Finite E.val.toAffine.Point)
    {u : ℝ} (avg : Remark42AverageSha I u) {δ : ℝ} (hδ : 0 < δ) (hsmall : δ < 1/4)
    (hu : δ < u/8) {b : ℝ} (hb : 0 < b)
    (lower : ∀ t, b*(I.conductor (freyCurve t) : ℝ)^(-δ) ≤ M.residue (freyCurve t)) :
    ∃ N₀ C : ℝ, 0 < C ∧ ∀ t : AbcTriple, let N := (I.conductor (freyCurve t) : ℝ)
      N₀ ≤ N → (t.c : ℝ)^(1/2-δ) ≤ C*N^(1/2+(3+u)*δ) := by
  obtain ⟨T,N₀,hmass⟩ := remark42_positive_bounded_mass D M hLin bsd hδ hsmall hu hb
  obtain ⟨H,hH,hupper⟩ := remark42_bounded_factors_upper T
  obtain ⟨A,hA,hsha⟩ := remark42_weighted_window_sha D hF bsd hrank avg hδ (by linarith) T
  let C := 4*H*A/b
  refine ⟨N₀,max 1 C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro t N hN₀
  let E := freyCurve t
  let Y := N^u
  let q := 1/2-δ
  let W := ∑ d ∈ remark42Window D E (Y/2) T, D.inputs.incompleteCentral E d
  have hN : 0 < N := by dsimp [N]; exact_mod_cast I.conductor_pos _
  have hY : 0 < Y := Real.rpow_pos_of_pos hN _
  have hpos : 0 < (t.c : ℝ)*Y := mul_pos (Nat.cast_pos.mpr t.c_pos) hY
  have hlow : b*N^(-δ)*(Y/2)/2 ≤ H*W := calc
    _ ≤ M.residue E*(Y/2)/2 := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (lower t) (by positivity)) (by norm_num)
    _ ≤ _ := (hmass E hN₀ (lower t)).trans (hupper D E _ (by positivity))
  have hcomb : (b*N^(-δ)*(Y/2)/2)*((t.c:ℝ)*Y)^q ≤ H*A*N^(1/2+2*δ)*Y^(3/2:ℝ) := calc
    _ ≤ (H*W)*((t.c:ℝ)*Y)^q := mul_le_mul_of_nonneg_right hlow (Real.rpow_nonneg hpos.le _)
    _ = H*(((t.c:ℝ)*Y)^q*W) := by ring
    _ ≤ H*(A*N^(1/2+2*δ)*Y^(3/2:ℝ)) := mul_le_mul_of_nonneg_left (hsha t) hH
    _ = _ := by ring
  have hsplit : N^(1/2+(3+u)*δ) = N^(1/2+2*δ)*(N^δ*Y^δ) := by
    change _ = N^(1/2+2*δ)*(N^δ*(N^u)^δ)
    rw [← Real.rpow_mul hN.le, ← Real.rpow_add hN, ← Real.rpow_add hN]
    congr 1
    ring
  have hsplitY : Y^(3/2:ℝ) = (Y^δ*Y)*Y^q := by
    rw [← Real.rpow_one Y] at ⊢
    simp only [Real.rpow_one]
    calc
      _ = Y^((δ+1)+q) := by dsimp [q]; congr 1; ring
      _ = _ := by rw [Real.rpow_add hY (δ+1) q, Real.rpow_add hY δ 1, Real.rpow_one]
  let g := b*N^(-δ)*Y*Y^q/4
  have hg : 0 < g := by dsimp [g]; positivity
  have he : (t.c:ℝ)^q*g ≤ (C*N^(1/2+(3+u)*δ))*g := calc
    _ = (b*N^(-δ)*(Y/2)/2)*((t.c:ℝ)*Y)^q := by
      rw [Real.mul_rpow (Nat.cast_nonneg _) hY.le]
      dsimp [g]
      ring
    _ ≤ _ := hcomb
    _ = _ := by
      dsimp only [C,g]
      rw [hsplit,hsplitY,Real.rpow_neg hN.le]
      have hpow := (Real.rpow_pos_of_pos hN δ).ne'
      field_simp
  exact (le_of_mul_le_mul_right he hg).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ C) (Real.rpow_nonneg hN.le _))

/-- The bounded-conductor finiteness used in the last sentence of Remark 4.2.
The paper invokes the S-unit theorem here. -/
def Remark42BoundedConductor (I : CurveInvariants) : Prop :=
  ∀ B : ℝ, {t : AbcTriple | (I.conductor (freyCurve t) : ℝ) < B}.Finite

/-- The averaged-Sha implication of Remark 4.2 with the arithmetic and residue
inputs displayed separately. -/
theorem remark42_abc_of_average_sha {I : CurveInvariants} (D : DoubleDirichlet I)
    (M : FirstMomentInputs D) (hLin : Hypothesis12 D) (hF : FreyEstimates I)
    (bsd : Remark42BSD I) (hrank : ∀ E, I.centralValue E ≠ 0 → Finite E.val.toAffine.Point)
    {u : ℝ} (hu : 0 < u) (avg : Remark42AverageSha I u) (hfin : Remark42BoundedConductor I)
    (lower : ∀ δ : ℝ, 0 < δ → ∃ b : ℝ, 0 < b ∧
      ∀ t, b*(I.conductor (freyCurve t) : ℝ)^(-δ) ≤ M.residue (freyCurve t)) : AbcConjecture := by
  intro ε hε
  let δ := min (min (1/8) (u/16)) (ε/(4*(4+u+ε)))
  have den : 0 < 4*(4+u+ε) := by positivity
  have hδ : 0 < δ := lt_min (lt_min (by norm_num) (by positivity)) (div_pos hε den)
  have hsmall : δ < 1/4 := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by norm_num))
  have hu' : δ < u/8 :=
    (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
  have hδ' := (le_div_iff₀ den).mp (show δ ≤ ε/(4*(4+u+ε)) from min_le_right _ _)
  let q := 1/2-δ
  let e := 1/2+(3+u)*δ
  have hq : 0 < q := by dsimp [q]; linarith
  have he : 0 ≤ e := by dsimp [e]; positivity
  have htarget : e * q⁻¹ ≤ 1+ε := by
    rw [← div_eq_mul_inv, div_le_iff₀ hq]
    dsimp [e,q]
    nlinarith only [hδ',hε.le]
  obtain ⟨b,hb,hl⟩ := lower δ hδ
  obtain ⟨N₀,C,hC,hheight⟩ := remark42_height_large_conductor D M hLin hF bsd hrank avg hδ hsmall hu' hb hl
  obtain ⟨J,hJ,hN⟩ := hF.conductor
  have hbdd := ((hfin N₀).image (fun t : AbcTriple => (t.c:ℝ))).bddAbove
  obtain ⟨B,hB⟩ := hbdd
  let K := (C*J^e)^q⁻¹
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨max K B, hK.trans_le (le_max_left _ _), fun t => ?_⟩
  let N : ℝ := I.conductor (freyCurve t)
  let R : ℝ := t.rad
  have hR : 1 ≤ R := by dsimp [R]; exact_mod_cast t.one_le_rad
  have hRp := zero_lt_one.trans_le hR
  by_cases hlarge : N₀ ≤ N
  · have hcore : (t.c:ℝ)^q ≤ C*J^e*R^e := calc
      _ ≤ C*N^e := hheight t hlarge
      _ ≤ C*(J*R)^e := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (hN t) he) hC.le
      _ = _ := by rw [Real.mul_rpow hJ.le hRp.le]; ring
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hcore (inv_nonneg.mpr hq.le)
    rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_inv_cancel₀ hq.ne', Real.rpow_one,
      Real.mul_rpow (show 0 ≤ C*J^e by positivity) (Real.rpow_nonneg hRp.le _),
      ← Real.rpow_mul hRp.le] at h
    exact h.trans (mul_le_mul (le_max_left K B) (Real.rpow_le_rpow_of_exponent_le hR htarget)
      (Real.rpow_nonneg hRp.le _) (hK.le.trans (le_max_left _ _)))
  · have hct : (t.c : ℝ) ≤ B := hB ⟨t,lt_of_not_ge hlarge,rfl⟩
    exact (hct.trans (le_max_right K B)).trans
      (le_mul_of_one_le_right (hK.le.trans (le_max_left _ _)) (Real.one_le_rpow hR (by positivity)))

end
end AbcLFunctions
