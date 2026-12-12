import AbcLFunctions.FreyWatkinsGoodPrimes
import AbcLFunctions.WatkinsAnalyticScale

namespace AbcLFunctions
open Complex Set
noncomputable section

/-- Using the square of the elliptic conductor as the analytic scale gives a
uniform residue lower bound even when the size of the adjoint conductor
relative to the odd bad support is unknown. The fourth power is needed only
at large elliptic conductor and adjoint conductor at least 142. -/
theorem TateLevelFrickeForms.frey_residue_lower_at_elliptic_scale (F : TateLevelFrickeForms)
    (A : ∀ t : {t : AbcTriple // ¬IsIntegral ℤ (freyJ t)},
      CurveSymmetricSquareInput F F.paperSectors (freyCurve t.val))
    (H₄ : ∃ M : ℕ, ∀ t, M ≤ curveAlgorithmicConductor (freyCurve t.val) →
      142 ≤ (A t).artin.conductor → Nonempty (WatkinsGoodPrimeCompletion F.bsdInvariants (freyCurve t.val)
        ((A t).artin.conductor:ℝ) (A t).adjointData.L)) :
    F.EventualFreyResidueLower := by
  classical
  let T := {t : AbcTriple // ¬ IsIntegral ℤ (freyJ t)}
  let N (t : T) := curveAlgorithmicConductor (freyCurve t.val)
  let Q (t : T) := (A t).artin.conductor
  obtain ⟨B,hB⟩ := watkins_interval_at_scale 2 (by norm_num)
  obtain ⟨K,hK⟩ := exists_nat_gt B
  obtain ⟨M,hM⟩ := H₄
  let L := max 142 (max M K)
  let U := {t : T // L ≤ N t}
  have hNsq (i : U) : N i.val ≤ N i.val^2 := Nat.le_self_pow (by decide) _
  have hlarge (i : U) : 142 ≤ N i.val^2 := ((le_max_left ..).trans i.property).trans (hNsq i)
  let V (i : U) := ((A i.val).continuation 1).re
  let D (i : U) : AdjointLData (Q i.val : ℝ) (V i) := (A i.val).adjointData
  let R : SymmetricSquareLocalData (fun i : U => N i.val) (fun i => F.incompleteAdjointResidue (freyCurve i.val.val)) :=
    { adjConductor := fun i => (N i.val)^2, adjValue := V, inverseRoots := fun i => (D i).root
      adjConductor_le := fun _ => le_rfl
      adjValue_pos := fun i => (D i).value_pos
      local_degree := fun i p hp => (D i).local_degree p (Nat.prime_of_mem_primeFactors hp)
      local_unit := fun i p hp => (D i).local_root_norm p (Nat.prime_of_mem_primeFactors hp)
      residue_eq := fun i => F.incompleteAdjointResidue_eq _ (D i) (fun _ _ h => (A i.val).adjointData_root h)
      watkinsBound := by
        obtain ⟨c,hc,h⟩ := adjoint_log_lower_at_scale
        obtain ⟨a,ha,ha'⟩ := small_adjoint_uniform_lower
        refine ⟨min c (a*Real.log 142),lt_min hc (mul_pos ha (Real.log_pos (by norm_num))),fun i hi => ?_⟩
        let E := freyCurve i.val.val
        let X : ℝ := ((N i.val)^2 : ℕ)
        have hx : 142 ≤ X := by dsimp only [X]; exact_mod_cast hi
        have hp : 1 ≤ (Q i.val:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (A i.val).artin.conductor_ne_zero
        have hx₁ : 0 < Real.log X := Real.log_pos (by linarith)
        by_cases hs : 142 ≤ Q i.val
        swap
        · have hh := ha' hp (show (Q i.val:ℝ) ≤ 142 by exact_mod_cast Nat.le_of_not_ge hs) (D i)
          change min c (a*Real.log 142)/Real.log X ≤ V i
          apply le_trans _ hh
          exact (div_le_iff₀ hx₁).mpr ((min_le_right ..).trans
            (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hx) ha.le))
        have hscale : (Q i.val:ℝ) ≤ X := by dsimp only [X,Q,N]; exact_mod_cast (A i.val).artin.conductor_le_square
        apply (div_le_div_of_nonneg_right (min_le_left ..) hx₁.le).trans (h hx hp hscale (D i).value_pos (D i) _ _)
        · let m := 2*N i.val
          have hMK : max M K ≤ N i.val := (le_max_right ..).trans i.property
          obtain ⟨H⟩ := hM i.val ((le_max_left ..).trans hMK) hs
          let roots := actualFourthPowerRoots F.bsdInvariants E H.badRoots
          have rows := actualFourthPowerRoot_rows (A i.val) H.badRoots H.bad
          obtain ⟨b,hb⟩ := H.agrees
          have he := fourthPower_hasProd_of_farRight (fun p hp => (rows p hp).1) (fun p hp => (rows p hp).2.1)
            H.completion.analytic_fourth hb
          have hm : m ≠ 0 := mul_ne_zero (by decide) (curveAlgorithmicConductor_ne_zero E)
          have hxB : B ≤ X := hK.le.trans (by dsimp only [X]; exact_mod_cast ((le_max_right M K).trans hMK).trans (hNsq i))
          have hmod : (m:ℝ) ≤ 2*X := by dsimp only [m,X]; exact_mod_cast Nat.mul_le_mul_left 2 (hNsq i)
          apply hB hxB (zero_lt_one.trans_le hp) hscale (D i) H.completion m hm hmod roots
            (fun p hp => (rows p hp).1) (fun p hp => (rows p hp).2.1) (fun y hy => he (y:ℂ) hy)
          intro p hp' hpm k
          have hcop := hp'.coprime_iff_not_dvd.mpr (fun hd => hpm (Nat.mem_primeFactors.mpr ⟨hp',hd,hm⟩))
          exact ((rows p hp').2.2 hcop).trace_nonneg k
        · exact actual_adjoint_right_strip_growth F.paperSectors F.conductor_dvd_twice E
            (D i).L (D i).entire (D i).root (D i).local_root_norm (fun _ _ hc => (A i.val).adjointData_root hc)
            (T := 1) (D i).eulerProduct 5 }
  intro δ hδ
  have hsmall : ∃ c : ℝ, 0<c ∧ ∀ i, R.adjConductor i < 142 → c ≤ R.adjValue i :=
    ⟨1,zero_lt_one,fun i hi => False.elim ((Nat.not_lt.mpr (hlarge i)) hi)⟩
  obtain ⟨c,hc,h⟩ := R.uniform_lower_of_small_bound hsmall (fun i => Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero _)) δ hδ
  exact ⟨L,c,hc,fun t hj hn => h ⟨⟨t,hj⟩,Nat.le_of_lt hn⟩⟩

end
end AbcLFunctions
