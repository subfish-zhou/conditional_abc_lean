import AbcLFunctions.FreyChandeeRight

namespace AbcLFunctions
noncomputable section

/-- For auxiliary twists supported on 2N, the conductor of the actual curve in
Chandee's estimate is comparable in both directions with Q d². -/
theorem frey_chandee_conductor_comparison (t : AbcTriple) {κ : ℤ} (hκ : SquarefreeTwist κ)
    (hs : κ.natAbs ∣ 2*curveAlgorithmicConductor (freyCurve t)) {d : ℕ} (hd : Squarefree d)
    (hc : d.Coprime (2*curveAlgorithmicConductor (freyCurve t))) :
    let W := twistAt (freyCurve t) κ
    let Q := curveAlgorithmicConductor W
    let T := curveAlgorithmicConductor (twistAt W (d:ℤ))
    T ∣ 2^12*(Q*d^2) ∧ Q*d^2 ∣ 2^12*T := by
  let W := twistAt (freyCurve t) κ
  let X := twistAt (freyCurve t) (κ*(d:ℤ))
  let A := curveAlgorithmicConductor X
  let B := curveAlgorithmicConductor W * d^2
  have hn : (d:ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd.ne_zero
  have hX := twistAt_twistAt_eq_product (freyCurve t) hκ.1 hn
  change curveAlgorithmicConductor (twistAt W (d:ℤ)) ∣ 2^12*B ∧
    B ∣ 2^12*curveAlgorithmicConductor (twistAt W (d:ℤ))
  rw [show twistAt W (d:ℤ) = X from hX]
  have hsf : Squarefree (κ*(d:ℤ)).natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.squarefree_mul (hc.coprime_dvd_right hs).symm]
    exact ⟨hκ.2,hd⟩
  have hA : A ≠ 0 := curveAlgorithmicConductor_ne_zero X
  have hW : curveAlgorithmicConductor W ≠ 0 := curveAlgorithmicConductor_ne_zero W
  have hB : B ≠ 0 := mul_ne_zero hW (pow_ne_zero _ hd.ne_zero)
  have factB (p : ℕ) : B.factorization p = (curveAlgorithmicConductor W).factorization p +
      2*d.factorization p := by
    dsimp only [B]
    rw [Nat.factorization_mul hW (pow_ne_zero _ hd.ne_zero),Finsupp.add_apply,
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  have common (p : ℕ) (hp : p.Prime) (hp₂ : p ≠ 2) : A.factorization p = B.factorization p := by
    have he : (p ∣ t.a*t.b*t.c ∧ ¬p ∣ (κ*(d:ℤ)).natAbs) ↔
        (p ∣ t.a*t.b*t.c ∧ ¬p ∣ κ.natAbs) := by
      by_cases hbad : p ∣ t.a*t.b*t.c
      · have hN : p ∣ curveAlgorithmicConductor (freyCurve t) := by
          apply (hp.dvd_iff_one_le_factorization (curveAlgorithmicConductor_ne_zero _)).mpr
          simp [freyCurve_algorithmicConductor_factorization_odd t hp hp₂,hbad]
        have hpd := hp.coprime_iff_not_dvd.mp (hc.coprime_dvd_right (dvd_mul_of_dvd_right hN 2)).symm
        simp [Int.natAbs_mul,hp.dvd_mul,hpd]
      · simp [hbad]
    rw [factB]
    dsimp only [A,X,W]
    rw [freyTwist_algorithmicConductor_factorization_odd_general t (mul_ne_zero hκ.1 hn) hsf hp hp₂,
      freyTwist_algorithmicConductor_factorization_odd_general t hκ.1 hκ.2 hp hp₂,if_congr he rfl rfl,
      Int.natAbs_mul,Int.natAbs_natCast,Nat.factorization_mul (Int.natAbs_ne_zero.mpr hκ.1) hd.ne_zero,
      Finsupp.add_apply]
    omega
  have boundA : A.factorization 2 ≤ 12 := by
    dsimp only [A,X]
    rw [curveAlgorithmicConductor_factorization _ Nat.prime_two]
    exact freyTwist_ogg_at_two_le t (mul_ne_zero hκ.1 hn) hsf
  have boundB : B.factorization 2 ≤ 12 := by
    have hodd := Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_right.mp hc).1.symm
    rw [factB,Nat.factorization_eq_zero_of_not_dvd hodd,mul_zero,add_zero,
      curveAlgorithmicConductor_factorization _ Nat.prime_two]
    exact freyTwist_ogg_at_two_le t hκ.1 hκ.2
  have compare {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h₂ : a.factorization 2 ≤ 12)
      (hodd : ∀ p : ℕ, p.Prime → p ≠ 2 → a.factorization p = b.factorization p) :
      a ∣ 2^12*b := by
    apply (Nat.factorization_prime_le_iff_dvd ha (mul_ne_zero (by decide) hb)).mp
    intro p hp
    rw [Nat.factorization_mul (by decide : (2:ℕ)^12 ≠ 0) hb,Finsupp.add_apply]
    by_cases hp₂ : p = 2
    · subst p
      rw [Nat.factorization_pow_self Nat.prime_two]
      omega
    · rw [hodd p hp hp₂]
      omega
  exact ⟨compare hA hB boundA common,compare hB hA boundB (fun p hp hp₂ => (common p hp hp₂).symm)⟩

/-- The natural external subpower estimate stated using the conductor of the actual
squarefree twist. Uniformity includes all Frey triples. -/
def TateLevelFrickeForms.FreyTwistConductorSubpower (F : TateLevelFrickeForms) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ (t : AbcTriple) (k : ℤ), SquarefreeTwist k →
    let X := twistAt (freyCurve t) k
    ‖F.bsdInvariants.lFunction X 1‖ ≤ C*(curveAlgorithmicConductor X:ℝ)^η

theorem TateLevelFrickeForms.frey_chandee_of_conductor_subpower (F : TateLevelFrickeForms)
    (hL : F.FreyTwistConductorSubpower) : F.FreyChandeeTwistBound := by
  intro η hη
  obtain ⟨C,hC,h⟩ := hL η hη
  refine ⟨C*((2:ℝ)^12)^η,by positivity,fun t κ hκ hs d hd hc => ?_⟩
  let W := twistAt (freyCurve t) κ
  let X := twistAt W (d:ℤ)
  have hn : (d:ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd.ne_zero
  have hsf : Squarefree (κ*(d:ℤ)).natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.squarefree_mul (hc.coprime_dvd_right hs).symm]
    exact ⟨hκ.2,hd⟩
  have he : X = twistAt (freyCurve t) (κ*(d:ℤ)) := twistAt_twistAt_eq_product _ hκ.1 hn
  have hb : ‖F.bsdInvariants.lFunction X 1‖ ≤ C*(curveAlgorithmicConductor X:ℝ)^η := by
    rw [he]
    exact h t _ ⟨mul_ne_zero hκ.1 hn,hsf⟩
  have hdiv := (frey_chandee_conductor_comparison t hκ hs hd hc).1
  have hq := Nat.le_of_dvd (Nat.mul_pos (by decide : 0 < (2:ℕ)^12)
    (Nat.mul_pos (Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero W)) (pow_pos (Nat.pos_of_ne_zero hd.ne_zero) 2))) hdiv
  have hq' : (curveAlgorithmicConductor X:ℝ) ≤ (2:ℝ)^12*((curveAlgorithmicConductor W:ℝ)*(d:ℝ)^2) := by
    exact_mod_cast hq
  apply hb.trans
  calc
    _ ≤ C*(((2:ℝ)^12)*((curveAlgorithmicConductor W:ℝ)*(d:ℝ)^2))^η := by gcongr
    _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity)]; ring

end
end AbcLFunctions
