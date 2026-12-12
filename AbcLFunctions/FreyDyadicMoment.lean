import AbcLFunctions.FreyDyadicTwistSign
import AbcLFunctions.DyadicTwistMoment

namespace AbcLFunctions
open Finset DirichletSide
noncomputable section

/-- Enlarging the column cutoff by a fixed factor costs only a fixed
factor in the large-sieve constant. -/
private theorem largeSieveOn_scaled_columns {a : ℝ} (ha : 1 ≤ a) :
    QuadraticLargeSieveOn (fun D U => D^2 ≤ a*U) := by
  intro ε hε
  obtain ⟨K,hK,h⟩ := heathBrown_of_square_separation hε
  have ha' := zero_lt_one.trans_le ha
  refine ⟨K*a^ε*a,by positivity,?_⟩
  intro D U rows cols hD hU hsep hr hc c
  have hDL := zero_lt_one.trans_le hD
  have hUL := zero_lt_one.trans_le hU
  have hU' := le_mul_of_one_le_left hUL.le ha
  have hb := h D (a*U) rows cols hD (hU.trans hU') (Or.inl hsep) hr
    (fun n hn => ⟨(hc n hn).1,(hc n hn).2.1,(hc n hn).2.2.trans hU'⟩) c
  have hsum : 0 ≤ ∑ n ∈ cols,‖c n‖^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ hsum
  rw [show D*(a*U) = a*(D*U) by ring,Real.mul_rpow ha'.le (mul_pos hDL hUL).le]
  calc
    _ ≤ K*(a^ε*(D*U)^ε)*(a*(D+U)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [le_mul_of_one_le_left hDL.le ha, mul_add a D U]
    _ = _ := by ring

/-- Equation (4.4) for every squarefree auxiliary twist supported on 2N.
The same constant applies to all Frey triples and all subsets of the dyadic block. -/
private theorem frey_auxiliary_dyadic_moment_on (F : TateLevelFrickeForms)
    {region : ℝ → ℝ → Prop} (HB : QuadraticLargeSieveOn region) {ν : ℝ} (hν : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : AbcTriple) (κ : ℤ), SquarefreeTwist κ →
      κ.natAbs ∣ 2 * curveAlgorithmicConductor (freyCurve t) →
      ∀ (D : ℝ) (rows : Finset ℕ), 1 ≤ D →
      (∀ d ∈ rows, ∀ x, D*Real.sqrt (curveAlgorithmicConductor
        (twistAt (freyCurve t) (κ*jacobiSym (-1) d))) ≤ x → region D x) →
      (∀ d ∈ rows, Squarefree d ∧ d.Coprime (2*curveAlgorithmicConductor (freyCurve t)) ∧
        D ≤ d ∧ (d:ℝ) < 2*D) →
      ∑ d ∈ rows, ‖F.bsdInvariants.lFunction (twistAt (twistAt (freyCurve t) κ) (d:ℤ)) 1‖ ≤
        C*(curveAlgorithmicConductor (twistAt (freyCurve t) κ):ℝ)^(1/4+ν)*D^(1+ν) := by
  classical
  obtain ⟨A,hA,hm⟩ := canonical_twist_dyadic_moment_on F HB hν
  let e := 1/4+ν
  have he : 0 ≤ e := by dsimp [e]; linarith
  let K := A*((2:ℝ)^12)^e
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨2*K,by positivity,?_⟩
  intro t κ hκ hs D rows hD hreg hr
  let W := twistAt (freyCurve t) κ
  let Q := curveAlgorithmicConductor W
  let Qbound := K*(Q:ℝ)^e*D^(1+ν)
  let value (d : ℕ) := ‖F.bsdInvariants.lFunction (twistAt W (d:ℤ)) 1‖
  let t₀ (d : ℕ) := jacobiSym (-1) d * (d:ℤ)
  have oddRow (d : ℕ) (hd : d ∈ rows) : Odd d :=
    Nat.coprime_two_right.mp (Nat.coprime_mul_iff_right.mp (hr d hd).2.1).1
  have block (σ : ℤ) (s : Finset ℕ) (sub : s ⊆ rows)
      (hσ : ∀ d ∈ s, jacobiSym (-1) d = σ) : ∑ d ∈ s, value d ≤ Qbound := by
    rcases s.eq_empty_or_nonempty with rfl|hne
    · simp only [sum_empty]
      dsimp [Qbound]
      positivity
    let V := twistAt (freyCurve t) (κ*σ)
    have swap (d : ℕ) (hd : d ∈ s) :
        twistAt V (t₀ d) = twistAt W (d:ℤ) ∧ curveAlgorithmicConductor V ∣ 2^12*Q := by
      have hh := freyDyadicTwistSign t hκ (oddRow d (sub hd))
      exact ⟨by simpa only [V,W,t₀,hσ d hd] using hh.1,
        by simpa only [V,W,Q,hσ d hd] using hh.2.1⟩
    obtain ⟨d,hd⟩ := hne
    have hQ : curveAlgorithmicConductor V ≤ 2^12*Q :=
      Nat.le_of_dvd (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero W)))
        (swap d hd).2
    have hp : (curveAlgorithmicConductor V:ℝ)^e ≤ ((2:ℝ)^12*(Q:ℝ))^e :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hQ) he
    rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _)] at hp
    have h := hm V D s t₀ hD (by simpa only [V,hσ d hd] using hreg d (sub hd)) (fun n hn => ⟨oddRow n (sub hn),(hr n (sub hn)).1,
        (hr n (sub hn)).2.2⟩) (fun n hn => by
      have ht := dyadicTwistSign_spec (oddRow n (sub hn))
      have hc := freyDyadicTwistSign_coprime t hκ hs (hr n (sub hn)).2.1
      exact ⟨ht.2.2.1,ht.2.1,by
        simpa only [V,hσ n hn] using (Nat.coprime_mul_iff_right.mp hc).2⟩)
    calc
      _ = _ := sum_congr rfl (fun n hn => congrArg
        (fun E => ‖F.bsdInvariants.lFunction E 1‖) (swap n hn).1.symm)
      _ ≤ _ := h
      _ ≤ A*(((2:ℝ)^12)^e*(Q:ℝ)^e)*D^(1+ν) := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hA.le) (by positivity)
      _ = Qbound := by dsimp only [Qbound,K]; ring
  let pos (d : ℕ) := jacobiSym (-1) d = 1
  have hp := block 1 (rows.filter pos) (filter_subset ..) (fun _ h => (mem_filter.mp h).2)
  have hn := block (-1) (rows.filter fun d => ¬pos d) (filter_subset ..) (fun d h =>
    (dyadicTwistSign_spec (oddRow d (mem_filter.mp h).1)).1.resolve_left (mem_filter.mp h).2)
  change ∑ d ∈ rows, value d ≤ 2*K*(Q:ℝ)^e*D^(1+ν)
  rw [← sum_filter_add_sum_filter_not rows pos value]
  calc
    _ ≤ Qbound+Qbound := add_le_add hp hn
    _ = _ := by dsimp only [Qbound]; ring

/-- Equation (4.4) for every squarefree auxiliary twist supported on 2N.
The same constant applies to all Frey triples and all subsets of the dyadic block. -/
theorem frey_auxiliary_dyadic_moment (F : TateLevelFrickeForms)
    (HB : HeathBrownQuadraticLargeSieve) {ν : ℝ} (hν : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : AbcTriple) (κ : ℤ), SquarefreeTwist κ →
      κ.natAbs ∣ 2 * curveAlgorithmicConductor (freyCurve t) →
      ∀ (D : ℝ) (rows : Finset ℕ), 1 ≤ D →
      (∀ d ∈ rows, Squarefree d ∧ d.Coprime (2*curveAlgorithmicConductor (freyCurve t)) ∧
        D ≤ d ∧ (d:ℝ) < 2*D) →
      ∑ d ∈ rows, ‖F.bsdInvariants.lFunction (twistAt (twistAt (freyCurve t) κ) (d:ℤ)) 1‖ ≤
        C*(curveAlgorithmicConductor (twistAt (freyCurve t) κ):ℝ)^(1/4+ν)*D^(1+ν) := by
  obtain ⟨K,hK,h⟩ := frey_auxiliary_dyadic_moment_on F (quadraticLargeSieveOn_univ HB) hν
  exact ⟨K,hK,fun t κ hκ hs D rows hD => h t κ hκ hs D rows hD (fun _ _ _ _ => trivial)⟩

/-- Equation (4.4) for D ≤ √Q, using the proved primitive-character
sieve. The comparison of the two sign conductors is absorbed by enlarging
the smoothing cutoff by an absolute factor. -/
theorem frey_auxiliary_dyadic_moment_of_le_sqrt (F : TateLevelFrickeForms)
    {ν : ℝ} (hν : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : AbcTriple) (κ : ℤ), SquarefreeTwist κ →
      κ.natAbs ∣ 2 * curveAlgorithmicConductor (freyCurve t) →
      ∀ (D : ℝ) (rows : Finset ℕ), 1 ≤ D →
      D ≤ Real.sqrt (curveAlgorithmicConductor (twistAt (freyCurve t) κ)) →
      (∀ d ∈ rows, Squarefree d ∧ d.Coprime (2*curveAlgorithmicConductor (freyCurve t)) ∧
        D ≤ d ∧ (d:ℝ) < 2*D) →
      ∑ d ∈ rows, ‖F.bsdInvariants.lFunction (twistAt (twistAt (freyCurve t) κ) (d:ℤ)) 1‖ ≤
        C*(curveAlgorithmicConductor (twistAt (freyCurve t) κ):ℝ)^(1/4+ν)*D^(1+ν) := by
  let a : ℝ := 2^12
  have ha : 1 ≤ a := by norm_num [a]
  obtain ⟨K,hK,h⟩ := frey_auxiliary_dyadic_moment_on F (largeSieveOn_scaled_columns ha) hν
  refine ⟨K,hK,?_⟩
  intro t κ hκ hs D rows hD hDQ hr
  apply h t κ hκ hs D rows hD _ hr
  intro d hd x hx
  let W := twistAt (freyCurve t) κ
  let V := twistAt (freyCurve t) (κ*jacobiSym (-1) d)
  have ho := Nat.coprime_two_right.mp (Nat.coprime_mul_iff_right.mp (hr d hd).2.1).1
  have hdvd := (freyDyadicTwistSign t hκ ho).2.2
  have hn : curveAlgorithmicConductor W ≤ 2^12*curveAlgorithmicConductor V :=
    Nat.le_of_dvd (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero V))) hdvd
  have hn' : (curveAlgorithmicConductor W:ℝ) ≤ a*(curveAlgorithmicConductor V:ℝ) := by
    dsimp only [a]
    exact_mod_cast hn
  have hroot : Real.sqrt (curveAlgorithmicConductor W) ≤ a*Real.sqrt (curveAlgorithmicConductor V) := by
    apply (Real.sqrt_le_sqrt hn').trans
    rw [Real.sqrt_mul (by positivity : 0 ≤ a)]
    exact mul_le_mul_of_nonneg_right (by norm_num [a] : Real.sqrt a ≤ a) (Real.sqrt_nonneg _)
  have h := mul_le_mul_of_nonneg_left (hDQ.trans hroot) (by linarith : 0 ≤ D)
  calc
    D^2 ≤ a*(D*Real.sqrt (curveAlgorithmicConductor V)) := by linarith only [h, mul_left_comm D a (Real.sqrt (curveAlgorithmicConductor V)),sq D]
    _ ≤ a*x := mul_le_mul_of_nonneg_left hx (zero_le_one.trans ha)

/-- The character-indexed form of (4.4), with Q the conductor of the
curve twisted by the auxiliary character in the original equation. -/
theorem frey_character_dyadic_moment (F : TateLevelFrickeForms)
    (HB : HeathBrownQuadraticLargeSieve) {ν : ℝ} (hν : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : AbcTriple)
      (ξ : DirichletCharacter ℂ (residueClassModulus F.bsdInvariants (freyCurve t))),
      let W := twistAt (freyCurve t) (characterTwistParameter ξ)
      ∀ (D : ℝ) (rows : Finset ℕ), 1 ≤ D →
      (∀ d ∈ rows, Squarefree d ∧ d.Coprime (2*curveAlgorithmicConductor (freyCurve t)) ∧
        D ≤ d ∧ (d:ℝ) < 2*D) →
      ∑ d ∈ rows, ‖F.bsdInvariants.lFunction (twistAt W (d:ℤ)) 1‖ ≤
        C*(curveAlgorithmicConductor W:ℝ)^(1/4+ν)*D^(1+ν) := by
  obtain ⟨C,hC,h⟩ := frey_auxiliary_dyadic_moment F HB hν
  refine ⟨C,hC,fun t ξ => ?_⟩
  have hs : Squarefree (characterTwistParameter ξ).natAbs := by
    rw [characterTwistParameter_natAbs]
    exact squarefree_squarefreePart _
  exact h t _ ⟨Int.natAbs_ne_zero.mp hs.ne_zero,hs⟩
    (characterTwistParameter_abs_dvd_two_conductor (I := F.bsdInvariants) _ ξ)

/-- Character-indexed (4.4) in the range D ≤ √Q, without the general
Heath--Brown inequality. -/
theorem frey_character_dyadic_moment_of_le_sqrt (F : TateLevelFrickeForms)
    {ν : ℝ} (hν : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : AbcTriple)
      (ξ : DirichletCharacter ℂ (residueClassModulus F.bsdInvariants (freyCurve t))),
      let W := twistAt (freyCurve t) (characterTwistParameter ξ)
      ∀ (D : ℝ) (rows : Finset ℕ), 1 ≤ D → D ≤ Real.sqrt (curveAlgorithmicConductor W) →
      (∀ d ∈ rows, Squarefree d ∧ d.Coprime (2*curveAlgorithmicConductor (freyCurve t)) ∧
        D ≤ d ∧ (d:ℝ) < 2*D) →
      ∑ d ∈ rows, ‖F.bsdInvariants.lFunction (twistAt W (d:ℤ)) 1‖ ≤
        C*(curveAlgorithmicConductor W:ℝ)^(1/4+ν)*D^(1+ν) := by
  obtain ⟨C,hC,h⟩ := frey_auxiliary_dyadic_moment_of_le_sqrt F hν
  refine ⟨C,hC,fun t ξ => ?_⟩
  have hs : Squarefree (characterTwistParameter ξ).natAbs := by
    rw [characterTwistParameter_natAbs]
    exact squarefree_squarefreePart _
  exact h t _ ⟨Int.natAbs_ne_zero.mp hs.ne_zero,hs⟩
    (characterTwistParameter_abs_dvd_two_conductor (I := F.bsdInvariants) _ ξ)

end
end AbcLFunctions
