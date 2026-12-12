import AbcLFunctions.SmallAdjointTwistSupport
import AbcLFunctions.TameStarConductor

/-! A uniformizer twist restores good reduction for a curve of type I₀* at an odd place. -/

namespace AbcLFunctions
open WeierstrassCurve IsLocalRing IsDiscreteValuationRing
noncomputable section

private theorem good_uniformizer_twist_of_terminal
    {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve R) {π : R} (hp : Irreducible π) (ht : W.IsTateTerminal π (.IStar 0))
    (two : Rˣ) (h₂ : (two:R) = 2) :
    ((completedSquareTwist (W.baseChange K) (algebraMap R K π)).minimal R).HasGoodReduction R := by
  obtain ⟨⟨x₁,h₁⟩,⟨x₂,hx₂⟩,⟨x₃,h₃⟩,⟨x₄,h₄⟩,⟨x₆,h₆⟩,hdisc⟩ := isTateTerminal_IStar_zero.mp ht
  let j : R := ↑two⁻¹
  let G : WeierstrassCurve R := ⟨0, x₂+π*x₁^2*j^2, 0, x₄+π*x₁*x₃*j, x₆+π*x₃^2*j^2⟩
  let f := Cubic.mk 1 x₂ x₄ x₆
  have hπ₀ : residue R π = 0 := by
    rw [residue_eq_zero_iff,hp.maximalIdeal_eq,Ideal.mem_span_singleton]
  have hf : residue R f.discr ≠ 0 := by
    rw [ne_eq,residue_eq_zero_iff,hp.maximalIdeal_eq,Ideal.mem_span_singleton]
    rintro ⟨a,ha⟩
    apply hdisc
    refine ⟨a,?_⟩
    calc
      _ = π^6*f.discr := by simp only [f,Cubic.discr,hx₂,h₄,h₆]; ring
      _ = _ := by rw [ha]; ring
  have h₂r : (2 : ResidueField R) ≠ 0 := by
    simpa only [h₂,map_ofNat] using (two.isUnit.map (residue R)).ne_zero
  have h16 : (16:ResidueField R) ≠ 0 := by
    rw [show (16:ResidueField R) = 2^4 by norm_num]
    exact pow_ne_zero _ h₂r
  have hg : IsUnit G.Δ := by
    apply (residue_ne_zero_iff_isUnit _).mp
    have he : residue R G.Δ = 16*residue R f.discr := by
      simp [G,f,Δ,b₂,b₄,b₆,b₈,Cubic.discr,hπ₀,map_ofNat]
      ring
    rw [he]
    exact mul_ne_zero h16 hf
  let q := algebraMap R K π
  have hq : q ≠ 0 := by simpa only [q,map_zero] using (IsFractionRing.injective R K).ne hp.ne_zero
  let C : VariableChange K := ⟨Units.mk0 q hq,0,0,0⟩
  have htwoK := two_ne_zero_of_unit R (algebraMap R K) h₂
  have hj : algebraMap R K j = (2:K)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_ofNat (algebraMap R K) (n:=2), ← h₂, ← map_mul]
    simp [j]
  have hc : C • completedSquareTwist (W.baseChange K) q = G.baseChange K := by
    have hq' : algebraMap R K π ≠ 0 := hq
    have hfour : (4:K) ≠ 0 := by rw [show (4:K) = 2^2 by ring]; exact pow_ne_zero _ htwoK
    ext <;> simp [C,G,completedSquareTwist,baseChange,variableChange_a₁,variableChange_a₂,
      variableChange_a₃,variableChange_a₄,variableChange_a₆,b₂,b₄,b₆,h₁,hx₂,h₃,h₄,h₆,hj,
      Units.val_inv_eq_inv_val,q] <;>
      field_simp [htwoK,hfour,hq'] <;> ring
  have hgood : (G.baseChange K).HasGoodReduction R := by
    rw [hasGoodReduction_iff_isUnit_integralModel_Δ,integralModel_baseChange_self]
    exact hg
  exact (hasGoodReduction_minimal_smul_iff R C _).mp (hc ▸ hgood.hasGoodReduction_minimal)

/-- An odd-residue-characteristic I₀* curve has good reduction after a
uniformizer twist. The terminal cubic gives an integral equation with unit discriminant. -/
theorem good_uniformizer_twist_of_IStar_zero
    {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [PerfectField (ResidueField R)]
    (W : WeierstrassCurve K) [W.IsElliptic] {π : R} (hπ : Irreducible π)
    (two : Rˣ) (h₂ : (two:R) = 2) (hs : W.reductionSymbol R = .IStar 0) :
    ((completedSquareTwist W (algebraMap R K π)).minimal R).HasGoodReduction R := by
  obtain ⟨V,D,ϖ,_,hD,hϖ,ht⟩ := W.exists_isTateTerminal_reductionSymbol R
  rw [hs] at ht
  have hterminal := (isTateTerminal_iff_of_associated (associated_of_irreducible R hϖ hπ)).mp ht
  have h := good_uniformizer_twist_of_terminal (K := K) V hπ hterminal two h₂
  rw [← hD,completedSquareTwist_change _ _ _ (two_ne_zero_of_unit R (algebraMap R K) h₂),
    hasGoodReduction_minimal_smul_iff] at h
  exact h

/-- Twisting a good curve by a uniformizer gives type I₀*. The argument
uses Tate's terminal cubic and the discriminant of its integral twist. -/
theorem uniformizer_twist_IStar_zero_of_good
    {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [PerfectField (ResidueField R)]
    (W : WeierstrassCurve K) {π : R} (hπ : Irreducible π)
    (two : Rˣ) (h₂ : (two:R) = 2) (hg : (W.minimal R).HasGoodReduction R)
    [(completedSquareTwist W (algebraMap R K π)).IsElliptic] :
    (completedSquareTwist W (algebraMap R K π)).reductionSymbol R = .IStar 0 := by
  let M := W.minimal R
  let V := M.integralModel R
  let T := integralCompletedSquareTwist V two π
  let q := algebraMap R K π
  have ht : T.baseChange K = completedSquareTwist M q := by
    dsimp only [T,V,baseChange]
    rw [integralCompletedSquareTwist_map _ _ h₂]
    change completedSquareTwist ((M.integralModel R).baseChange K) q = _
    rw [baseChange_integralModel_eq]
  have htwoK := two_ne_zero_of_unit R (algebraMap R K) h₂
  have hΔ : T.Δ = π^6*V.Δ := by
    apply IsFractionRing.injective R K
    rw [map_mul,map_pow,← map_Δ, ← map_Δ]
    change (T.baseChange K).Δ = q^6*(V.baseChange K).Δ
    rw [ht, completedSquareTwist_discriminant _ _ htwoK]
    dsimp only [V]
    rw [baseChange_integralModel_eq]
  have hVunit := (hasGoodReduction_iff_isUnit_integralModel_Δ R M).mp hg
  have hn : ¬π^7 ∣ T.Δ := by
    rw [hΔ,show (7:ℕ) = 6+1 by decide,pow_succ]
    exact fun h => hπ.not_dvd_isUnit hVunit ((mul_dvd_mul_iff_left (pow_ne_zero 6 hπ.ne_zero)).mp h)
  have hterm : T.IsTateTerminal π (.IStar 0) := by
    refine isTateTerminal_IStar_zero.mpr ⟨dvd_zero _,dvd_mul_right _ _,dvd_zero _,
      dvd_mul_right _ _,dvd_mul_right _ _,fun h => hn ?_⟩
    have he : T.Δ = 16*(Cubic.mk 1 T.a₂ T.a₄ T.a₆).discr := by
      simp only [T,integralCompletedSquareTwist,Δ,b₂,b₄,b₆,b₈,Cubic.discr]
      ring
    rw [he]
    exact dvd_mul_of_dvd_right h _
  let _ := hterm.isMinimal_baseChange (K := K) hπ
  let D := (W.exists_isMinimal R).choose
  apply reductionSymbol_eq_of_isTateTerminal (⟨D.u,q*D.r,0,0⟩ : VariableChange K) _ hπ hterm
  rw [ht]
  exact (completedSquareTwist_change W q D htwoK).symm

/-- At odd residue characteristic the geometric input has an exact Tate
criterion: a uniformizer twist has good reduction if and only if the
original curve has Kodaira symbol I₀*. -/
theorem good_uniformizer_twist_iff_IStar_zero
    {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [PerfectField (ResidueField R)]
    (W : WeierstrassCurve K) [W.IsElliptic] {π : R} (hπ : Irreducible π)
    (two : Rˣ) (h₂ : (two:R) = 2) :
    ((completedSquareTwist W (algebraMap R K π)).minimal R).HasGoodReduction R ↔
      W.reductionSymbol R = .IStar 0 := by
  refine ⟨fun hg => ?_,good_uniformizer_twist_of_IStar_zero W hπ two h₂⟩
  let q := algebraMap R K π
  have hq : q ≠ 0 := by simpa only [q,map_zero] using (IsFractionRing.injective R K).ne hπ.ne_zero
  have h₂K := two_ne_zero_of_unit R (algebraMap R K) h₂
  let X := completedSquareTwist W q
  let Y := completedSquareTwist X q
  have twistEll (V : WeierstrassCurve K) [V.IsElliptic] : (completedSquareTwist V q).IsElliptic := by
    constructor
    rw [completedSquareTwist_discriminant _ _ h₂K]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hq) (IsElliptic.isUnit (W := V)).ne_zero)
  let _ : X.IsElliptic := twistEll W
  let _ : Y.IsElliptic := twistEll X
  have ht := uniformizer_twist_IStar_zero_of_good X hπ two h₂ hg
  let D : VariableChange K := ⟨Units.mk0 q hq,0,0,0⟩
  have hsq : D • Y = completedSquareTwist W 1 := by
    dsimp only [Y,X]
    rw [completedSquareTwist_twice _ _ _ h₂K]
    ext <;> simp [D,completedSquareTwist,variableChange_def] <;> field_simp [hq]
  let D₀ : VariableChange K := ⟨1,0,-(W.a₁/2),-(W.a₃/2)⟩
  have hrel : D • Y = D₀ • W := hsq.trans (completedSquareTwist_one _ h₂K)
  calc
    W.reductionSymbol R = (D₀ • W).reductionSymbol R := (reductionSymbol_smul D₀ W).symm
    _ = (D • Y).reductionSymbol R := by congr 1; exact hrel.symm
    _ = Y.reductionSymbol R := reductionSymbol_smul D Y
    _ = _ := ht

/-- The Kodaira symbol at the localization where the curve's algorithmic conductor is computed. -/
def rationalKodairaSymbol (E : RationalCurve) (p : Nat.Primes) : TauCeti.ReductionSymbol := by
  letI : E.val.IsElliptic := E.property
  exact E.val.reductionSymbol (Localization.AtPrime (integerPrimePlace p p.property).asIdeal)

/-- Good reduction for the actual prime twist is exactly type I₀* of the rational curve. -/
theorem primeTwist_goodAt_iff_IStar_zero (E : RationalCurve) (v : RationalEulerPlace)
    (hodd : rationalPlacePrime v ≠ 2) :
    rationalPlaceGoodAt (twistAt E (rationalPlacePrime v : ℤ)) v ↔
    rationalKodairaSymbol E ⟨rationalPlacePrime v,rationalPlacePrime_prime v⟩ = .IStar 0 := by
  let p := rationalPlacePrime v
  have hp := rationalPlacePrime_prime v
  let I := (integerPrimePlace p hp).asIdeal
  let R := Localization.AtPrime I
  let _ : E.val.IsElliptic := E.property
  have hπ : Irreducible (p:R) := by
    simpa only [map_natCast] using (integerPrimePlace p hp).irreducible_algebraMap_localizationAtPrime_of_prime
      (Nat.prime_iff_prime_int.mp hp) (Ideal.mem_span_singleton_self _)
  have hu : IsUnit (2:R) := by
    have h : IsUnit (algebraMap ℤ R (2:ℤ)) := by
      apply (IsLocalization.AtPrime.isUnit_to_map_iff R I _).mpr
      change (2:ℤ) ∉ Ideal.span {(p:ℤ)}
      rw [Ideal.mem_span_singleton]
      exact fun hd => hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by exact_mod_cast hd))
    simpa only [map_ofNat] using h
  have hn : (p:ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  let X := twistAt E (p:ℤ)
  let _ : X.val.IsElliptic := X.property
  have he : X.val = completedSquareTwist E.val (algebraMap R ℚ (p:R)) := by
    dsimp only [X]
    rw [twistAt_of_ne_zero _ hn,map_natCast]
    change twistModel E.val ((p:ℤ):ℚ) = _
    rw [Int.cast_natCast]
    rfl
  have hgood : rationalPlaceGoodAt X v ↔ (X.val.minimal R).HasGoodReduction R := by
    rw [rationalPlaceGoodAt_iff_not_dvd_curveAlgorithmicConductor,← algorithmicOggExponent_eq_zero_iff]
    change (¬p ∣ curveAlgorithmicConductor X) ↔ curveOggExponent X p hp = 0
    rw [←curveAlgorithmicConductor_factorization X hp,Nat.factorization_eq_zero_iff]
    simp [p,hp,curveAlgorithmicConductor_ne_zero]
  change rationalPlaceGoodAt X v ↔ _
  rw [hgood,he]
  exact good_uniformizer_twist_iff_IStar_zero E.val hπ hu.unit hu.unit_spec

/-- On the small-conductor branch it suffices to identify the actual Kodaira
type at each bad prime where the adjoint Artin exponent is zero. -/
theorem TateLevelFrickeForms.residue_lower_small_adjoint_of_IStar_zero
    (F : TateLevelFrickeForms) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (E : RationalCurve) (A : CurveArtinConductors E), A.conductor < 142 →
      (∀ p : Nat.Primes, 142 < p.val → p.val ∣ curveAlgorithmicConductor E →
        (A.localAction p).adjointExponent = 0 → rationalKodairaSymbol E p = .IStar 0) →
      c * (curveAlgorithmicConductor E : ℝ)^(-δ) ≤ F.incompleteAdjointResidue E := by
  obtain ⟨c,hc,h⟩ := F.residue_lower_small_adjoint_of_local_twist_reduction hδ
  refine ⟨c,hc, fun E A hsmall htype => h E A hsmall (fun v hlarge hbad hz => ?_)⟩
  exact (primeTwist_goodAt_iff_IStar_zero E v (by omega)).mpr (htype _ hlarge hbad hz)

end
end AbcLFunctions
