import AbcLFunctions.CoprimeTwistFull
import AbcLFunctions.FreyReflectionConductor

namespace AbcLFunctions
open DirichletSide
noncomputable section

/-- An auxiliary twist supported on 2N has no new bad prime outside 2N,
for an arbitrary rational elliptic curve. -/
theorem auxiliary_twist_prime_support (F : TateLevelFrickeForms) (E : RationalCurve) {κ : ℤ}
    (hκ : SquarefreeTwist κ) (hs : κ.natAbs ∣ 2*curveAlgorithmicConductor E)
    {p : ℕ} (hp : p.Prime) (hpW : p ∣ curveAlgorithmicConductor (twistAt E κ)) :
    p ∣ 2*curveAlgorithmicConductor E := by
  by_contra hn
  obtain ⟨v,hv⟩ := rationalPlacePrime_cover p hp
  have ho : rationalPlacePrime v ≠ 2 := by
    rw [hv]
    exact fun he => hn ((dvd_of_eq he).trans (dvd_mul_right 2 _))
  have hg := rationalPlaceGoodAt_of_algorithmicConductor_dvd E (F.conductor_dvd_twice E) v
    (by rw [hv]; exact hp.coprime_iff_not_dvd.mpr hn)
  have h := curveOggExponent_twistAt_at_good_odd E hκ.1 hκ.2 v ho hg
  rw [← curveAlgorithmicConductor_factorization _ (rationalPlacePrime_prime v),hv,
    Nat.factorization_eq_zero_of_not_dvd (fun h => hn (h.trans hs)),mul_zero] at h
  exact (hp.factorization_pos_of_dvd (curveAlgorithmicConductor_ne_zero _) hpW).ne' h

/-- Removing a coprime squarefree twist from the conductor costs exactly d²;
the sign needed at 2 is absorbed into the auxiliary parameter. -/
theorem auxiliary_twist_conductor_eq_signed (F : TateLevelFrickeForms) (E : RationalCurve)
    {κ : ℤ} (hκ : SquarefreeTwist κ) (hs : κ.natAbs ∣ 2*curveAlgorithmicConductor E)
    (i : {j : ℤ × ℕ // SeriesIndex (curveAlgorithmicConductor E) j}) :
    ∃ u : ℤˣ, curveAlgorithmicConductor (twistAt E (κ*i.val.1)) =
      curveAlgorithmicConductor (twistAt E (κ*(u:ℤ))) * i.val.1.natAbs^2 := by
  let C := ellipticColumnSector (I := F.bsdInvariants) E i
  let δ := modFourSquareClassChar (four_dvd_residueClassModulus F.bsdInvariants E) C.2
  let D := (δ:ℤ)*(i.val.1.natAbs:ℤ)
  let u := signedUnit C.1*δ
  let W := twistAt E (κ*(u:ℤ))
  have h := normalizedSectorDiscriminant (I := F.bsdInvariants) E i
  change D%4=1 ∧ D.natAbs=i.val.1.natAbs ∧ _ ∧ (u:ℤ)*D=i.val.1 at h
  have hu : (u:ℤ).natAbs = 1 := by rcases Int.units_eq_one_or u with hu | hu <;> rw [hu] <;> decide
  have hκu : (κ*(u:ℤ)).natAbs = κ.natAbs := by rw [Int.natAbs_mul,hu,mul_one]
  have hku : SquarefreeTwist (κ*(u:ℤ)) := ⟨mul_ne_zero hκ.1 u.ne_zero,hκu ▸ hκ.2⟩
  have hd : D ≠ 0 := fun he => by have := h.1; simp [he] at this
  have hc : D.natAbs.Coprime (2*curveAlgorithmicConductor W) := by
    apply Nat.coprime_of_dvd
    intro p hp hpD hpW
    have ha := hp.coprime_iff_not_dvd.mp (i.property.1.2.2.coprime_dvd_left (h.2.1 ▸ hpD))
    apply ha
    rcases hp.dvd_mul.mp hpW with htwo | hw
    · exact htwo.trans (dvd_mul_right 2 _)
    · exact auxiliary_twist_prime_support F E hku (hκu ▸ hs) hp hw
  have hc' := (coprime_twist_conductor_and_eigenvalue F W h.1 (h.2.1 ▸ i.property.1.2.1) hc).1
  have he : twistAt W D = twistAt E (κ*i.val.1) := by
    rw [show W = _ from rfl,twistAt_twistAt_eq_product E hku.1 hd,mul_assoc,h.2.2.2]
  exact ⟨u,by simpa only [he,h.2.1] using hc'⟩

/-- The normalized level in each actual reflection entry is the conductor of
one of two auxiliary twists, including for curves with arbitrary reduction. -/
theorem paper_reflection_conductor_eq_signed_auxiliary (F : TateLevelFrickeForms)
    (E : RationalCurve) (ξ : ProjectionChar (CurveResidueClasses F.bsdInvariants E))
    (C : CurveResidueClasses F.bsdInvariants E) :
    let κ := characterTwistParameter (squareClassDirichletCharacter ξ)
    ∃ u : ℤˣ, (F.paperReflectionClasses E).conductor ξ C =
      curveAlgorithmicConductor (twistAt E (κ*(u:ℤ))) := by
  let χ := squareClassDirichletCharacter ξ
  let κ := characterTwistParameter χ
  let j := sectorRepresentative (I := F.bsdInvariants) E (true,C)
  have hk : Squarefree κ.natAbs := by
    change Squarefree (characterTwistParameter χ).natAbs
    rw [characterTwistParameter_natAbs]
    exact squarefree_squarefreePart _
  obtain ⟨u,hu⟩ := auxiliary_twist_conductor_eq_signed F E ⟨Int.natAbs_ne_zero.mp hk.ne_zero,hk⟩
    (characterTwistParameter_abs_dvd_two_conductor (I := F.bsdInvariants) E χ) j
  have hv := paperReflectionClasses_conductor_mul_rep F E ξ C
  refine ⟨u, Nat.eq_of_mul_eq_mul_right ?_ (hv.symm.trans hu)⟩
  exact pow_pos (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr j.property.1.1)) 2

/-- The local upper bounds for the algorithmic conductor of auxiliary twists.
Only primes already dividing 2N are needed. -/
def AuxiliaryTwistOggBounds (E : RationalCurve) : Prop :=
  ∀ κ : ℤ, SquarefreeTwist κ → κ.natAbs ∣ 2*curveAlgorithmicConductor E →
    ∀ p : ℕ, p.Prime → p ∣ 2*curveAlgorithmicConductor E →
    (curveAlgorithmicConductor (twistAt E κ)).factorization p ≤
      if p = 2 then 8 else if p = 3 then 5 else 2

/-- The local bounds give the quadratic level bound used on both sides of the strip. -/
theorem auxiliary_twist_conductor_dvd_of_ogg_bounds (F : TateLevelFrickeForms) (E : RationalCurve)
    (h : AuxiliaryTwistOggBounds E) {κ : ℤ} (hκ : SquarefreeTwist κ)
    (hs : κ.natAbs ∣ 2*curveAlgorithmicConductor E) :
    curveAlgorithmicConductor (twistAt E κ) ∣ (2^8*3^5)*curveAlgorithmicConductor E^2 := by
  let N := curveAlgorithmicConductor E
  let Q := curveAlgorithmicConductor (twistAt E κ)
  have hn : N ≠ 0 := curveAlgorithmicConductor_ne_zero E
  have hq : Q ≠ 0 := curveAlgorithmicConductor_ne_zero _
  apply (Nat.factorization_prime_le_iff_dvd hq (mul_ne_zero (by decide) (pow_ne_zero _ hn))).mp
  intro p hp
  by_cases hpQ : p ∣ Q
  · have hpN := auxiliary_twist_prime_support F E hκ hs hp hpQ
    have hcap := h κ hκ hs p hp hpN
    change Q.factorization p ≤ _ at hcap
    rw [Nat.factorization_mul (by decide : (2^8*3^5:ℕ)≠0) (pow_ne_zero _ hn),
      Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    by_cases h₂ : p=2
    · subst p
      rw [ite_eq_left rfl] at hcap
      rw [Nat.factorization_mul (by decide) (by decide),Finsupp.add_apply,
        Nat.factorization_pow_self Nat.prime_two] 
      omega
    by_cases h₃ : p=3
    · subst p
      rw [ite_eq_right h₂,ite_eq_left rfl] at hcap
      rw [Nat.factorization_mul (by decide) (by decide),Finsupp.add_apply,
        Nat.factorization_pow_self Nat.prime_three] 
      omega
    · have hpN' : p ∣ N := (hp.dvd_mul.mp hpN).resolve_left
        (fun hh => h₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh))
      have hf := hp.factorization_pos_of_dvd hn hpN'
      rw [ite_eq_right h₂,ite_eq_right h₃] at hcap
      omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hpQ]
    exact Nat.zero_le _

/-- For the general-curve right boundary it suffices to verify the local caps
on the auxiliary twists supported at bad primes. -/
theorem general_character_twist_conductor_dvd (F : TateLevelFrickeForms)
    (E : RationalCurve) (h : AuxiliaryTwistOggBounds E)
    (ξ : DirichletCharacter ℂ (residueClassModulus F.bsdInvariants E))
    (d : ℕ) (hd : Squarefree d) (hc : d.Coprime (2*curveAlgorithmicConductor E)) :
    curveAlgorithmicConductor (twistAt E (characterTwistParameter ξ*(d:ℤ))) ∣
      ((2^8*3^5)*curveAlgorithmicConductor E^2)*d^2 := by
  let κ := characterTwistParameter ξ
  have hs : Squarefree κ.natAbs := by
    rw [show κ.natAbs = _ from characterTwistParameter_natAbs ξ]
    exact squarefree_squarefreePart _
  have hk : SquarefreeTwist κ := ⟨Int.natAbs_ne_zero.mp hs.ne_zero, hs⟩
  have hsup := characterTwistParameter_abs_dvd_two_conductor (I := F.bsdInvariants) E ξ
  let i : {j : ℤ × ℕ // SeriesIndex (curveAlgorithmicConductor E) j} :=
    ⟨((d:ℤ),1),⟨⟨Int.natCast_ne_zero.mpr hd.ne_zero,by simpa,by simpa⟩,Nat.one_pos, Nat.coprime_one_left _⟩⟩
  obtain ⟨u,he⟩ := auxiliary_twist_conductor_eq_signed F E hk hsup i
  have hu : (u:ℤ).natAbs = 1 := by rcases Int.units_eq_one_or u with hu | hu <;> rw [hu] <;> decide
  have ha : (κ*(u:ℤ)).natAbs = κ.natAbs := by rw [Int.natAbs_mul,hu,mul_one]
  have hb := auxiliary_twist_conductor_dvd_of_ogg_bounds F E h
    (κ := κ*(u:ℤ)) ⟨mul_ne_zero hk.1 u.ne_zero,ha ▸ hk.2⟩ (ha ▸ hsup)
  change curveAlgorithmicConductor (twistAt E (κ*(d:ℤ))) = _ * (d:ℤ).natAbs^2 at he
  rw [Int.natAbs_natCast] at he
  rw [show characterTwistParameter ξ = κ from rfl,he]
  exact mul_dvd_mul_right hb _

theorem general_reflection_level_dvd (F : TateLevelFrickeForms) (E : RationalCurve)
    (h : AuxiliaryTwistOggBounds E) (ξ : ProjectionChar (CurveResidueClasses F.bsdInvariants E))
    (C : CurveResidueClasses F.bsdInvariants E) :
    (F.paperReflectionClasses E).conductor ξ C ∣ (2^8*3^5)*curveAlgorithmicConductor E^2 := by
  obtain ⟨u,he⟩ := paper_reflection_conductor_eq_signed_auxiliary F E ξ C
  let χ := squareClassDirichletCharacter ξ
  let κ := characterTwistParameter χ
  have hs : Squarefree κ.natAbs := by
    rw [show κ.natAbs = _ from characterTwistParameter_natAbs χ]
    exact squarefree_squarefreePart _
  have hu : (u:ℤ).natAbs = 1 := by rcases Int.units_eq_one_or u with hu | hu <;> rw [hu] <;> decide
  have ha : (κ*(u:ℤ)).natAbs = κ.natAbs := by rw [Int.natAbs_mul,hu,mul_one]
  rw [he]
  exact auxiliary_twist_conductor_dvd_of_ogg_bounds F E h (κ := κ*(u:ℤ))
    ⟨mul_ne_zero (Int.natAbs_ne_zero.mp hs.ne_zero) u.ne_zero,ha ▸ hs⟩
    (ha ▸ characterTwistParameter_abs_dvd_two_conductor (I := F.bsdInvariants) E χ)

end
end AbcLFunctions
