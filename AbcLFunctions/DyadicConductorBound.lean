import AbcLFunctions.DyadicTateCertificates
import FreyTateBridge
import Mathlib.Order.SuccPred.ENat
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

namespace WeierstrassCurve
open IsLocalRing IsDiscreteValuationRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

private theorem two_dvd_a₁_of_b₂ {W : WeierstrassCurve R} (hp : Irreducible (2:R))
    (h : (2:R) ∣ W.b₂) : (2:R) ∣ W.a₁ := by
  have hh : (2:R) ∣ W.a₁^2 := by
    rw [b₂] at h
    exact (dvd_add_left (show (2:R) ∣ 4*W.a₂ from ⟨2*W.a₂,by ring⟩)).mp h
  exact hp.prime.dvd_of_dvd_pow hh

private theorem addVal_le_of_terminal_precision {x : R} (hp : Irreducible (2:R)) (k : ℕ)
    (h : ¬ (2:R)^(k+1) ∣ x) : addVal R x ≤ k := by
  have hn : ¬ ((k+1:ℕ):ℕ∞) ≤ addVal R x := by
    simpa only [←hp.addVal_pow,addVal_le_iff_dvd] using h
  exact (ENat.lt_add_one_iff (ENat.natCast_ne_top k)).mp (lt_of_not_ge hn)

private theorem two_delta_II {W : WeierstrassCurve R} (ht : W.IsTateTerminal 2 (.II))
    (hp : Irreducible (2:R)) (par : DyadicParity R) : addVal R W.Δ ≤ 8 := by
  obtain ⟨hb₂,⟨c,hc⟩,⟨d,hd⟩,⟨e,he⟩,hstop⟩ := ht
  obtain ⟨a,ha⟩ := two_dvd_a₁_of_b₂ hp hb₂
  let b := W.a₂
  have hmodel : W = (⟨2*a,b,2*c,2*d,2*e⟩ : WeierstrassCurve R) := by

    ext <;> first | assumption | rfl
  rw [hmodel] at hstop ⊢
  exact addVal_le_of_terminal_precision hp 8 (dyadicCertII hp par a b c d e hstop)

private theorem two_delta_III {W : WeierstrassCurve R} (ht : W.IsTateTerminal 2 (.III))
    (hp : Irreducible (2:R)) (par : DyadicParity R) : addVal R W.Δ ≤ 9 := by
  obtain ⟨hb₂,⟨c,hc⟩,⟨d,hd⟩,⟨e,he⟩,hstop⟩ := ht
  obtain ⟨a,ha⟩ := two_dvd_a₁_of_b₂ hp hb₂
  let b := W.a₂
  have hmodel : W = (⟨2*a,b,2*c,2*d,4*e⟩ : WeierstrassCurve R) := by
    norm_num at hc hd he
    ext <;> first | assumption | rfl
  rw [hmodel] at hstop ⊢
  exact addVal_le_of_terminal_precision hp 9 (dyadicCertIII hp par a b c d e hstop)

private theorem two_delta_IV {W : WeierstrassCurve R} (ht : W.IsTateTerminal 2 (.IV))
    (hp : Irreducible (2:R)) (par : DyadicParity R) : addVal R W.Δ ≤ 10 := by
  obtain ⟨hb₂,⟨c,hc⟩,⟨d,hd⟩,⟨e,he⟩,h₈,hstop⟩ := ht
  obtain ⟨a,ha⟩ := two_dvd_a₁_of_b₂ hp hb₂
  let b := W.a₂
  have hmodel : W = (⟨2*a,b,2*c,2*d,4*e⟩ : WeierstrassCurve R) := by
    norm_num at hc hd he
    ext <;> first | assumption | rfl
  rw [hmodel] at hstop h₈ ⊢
  exact addVal_le_of_terminal_precision hp 10 (dyadicCertIV hp par a b c d e h₈ hstop)

private theorem two_delta_I0Star {W : WeierstrassCurve R} (ht : W.IsTateTerminal 2 (.IStar 0))
    (hp : Irreducible (2:R)) (par : DyadicParity R) : addVal R W.Δ ≤ 12 := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩,⟨e,he⟩,hstop⟩ := ht
  have hmodel : W = (⟨2*a,2*b,4*c,4*d,8*e⟩ : WeierstrassCurve R) := by
    norm_num at hb hc hd he
    ext <;> assumption
  rw [hmodel] at hstop ⊢
  exact addVal_le_of_terminal_precision hp 12 (dyadicCertI0Star hp par a b c d e hstop)

private theorem two_delta_IVStar {W : WeierstrassCurve R} (ht : W.IsTateTerminal 2 (.IVStar))
    (hp : Irreducible (2:R)) (par : DyadicParity R) : addVal R W.Δ ≤ 14 := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩,⟨e,he⟩,hstop⟩ := ht
  have hmodel : W = (⟨2*a,4*b,4*c,8*d,16*e⟩ : WeierstrassCurve R) := by
    norm_num at hb hc hd he
    ext <;> assumption
  rw [hmodel] at hstop ⊢
  exact addVal_le_of_terminal_precision hp 14 (dyadicCertIVStar hp par a b c d e hstop)

private theorem two_delta_IIIStar {W : WeierstrassCurve R} (ht : W.IsTateTerminal 2 (.IIIStar))
    (hp : Irreducible (2:R)) (par : DyadicParity R) : addVal R W.Δ ≤ 15 := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩,⟨e,he⟩,hstop⟩ := ht
  have hmodel : W = (⟨2*a,4*b,8*c,8*d,32*e⟩ : WeierstrassCurve R) := by
    norm_num at hb hc hd he
    ext <;> assumption
  rw [hmodel] at hstop ⊢
  exact addVal_le_of_terminal_precision hp 15 (dyadicCertIIIStar hp par a b c d e hstop)

private theorem two_delta_IIStar {W : WeierstrassCurve R} (ht : W.IsTateTerminal 2 (.IIStar))
    (hp : Irreducible (2:R)) (par : DyadicParity R) : addVal R W.Δ ≤ 16 := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩,⟨e,he⟩,hstop⟩ := ht
  have hmodel : W = (⟨2*a,4*b,8*c,16*d,32*e⟩ : WeierstrassCurve R) := by
    norm_num at hb hc hd he
    ext <;> assumption
  rw [hmodel] at hstop ⊢
  exact addVal_le_of_terminal_precision hp 16 (dyadicCertIIStar hp par a b c d e hstop)


omit [IsDomain R] [IsDiscreteValuationRing R] in
private theorem even_test_residue {e : ℕ} {a b : R}
    (ha : a = 2^e*b) (ht : ¬ (2:R)^(e+1) ∣ a) : ¬ (2:R) ∣ b := by
  intro h
  exact ht (by rw [ha,pow_succ]; exact mul_dvd_mul_left _ h)

private theorem two_delta_IStar {W : WeierstrassCurve R} {n : ℕ} (ht : W.IsTateTerminal 2 (.IStar n))
    (hp : Irreducible (2:R)) (par : DyadicParity R) : addVal R W.Δ ≤ ((n+12:ℕ):ℕ∞) := by
  cases n with
  | zero => exact two_delta_I0Star ht hp par
  | succ n =>
    apply addVal_le_of_terminal_precision hp _
    rcases ht with ⟨k,rfl,hs,hstop⟩ | ⟨k,rfl,hs,hstop⟩
    · obtain ⟨⟨a,ha⟩,⟨b,hb⟩,hb₂,⟨c,hc⟩,⟨d,hd⟩,⟨e,he⟩⟩ := hs
      have hbu : ¬ (2:R)^1 ∣ b := by
        simpa only [pow_one] using even_test_residue (e := 1) (by simpa using hb) hb₂
      have hc' : ¬ (2:R)^1 ∣ c := by
        intro h
        obtain ⟨z,hz⟩ := h
        apply hstop
        refine ⟨2*z^2+2*e,?_⟩
        simp only [b₆,hc,he]
        rw [pow_one] at hz
        rw [hz]
        ring
      have hδ : W.Δ = 2^(2*k+7)*dyadicOddDelta a b c d e (2^k) := by
        simp only [Δ,b₂,b₄,b₆,b₈,ha,hb,hc,hd,he,dyadicOddDelta]
        ring
      rw [hδ,show (2*k+1)+12+1 = (2*k+7)+7 by omega,pow_add,
        mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)]
      exact dyadicCertOddStar hp par a b c d e (2^k) hbu hc'
    · obtain ⟨⟨a,ha⟩,⟨b,hb⟩,hb₂,⟨c,hc⟩,⟨d,hd⟩,⟨e,he⟩⟩ := hs
      have hbu : ¬ (2:R)^1 ∣ b := by
        simpa only [pow_one] using even_test_residue (e := 1) (by simpa using hb) hb₂
      have hd' : ¬ (2:R)^1 ∣ d := by
        intro h
        obtain ⟨z,hz⟩ := h
        apply hstop
        refine ⟨2*z^2-2*b*e,?_⟩
        simp only [discrim,hb,hd,he]
        rw [pow_one] at hz
        rw [hz]
        ring
      have hδ : W.Δ = 2^(2*k+8)*dyadicEvenDelta a b c d e (2^k) := by
        simp only [Δ,b₂,b₄,b₆,b₈,ha,hb,hc,hd,he,dyadicEvenDelta]
        ring
      rw [hδ,show (2*k+2)+12+1 = (2*k+8)+7 by omega,pow_add,
        mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)]
      exact dyadicCertEvenStar hp par a b c d e (2^k) hbu hd'

/-- The algorithmic conductor exponent at a DVR with uniformizer two and
residue field of order two is at most eight. -/
theorem algorithmicOggExponent_le_eight_at_two (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [PerfectField (ResidueField R)] {K : Type*} [Field K]
    [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) [W.IsElliptic]
    (hp : Irreducible (2:R)) (par : DyadicParity R) : W.algorithmicOggExponent R ≤ 8 := by
  obtain ⟨V,D,π,hmin,hD,hπ,ht⟩ := W.exists_isTateTerminal_reductionSymbol R
  have h := (isTateTerminal_iff_of_associated (associated_of_irreducible R hπ hp)).mp ht
  have hv := W.localMinimalDiscriminantValuation_eq_addVal_of_isMinimal_baseChange R D hD
  have he := W.natCast_algorithmicOggExponent (R := R)
  cases hs : W.reductionSymbol R with
  | I n =>
    have hΔ := ((reductionSymbol_eq_I_iff W n).mp hs).2
    rw [hs,hΔ] at he
    cases n with
    | zero => rw [TauCeti.ReductionSymbol.algorithmicOggExponent_I_zero] at he; omega
    | succ n => rw [TauCeti.ReductionSymbol.algorithmicOggExponent_I _ (by omega)] at he; omega
  | _ =>
    rw [hs] at h he
    first
    | have hh := two_delta_II h hp par
    | have hh := two_delta_III h hp par
    | have hh := two_delta_IV h hp par
    | have hh := two_delta_IStar h hp par
    | have hh := two_delta_IVStar h hp par
    | have hh := two_delta_IIIStar h hp par
    | have hh := two_delta_IIStar h hp par
    rw [←hv] at hh
    norm_cast at hh
    simp at he
    omega

end WeierstrassCurve

namespace AbcLFunctions
open WeierstrassCurve IsDedekindDomain IsLocalRing
private abbrev dyadicPlace := (integerPrimePlace 2 Nat.prime_two).asIdeal
private abbrev dyadicRing := Localization.AtPrime dyadicPlace

private theorem dyadic_irreducible : Irreducible (2:dyadicRing) := by
  simpa only [map_intCast,Int.cast_natCast,Nat.cast_ofNat,map_ofNat] using
    (integerPrimePlace 2 Nat.prime_two).irreducible_algebraMap_localizationAtPrime_of_prime
      (Nat.prime_iff_prime_int.mp Nat.prime_two) (Ideal.mem_span_singleton_self _)

private theorem dyadic_parity : DyadicParity dyadicRing := by
  let _ : dyadicPlace.IsMaximal := (integerPrimePlace 2 Nat.prime_two).isMaximal
  let f : ZMod 2 ≃+* ResidueField dyadicRing := (Int.quotientSpanNatEquivZMod 2).symm.trans
    (RingEquiv.ofBijective _ dyadicPlace.bijective_algebraMap_quotient_residueField)
  intro x
  have hz : residue dyadicRing x = 0 ∨ residue dyadicRing x = 1 := by
    let r := f.symm (residue dyadicRing x)
    have binary : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have hh := binary r
    rcases hh with h | h
    · exact Or.inl (by simpa [r] using congrArg f h)
    · exact Or.inr (by simpa [r] using congrArg f h)
  rcases hz with h | h
  · rw [residue_eq_zero_iff,dyadic_irreducible.maximalIdeal_eq,Ideal.mem_span_singleton] at h
    obtain ⟨a,ha⟩ := h
    exact ⟨a,Or.inl ha⟩
  · have hh : residue dyadicRing (x-1) = 0 := by rw [map_sub,map_one,h,sub_self]
    rw [residue_eq_zero_iff,dyadic_irreducible.maximalIdeal_eq,Ideal.mem_span_singleton] at hh
    obtain ⟨a,ha⟩ := hh
    exact ⟨a,Or.inr (by linear_combination ha)⟩

/-- Every rational elliptic curve has conductor exponent at two at most eight. -/
theorem curveAlgorithmicConductor_two_le_eight (E : RationalCurve) :
    (curveAlgorithmicConductor E).factorization 2 ≤ 8 := by
  let _ : E.val.IsElliptic := E.property
  rw [curveAlgorithmicConductor_factorization _ Nat.prime_two]
  exact algorithmicOggExponent_le_eight_at_two dyadicRing E.val dyadic_irreducible dyadic_parity

end AbcLFunctions



