import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Reduction.Curve
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Discriminant

namespace WeierstrassCurve
open IsLocalRing IsDiscreteValuationRing

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {π : R}

private theorem nonzero_residue_of_terminal_test (hπ : Irreducible π) {x a : R} {e : ℕ}
    (hx : x = π^e*a) (ht : ¬ π^(e+1) ∣ x) : residue R a ≠ 0 := by
  intro h
  rw [residue_eq_zero_iff,hπ.maximalIdeal_eq,Ideal.mem_span_singleton] at h
  exact ht (by rw [hx,pow_succ]; exact mul_dvd_mul_left _ h)

/-- At an odd terminal step of type I*, the discriminant has its tame
valuation when the residue characteristic differs from two. -/
theorem IsTateOddStage.addVal_Δ_of_terminal {k : ℕ} {W : WeierstrassCurve R}
    (hW : IsTateOddStage π k W) (hπ : Irreducible π) (h₂ : (2 : ResidueField R) ≠ 0)
    (ht : ¬ π^(2*k+5) ∣ W.b₆) :
    addVal R W.Δ = ((2*k+7 : ℕ) : ℕ∞) := by
  obtain ⟨⟨x₁,h₁⟩,⟨x₂,ha₂⟩,hn₂,⟨x₃,h₃⟩,⟨x₄,h₄⟩,⟨x₆,h₆⟩⟩ := hW
  let T := x₃^2+4*x₆
  have hT : residue R T ≠ 0 := by
    apply nonzero_residue_of_terminal_test hπ (x := W.b₆) (e := 2*k+4)
    · simp only [b₆,h₃,h₆,T]; ring
    · exact ht
  have hx₂ : residue R x₂ ≠ 0 := nonzero_residue_of_terminal_test hπ (e := 1)
    (by simpa using ha₂) hn₂
  let A := π*x₁^2+4*x₂
  let B := x₁*x₃+2*x₄
  let C := x₃^2+4*x₆
  let D := π*x₁^2*x₆+4*x₂*x₆-π*x₁*x₃*x₄+x₂*x₃^2-π*x₄^2
  let d := -A^2*D-8*π^(k+2)*B^3-27*π^(2*k+1)*C^2+9*π^(k+1)*A*B*C
  have hd : W.Δ = π^(2*k+7)*d := by
    simp only [Δ,b₂,b₄,b₆,b₈,h₁,ha₂,h₃,h₄,h₆,d,A,B,C,D]
    ring
  have hzero : residue R π = 0 := by
    rw [residue_eq_zero_iff,hπ.maximalIdeal_eq,Ideal.mem_span_singleton]
  have hlead : residue R d = -((4*residue R x₂)^2*residue R x₂*residue R T) := by
    simp [d,A,B,C,D,T,map_ofNat,hzero,pow_succ]
    ring
  have hfour : (4 : ResidueField R) ≠ 0 := by
    rw [show (4:ResidueField R) = 2^2 by norm_num]
    exact pow_ne_zero _ h₂
  have hunit : addVal R d = 0 := by
    rw [addVal_eq_zero_iff, ← residue_ne_zero_iff_isUnit, hlead]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero hfour hx₂)) hx₂) hT)
  rw [hd,AddValuation.map_mul,hπ.addVal_pow,hunit,add_zero]

/-- At an even terminal step of type I*, the discriminant has its tame
valuation when the residue characteristic differs from two. -/
theorem IsTateEvenStage.addVal_Δ_of_terminal {k : ℕ} {W : WeierstrassCurve R}
    (hW : IsTateEvenStage π k W) (hπ : Irreducible π) (h₂ : (2 : ResidueField R) ≠ 0)
    (ht : ¬ π^(2*k+7) ∣ discrim W.a₂ W.a₄ W.a₆) :
    addVal R W.Δ = ((2*k+8 : ℕ) : ℕ∞) := by
  obtain ⟨⟨x₁,h₁⟩,⟨x₂,ha₂⟩,hn₂,⟨x₃,h₃⟩,⟨x₄,h₄⟩,⟨x₆,h₆⟩⟩ := hW
  let T := x₄^2-4*x₂*x₆
  have hT : residue R T ≠ 0 := by
    apply nonzero_residue_of_terminal_test hπ (x := discrim W.a₂ W.a₄ W.a₆) (e := 2*k+6)
    · simp only [discrim,h₆,ha₂,h₄,T]; ring
    · exact ht
  have hx₂ : residue R x₂ ≠ 0 := nonzero_residue_of_terminal_test hπ (e := 1)
    (by simpa using ha₂) hn₂
  let A := π*x₁^2+4*x₂
  let B := π*x₁*x₃+2*x₄
  let C := π*x₃^2+4*x₆
  let D := π*x₁^2*x₆+4*x₂*x₆-π*x₁*x₃*x₄+π*x₂*x₃^2-x₄^2
  let d := -A^2*D-8*π^(k+1)*B^3-27*π^(2*k+2)*C^2+9*π^(k+1)*A*B*C
  have hd : W.Δ = π^(2*k+8)*d := by
    simp only [Δ,b₂,b₄,b₆,b₈,h₁,ha₂,h₃,h₄,h₆,d,A,B,C,D]
    ring
  have hzero : residue R π = 0 := by
    rw [residue_eq_zero_iff,hπ.maximalIdeal_eq,Ideal.mem_span_singleton]
  have hlead : residue R d = (4*residue R x₂)^2*residue R T := by
    simp [d,A,B,C,D,T,map_ofNat,hzero,pow_succ]
    ring
  have hfour : (4 : ResidueField R) ≠ 0 := by
    rw [show (4:ResidueField R) = 2^2 by norm_num]
    exact pow_ne_zero _ h₂
  have hunit : addVal R d = 0 := by
    rw [addVal_eq_zero_iff, ← residue_ne_zero_iff_isUnit, hlead]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero hfour hx₂)) hT
  rw [hd,AddValuation.map_mul,hπ.addVal_pow,hunit,add_zero]


/-- For every terminal I_n* presentation in odd residue characteristic the
discriminant valuation is n+6, including the nonsplit cases. -/
theorem IsTateTerminal.addVal_Δ_IStar {n : ℕ} {W : WeierstrassCurve R}
    (ht : W.IsTateTerminal π (.IStar n)) (hπ : Irreducible π)
    (h₂ : (2 : ResidueField R) ≠ 0) : addVal R W.Δ = ((n+6 : ℕ) : ℕ∞) := by
  cases n with
  | zero =>
    obtain ⟨h₁,⟨a,ha⟩,h₃,⟨b,hb⟩,⟨c,hc⟩,hdisc⟩ := ht
    apply (W.addVal_Δ_eq_six_iff hπ a b c h₁ ha h₃ hb hc).mpr
    refine ⟨h₂,?_⟩
    have hn := nonzero_residue_of_terminal_test hπ (x := (Cubic.mk 1 W.a₂ W.a₄ W.a₆).discr)
      (a := (Cubic.mk 1 a b c).discr) (e := 6) (by simp only [Cubic.discr,ha,hb,hc]; ring) hdisc
    simpa [Cubic.discr,map_ofNat] using hn
  | succ n =>
    rcases ht with ⟨k,rfl,hs,h⟩ | ⟨k,rfl,hs,h⟩
    · exact hs.addVal_Δ_of_terminal hπ h₂ h
    · exact hs.addVal_Δ_of_terminal hπ h₂ h

/-- Ogg's exponent is two at every I_n* place of odd residue characteristic. -/
theorem algorithmicOggExponent_of_IStar (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [PerfectField (ResidueField R)]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.IsElliptic] (h₂ : (2 : ResidueField R) ≠ 0)
    {n : ℕ} (hs : W.reductionSymbol R = .IStar n) : W.algorithmicOggExponent R = 2 := by
  obtain ⟨V,D,π,hmin,hD,hπ,ht⟩ := W.exists_isTateTerminal_reductionSymbol R
  rw [hs] at ht
  have hv := (W.localMinimalDiscriminantValuation_eq_addVal_of_isMinimal_baseChange R D hD).trans
    (ht.addVal_Δ_IStar hπ h₂)
  have hΔ := ENat.natCast_inj.mp hv
  have he := W.natCast_algorithmicOggExponent (R := R)
  rw [hs,TauCeti.ReductionSymbol.algorithmicOggExponent_IStar,hΔ] at he
  omega

end WeierstrassCurve

