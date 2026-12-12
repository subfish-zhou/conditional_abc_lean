import AbcLFunctions.TameStarConductor
namespace WeierstrassCurve
open IsLocalRing IsDiscreteValuationRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {π : R}

private theorem residue_test {x a : R} {e : ℕ} (hπ : Irreducible π)
    (hx : x = π^e*a) (ht : ¬ π^(e+1) ∣ x) : residue R a ≠ 0 := by
  intro h
  rw [residue_eq_zero_iff,hπ.maximalIdeal_eq,Ideal.mem_span_singleton] at h
  exact ht (by rw [hx,pow_succ]; exact mul_dvd_mul_left _ h)

omit [IsDomain R] [IsDiscreteValuationRing R] in
private theorem four_delta (W : WeierstrassCurve R) :
    4*W.Δ = -W.b₂^3*W.b₆ + W.b₂^2*W.b₄^2 -32*W.b₄^3 -108*W.b₆^2 +36*W.b₂*W.b₄*W.b₆ := by
  rw [Δ]
  linear_combination -W.b₂^2*W.b_relation

private theorem scaled_delta {W : WeierstrassCurve R} (e : ℕ) (d : R) (hπ : Irreducible π)
    (h₂ : (2 : ResidueField R) ≠ 0) (h : 4*W.Δ = π^e*d) (hd : residue R d ≠ 0) :
    addVal R W.Δ = (e : ℕ∞) := by
  have hu : addVal R d = 0 := (addVal_eq_zero_iff.mpr ((residue_ne_zero_iff_isUnit _).mp hd))
  have hf : addVal R (4:R) = 0 := by
    rw [addVal_eq_zero_iff,← residue_ne_zero_iff_isUnit,map_ofNat,
      show (4:ResidueField R) = 2^2 by norm_num]
    exact pow_ne_zero _ h₂
  have hv := congrArg (addVal R) h
  simpa only [AddValuation.map_mul,hπ.addVal_pow,hf,hu,zero_add,add_zero] using hv

private theorem residue_uniformizer (hπ : Irreducible π) : residue R π = 0 := by
  rw [residue_eq_zero_iff,hπ.maximalIdeal_eq,Ideal.mem_span_singleton]

omit [IsDiscreteValuationRing R] in
private theorem early_b_invariants {W : WeierstrassCurve R} (hπ : Irreducible π)
    (h₂ : π ∣ W.b₂) (h₃ : π ∣ W.a₃) (h₄ : π ∣ W.a₄) (h₆ : π^2 ∣ W.a₆) :
    ∃ A B C D : R, W.b₂ = π*A ∧ W.b₄ = π*B ∧ W.b₆ = π^2*C ∧
      W.b₈ = π^2*D ∧ 4*D = π*A*C-B^2 := by
  obtain ⟨A,hA⟩ := h₂
  obtain ⟨u,hu⟩ := h₃
  obtain ⟨v,hv⟩ := h₄
  obtain ⟨w,hw⟩ := h₆
  let B := W.a₁*u+2*v
  let C := u^2+4*w
  let D := W.b₂*w-W.a₁*u*v+W.a₂*u^2-v^2
  have hB : W.b₄ = π*B := by rw [b₄,hu,hv]; dsimp [B]; ring
  have hC : W.b₆ = π^2*C := by rw [b₆,hu,hw]; dsimp [C]; ring
  have hD : W.b₈ = π^2*D := by rw [b₈,hu,hv,hw]; dsimp [D,b₂]; ring
  refine ⟨A,B,C,D,hA,hB,hC,hD,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hπ.ne_zero)
  have hh := W.b_relation
  rw [hA,hB,hC,hD] at hh
  linear_combination hh

private theorem data_II {W : WeierstrassCurve R} (ht : W.IsTateTerminal π .II)
    (hπ : Irreducible π) (h₂ : (2:ResidueField R) ≠ 0) :
    ∃ A B C : R, W.b₂ = π*A ∧ W.b₄ = π*B ∧ W.b₆ = π*C ∧ residue R C ≠ 0 := by
  obtain ⟨⟨A,hA⟩,⟨u,hu⟩,⟨v,hv⟩,⟨w,hw⟩,hstop⟩ := ht
  let B := W.a₁*u+2*v
  let C := π*u^2+4*w
  have hB : W.b₄ = π*B := by rw [b₄,hu,hv]; dsimp [B]; ring
  have hC : W.b₆ = π*C := by rw [b₆,hu,hw]; dsimp [C]; ring
  have hw' := residue_test hπ (e := 1) (by simpa using hw) hstop
  have hC' : residue R C ≠ 0 := by
    simp only [C,map_add,map_mul,residue_uniformizer hπ,zero_mul,zero_add,map_ofNat]
    rw [show (4:ResidueField R) = 2^2 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ h₂) hw'
  exact ⟨A,B,C,hA,hB,hC,hC'⟩

private theorem delta_II {W : WeierstrassCurve R} (ht : W.IsTateTerminal π .II)
    (hπ : Irreducible π) (h₂ : (2 : ResidueField R) ≠ 0) (h₃ : (3 : ResidueField R) ≠ 0) :
    addVal R W.Δ = 2 := by
  obtain ⟨A,B,C,hA,hB,hC,hC'⟩ := data_II ht hπ h₂
  let d := -π^2*A^3*C+π^2*A^2*B^2-32*π*B^3-108*C^2+36*π*A*B*C
  apply scaled_delta 2 d hπ h₂
  · rw [four_delta,hA,hB,hC]
    dsimp [d]
    ring
  · have h108 : (108:ResidueField R) ≠ 0 := by
      rw [show (108:ResidueField R) = 2^2*3^3 by norm_num]
      exact mul_ne_zero (pow_ne_zero _ h₂) (pow_ne_zero _ h₃)
    simp [d,map_ofNat,residue_uniformizer hπ,h108,hC']

private theorem delta_III {W : WeierstrassCurve R} (ht : W.IsTateTerminal π .III)
    (hπ : Irreducible π) (h₂ : (2 : ResidueField R) ≠ 0) :
    addVal R W.Δ = 3 := by
  obtain ⟨h₂',h₃',h₄',h₆',hstop⟩ := ht
  obtain ⟨A,B,C,D,hA,hB,hC,hD,hrel⟩ := early_b_invariants hπ h₂' h₃' h₄' h₆'
  have hD' := residue_test hπ (e := 2) hD hstop
  have hB' : residue R B ≠ 0 := by
    intro hz
    have hr := congrArg (residue R) hrel
    simp only [map_mul,map_ofNat,map_sub,map_pow,residue_uniformizer hπ,hz,zero_mul,zero_pow (by decide : 2 ≠ 0),sub_zero] at hr
    have hfour : (4 : ResidueField R) ≠ 0 := by
      rw [show (4:ResidueField R) = 2^2 by norm_num]
      exact pow_ne_zero _ h₂
    exact (mul_ne_zero hfour hD') hr
  let d := -π^2*A^3*C+π*A^2*B^2-32*B^3-108*π*C^2+36*π*A*B*C
  apply scaled_delta 3 d hπ h₂
  · rw [four_delta,hA,hB,hC]
    dsimp [d]
    ring
  · have h32 : (32:ResidueField R) ≠ 0 := by
      rw [show (32:ResidueField R) = 2^5 by norm_num]
      exact pow_ne_zero _ h₂
    simp [d,map_ofNat,residue_uniformizer hπ,h32,hB']

private theorem data_IV {W : WeierstrassCurve R} (ht : W.IsTateTerminal π .IV)
    (hπ : Irreducible π) :
    ∃ A B C : R, W.b₂ = π*A ∧ W.b₄ = π^2*B ∧ W.b₆ = π^2*C ∧ residue R C ≠ 0 := by
  obtain ⟨h₂',h₃',h₄',h₆',h₈',hstop⟩ := ht
  obtain ⟨A,b,C,D,hA,hb,hC,hD,hrel⟩ := early_b_invariants hπ h₂' h₃' h₄' h₆'
  have hC' := residue_test hπ (e := 2) hC hstop
  have hpD : π ∣ D := by
    rw [hD,show π^3 = π^2*π by ring,mul_dvd_mul_iff_left (pow_ne_zero 2 hπ.ne_zero)] at h₈'
    exact h₈'
  obtain ⟨u,hu⟩ := hpD
  have hpb : π ∣ b := by
    have hr := congrArg (residue R) hrel
    rw [hu] at hr
    have hz : residue R b = 0 := by simpa [map_ofNat,residue_uniformizer hπ] using hr
    simpa only [residue_eq_zero_iff,hπ.maximalIdeal_eq,Ideal.mem_span_singleton] using hz
  obtain ⟨B,hb'⟩ := hpb
  have hB : W.b₄ = π^2*B := by rw [hb,hb']; ring
  exact ⟨A,B,C,hA,hB,hC,hC'⟩

private theorem delta_IV {W : WeierstrassCurve R} (ht : W.IsTateTerminal π .IV)
    (hπ : Irreducible π) (h₂ : (2 : ResidueField R) ≠ 0) (h₃ : (3 : ResidueField R) ≠ 0) :
    addVal R W.Δ = 4 := by
  obtain ⟨A,B,C,hA,hB,hC,hC'⟩ := data_IV ht hπ
  let d := -π*A^3*C+π^2*A^2*B^2-32*π^2*B^3-108*C^2+36*π*A*B*C
  apply scaled_delta 4 d hπ h₂
  · rw [four_delta,hA,hB,hC]
    dsimp [d]
    ring
  · have h108 : (108:ResidueField R) ≠ 0 := by
      rw [show (108:ResidueField R) = 2^2*3^3 by norm_num]
      exact mul_ne_zero (pow_ne_zero _ h₂) (pow_ne_zero _ h₃)
    simp [d,map_ofNat,residue_uniformizer hπ,h108,hC']

private theorem data_IVStar {W : WeierstrassCurve R} (ht : W.IsTateTerminal π .IVStar)
    (hπ : Irreducible π) :
    ∃ A B C : R, W.b₂ = π^2*A ∧ W.b₄ = π^3*B ∧ W.b₆ = π^4*C ∧ residue R C ≠ 0 := by
  obtain ⟨⟨u,hu⟩,⟨t,ht'⟩,⟨w,hw⟩,⟨v,hv⟩,⟨z,hz⟩,hstop⟩ := ht
  let A := u^2+4*t
  let B := u*w+2*v
  let C := w^2+4*z
  have hA : W.b₂ = π^2*A := by rw [b₂,hu,ht']; dsimp [A]; ring
  have hB : W.b₄ = π^3*B := by rw [b₄,hu,hw,hv]; dsimp [B]; ring
  have hC : W.b₆ = π^4*C := by rw [b₆,hw,hz]; dsimp [C]; ring
  have hC' := residue_test hπ (e := 4) hC hstop
  exact ⟨A,B,C,hA,hB,hC,hC'⟩

private theorem delta_IVStar {W : WeierstrassCurve R} (ht : W.IsTateTerminal π .IVStar)
    (hπ : Irreducible π) (h₂ : (2 : ResidueField R) ≠ 0) (h₃ : (3 : ResidueField R) ≠ 0) :
    addVal R W.Δ = 8 := by
  obtain ⟨A,B,C,hA,hB,hC,hC'⟩ := data_IVStar ht hπ
  let d := -π^2*A^3*C+π^2*A^2*B^2-32*π*B^3-108*C^2+36*π*A*B*C
  apply scaled_delta 8 d hπ h₂
  · rw [four_delta,hA,hB,hC]
    dsimp [d]
    ring
  · have h108 : (108:ResidueField R) ≠ 0 := by
      rw [show (108:ResidueField R) = 2^2*3^3 by norm_num]
      exact mul_ne_zero (pow_ne_zero _ h₂) (pow_ne_zero _ h₃)
    simp [d,map_ofNat,residue_uniformizer hπ,h108,hC']

private theorem delta_IIIStar {W : WeierstrassCurve R} (ht : W.IsTateTerminal π .IIIStar)
    (hπ : Irreducible π) (h₂ : (2 : ResidueField R) ≠ 0) :
    addVal R W.Δ = 9 := by
  obtain ⟨⟨u,hu⟩,⟨t,ht'⟩,⟨w,hw⟩,⟨v,hv⟩,⟨z,hz⟩,hstop⟩ := ht
  let A := u^2+4*t
  let B := π*u*w+2*v
  let C := π*w^2+4*z
  have hA : W.b₂ = π^2*A := by rw [b₂,hu,ht']; dsimp [A]; ring
  have hB : W.b₄ = π^3*B := by rw [b₄,hu,hw,hv]; dsimp [B]; ring
  have hC : W.b₆ = π^5*C := by rw [b₆,hw,hz]; dsimp [C]; ring
  have hv' := residue_test hπ (e := 3) hv hstop
  have hB' : residue R B ≠ 0 := by
    simpa [B,map_ofNat,residue_uniformizer hπ] using mul_ne_zero h₂ hv'
  let d := -π^2*A^3*C+π*A^2*B^2-32*B^3-108*π*C^2+36*π*A*B*C
  apply scaled_delta 9 d hπ h₂
  · rw [four_delta,hA,hB,hC]
    dsimp [d]
    ring
  · have h32 : (32:ResidueField R) ≠ 0 := by
      rw [show (32:ResidueField R) = 2^5 by norm_num]
      exact pow_ne_zero _ h₂
    simp [d,map_ofNat,residue_uniformizer hπ,h32,hB']

private theorem data_IIStar {W : WeierstrassCurve R} (ht : W.IsTateTerminal π .IIStar)
    (hπ : Irreducible π) (h₂ : (2:ResidueField R) ≠ 0) :
    ∃ A B C : R, W.b₂ = π^2*A ∧ W.b₄ = π^4*B ∧ W.b₆ = π^5*C ∧ residue R C ≠ 0 := by
  obtain ⟨⟨u,hu⟩,⟨t,ht'⟩,⟨w,hw⟩,⟨v,hv⟩,⟨z,hz⟩,hstop⟩ := ht
  let A := u^2+4*t
  let B := u*w+2*v
  let C := π*w^2+4*z
  have hA : W.b₂ = π^2*A := by rw [b₂,hu,ht']; dsimp [A]; ring
  have hB : W.b₄ = π^4*B := by rw [b₄,hu,hw,hv]; dsimp [B]; ring
  have hC : W.b₆ = π^5*C := by rw [b₆,hw,hz]; dsimp [C]; ring
  have hz' := residue_test hπ (e := 5) hz hstop
  have hC' : residue R C ≠ 0 := by
    simp only [C,map_add,map_mul,residue_uniformizer hπ,zero_mul,zero_add,map_ofNat]
    rw [show (4:ResidueField R) = 2^2 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ h₂) hz'
  exact ⟨A,B,C,hA,hB,hC,hC'⟩

private theorem delta_IIStar {W : WeierstrassCurve R} (ht : W.IsTateTerminal π .IIStar)
    (hπ : Irreducible π) (h₂ : (2 : ResidueField R) ≠ 0) (h₃ : (3 : ResidueField R) ≠ 0) :
    addVal R W.Δ = 10 := by
  obtain ⟨A,B,C,hA,hB,hC,hC'⟩ := data_IIStar ht hπ h₂
  let d := -π*A^3*C+π^2*A^2*B^2-32*π^2*B^3-108*C^2+36*π*A*B*C
  apply scaled_delta 10 d hπ h₂
  · rw [four_delta,hA,hB,hC]
    dsimp [d]
    ring
  · have h108 : (108:ResidueField R) ≠ 0 := by
      rw [show (108:ResidueField R) = 2^2*3^3 by norm_num]
      exact mul_ne_zero (pow_ne_zero _ h₂) (pow_ne_zero _ h₃)
    simp [d,map_ofNat,residue_uniformizer hπ,h108,hC']


/-- Away from residue characteristics two and three, every elliptic curve has
algorithmic conductor exponent at most two. -/
theorem algorithmicOggExponent_le_two_of_tame (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [PerfectField (ResidueField R)] {K : Type*} [Field K]
    [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) [W.IsElliptic]
    (h₂ : (2:ResidueField R) ≠ 0) (h₃ : (3:ResidueField R) ≠ 0) :
    W.algorithmicOggExponent R ≤ 2 := by
  obtain ⟨V,D,π,hmin,hD,hπ,ht⟩ := W.exists_isTateTerminal_reductionSymbol R
  have hv := W.localMinimalDiscriminantValuation_eq_addVal_of_isMinimal_baseChange R D hD
  have he := W.natCast_algorithmicOggExponent (R := R)
  cases hs : W.reductionSymbol R with
  | I n =>
    have hΔ := ((reductionSymbol_eq_I_iff W n).mp hs).2
    rw [hs,hΔ] at he
    cases n with
    | zero => rw [TauCeti.ReductionSymbol.algorithmicOggExponent_I_zero] at he; omega
    | succ n => rw [TauCeti.ReductionSymbol.algorithmicOggExponent_I _ (by omega)] at he; omega
  | IStar n => exact (algorithmicOggExponent_of_IStar R W h₂ hs).le
  | _ =>
    rw [hs] at ht he
    first
    | have hh := delta_II ht hπ h₂ h₃
    | have hh := delta_III ht hπ h₂
    | have hh := delta_IV ht hπ h₂ h₃
    | have hh := delta_IVStar ht hπ h₂ h₃
    | have hh := delta_IIIStar ht hπ h₂
    | have hh := delta_IIStar ht hπ h₂ h₃
    rw [hh] at hv
    norm_cast at hv
    simp only [hv] at he
    norm_num at he
    omega


/-- When three is a uniformizer, the exponents of the terms containing
b₂³b₆, b₄³ and 108b₆² are distinct modulo three if 3 does not divide v(b₆). -/
private theorem delta_three_scaled {W : WeierstrassCurve R} (hπ : Irreducible (3:R))
    (h₂ : (2:ResidueField R) ≠ 0) (a b c e : ℕ) (A B C : R)
    (hA : W.b₂ = 3^a*A) (hB : W.b₄ = 3^b*B) (hC : W.b₆ = 3^c*C)
    (h₁ : e ≤ 3*a+c) (h₂' : e ≤ 2*a+2*b) (h₃ : e ≤ 3*b)
    (h₄ : e ≤ 3+2*c) (h₅ : e ≤ 2+a+b+c)
    (hu : -(0:ResidueField R)^(3*a+c-e)*(residue R A)^3*residue R C
      +0^(2*a+2*b-e)*(residue R A)^2*(residue R B)^2-32*0^(3*b-e)*(residue R B)^3
      -4*0^(3+2*c-e)*(residue R C)^2+4*0^(2+a+b+c-e)*residue R A*residue R B*residue R C ≠ 0) :
    addVal R W.Δ = (e:ℕ∞) := by
  let d := -(3:R)^(3*a+c-e)*A^3*C+3^(2*a+2*b-e)*A^2*B^2-32*3^(3*b-e)*B^3
    -4*3^(3+2*c-e)*C^2+4*3^(2+a+b+c-e)*A*B*C
  apply scaled_delta e d hπ h₂
  · have hpow (m : ℕ) (h : e ≤ m) : (3:R)^m = 3^e*3^(m-e) := by
      rw [←pow_add,Nat.add_sub_of_le h]
    rw [four_delta,hA,hB,hC]
    calc
      _ = -(3:R)^(3*a+c)*A^3*C+3^(2*a+2*b)*A^2*B^2-32*3^(3*b)*B^3
          -4*3^(3+2*c)*C^2+4*3^(2+a+b+c)*A*B*C := by ring
      _ = _ := by
        rw [hpow _ h₁,hpow _ h₂',hpow _ h₃,hpow _ h₄,hpow _ h₅]
        dsimp [d]
        ring
  · simpa only [d,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,
      show (3 : ResidueField R) = 0 by simpa only [map_ofNat] using residue_uniformizer hπ] using hu

private theorem exact_or_raise (hπ : Irreducible (3:R)) {x : R} {v : ℕ}
    {a : R} (h : x = 3^v*a) :
    residue R a ≠ 0 ∨ ∃ a' : R, x = 3^(v+1)*a' := by
  by_cases hr : residue R a = 0
  · rw [residue_eq_zero_iff,hπ.maximalIdeal_eq,Ideal.mem_span_singleton] at hr
    obtain ⟨a',ha⟩ := hr
    exact Or.inr ⟨a',by rw [h,ha,pow_succ,mul_assoc]⟩
  · exact Or.inl hr

private theorem delta_three_II {W : WeierstrassCurve R} (hπ : Irreducible (3:R))
    (h₂ : (2:ResidueField R) ≠ 0) {A B C : R} (hA : W.b₂ = 3^1*A)
    (hB : W.b₄ = 3^1*B) (hC : W.b₆ = 3^1*C) (hunit : residue R C ≠ 0) :
    addVal R W.Δ ≤ 5 := by
  have h32 : (32:ResidueField R) ≠ 0 := by
    rw [show (32:ResidueField R)=2^5 by norm_num]
    exact pow_ne_zero _ h₂
  have hfour : (4:ResidueField R) ≠ 0 := by
    rw [show (4:ResidueField R)=2^2 by norm_num]
    exact pow_ne_zero _ h₂
  rcases exact_or_raise hπ hB with hu | ⟨B',hB'⟩
  · have hh := delta_three_scaled hπ h₂ 1 1 1 3 _ _ _ hA hB hC
      (by decide) (by decide) (by decide) (by decide) (by decide) (by
        norm_num [hu,h32])
    rw [hh]
    norm_num
  · rcases exact_or_raise hπ hA with hv | ⟨A',hA'⟩
    · have hh := delta_three_scaled hπ h₂ 1 2 1 4 _ _ _ hA hB' hC
        (by decide) (by decide) (by decide) (by decide) (by decide) (by
          norm_num [hv,hunit])
      rw [hh]
      norm_num
    · have hh := delta_three_scaled hπ h₂ 2 2 1 5 _ _ _ hA' hB' hC
        (by decide) (by decide) (by decide) (by decide) (by decide) (by
          norm_num [hunit,hfour])
      rw [hh]
      norm_num

private theorem delta_three_IV {W : WeierstrassCurve R} (hπ : Irreducible (3:R))
    (h₂ : (2:ResidueField R) ≠ 0) {A B C : R} (hA : W.b₂ = 3^1*A)
    (hB : W.b₄ = 3^2*B) (hC : W.b₆ = 3^2*C) (hunit : residue R C ≠ 0) :
    addVal R W.Δ ≤ 7 := by
  have h32 : (32:ResidueField R) ≠ 0 := by
    rw [show (32:ResidueField R)=2^5 by norm_num]
    exact pow_ne_zero _ h₂
  have hfour : (4:ResidueField R) ≠ 0 := by
    rw [show (4:ResidueField R)=2^2 by norm_num]
    exact pow_ne_zero _ h₂
  rcases exact_or_raise hπ hA with hu | ⟨A',hA'⟩
  · have hh := delta_three_scaled hπ h₂ 1 2 2 5 _ _ _ hA hB hC
      (by decide) (by decide) (by decide) (by decide) (by decide) (by
        norm_num [hu,hunit])
    rw [hh]
    norm_num
  · rcases exact_or_raise hπ hB with hv | ⟨B',hB'⟩
    · have hh := delta_three_scaled hπ h₂ 2 2 2 6 _ _ _ hA' hB hC
        (by decide) (by decide) (by decide) (by decide) (by decide) (by
          norm_num [hv,h32])
      rw [hh]
      norm_num
    · have hh := delta_three_scaled hπ h₂ 2 3 2 7 _ _ _ hA' hB' hC
        (by decide) (by decide) (by decide) (by decide) (by decide) (by
          norm_num [hunit,hfour])
      rw [hh]
      norm_num

private theorem delta_three_IVStar {W : WeierstrassCurve R} (hπ : Irreducible (3:R))
    (h₂ : (2:ResidueField R) ≠ 0) {A B C : R} (hA : W.b₂ = 3^2*A)
    (hB : W.b₄ = 3^3*B) (hC : W.b₆ = 3^4*C) (hunit : residue R C ≠ 0) :
    addVal R W.Δ ≤ 11 := by
  have h32 : (32:ResidueField R) ≠ 0 := by
    rw [show (32:ResidueField R)=2^5 by norm_num]
    exact pow_ne_zero _ h₂
  have hfour : (4:ResidueField R) ≠ 0 := by
    rw [show (4:ResidueField R)=2^2 by norm_num]
    exact pow_ne_zero _ h₂
  rcases exact_or_raise hπ hB with hu | ⟨B',hB'⟩
  · have hh := delta_three_scaled hπ h₂ 2 3 4 9 _ _ _ hA hB hC
      (by decide) (by decide) (by decide) (by decide) (by decide) (by
        norm_num [hu,h32])
    rw [hh]
    norm_num
  · rcases exact_or_raise hπ hA with hv | ⟨A',hA'⟩
    · have hh := delta_three_scaled hπ h₂ 2 4 4 10 _ _ _ hA hB' hC
        (by decide) (by decide) (by decide) (by decide) (by decide) (by
          norm_num [hv,hunit])
      rw [hh]
      norm_num
    · have hh := delta_three_scaled hπ h₂ 3 4 4 11 _ _ _ hA' hB' hC
        (by decide) (by decide) (by decide) (by decide) (by decide) (by
          norm_num [hunit,hfour])
      rw [hh]
      norm_num

private theorem delta_three_IIStar {W : WeierstrassCurve R} (hπ : Irreducible (3:R))
    (h₂ : (2:ResidueField R) ≠ 0) {A B C : R} (hA : W.b₂ = 3^2*A)
    (hB : W.b₄ = 3^4*B) (hC : W.b₆ = 3^5*C) (hunit : residue R C ≠ 0) :
    addVal R W.Δ ≤ 13 := by
  have h32 : (32:ResidueField R) ≠ 0 := by
    rw [show (32:ResidueField R)=2^5 by norm_num]
    exact pow_ne_zero _ h₂
  have hfour : (4:ResidueField R) ≠ 0 := by
    rw [show (4:ResidueField R)=2^2 by norm_num]
    exact pow_ne_zero _ h₂
  rcases exact_or_raise hπ hA with hu | ⟨A',hA'⟩
  · have hh := delta_three_scaled hπ h₂ 2 4 5 11 _ _ _ hA hB hC
      (by decide) (by decide) (by decide) (by decide) (by decide) (by
        norm_num [hu,hunit])
    rw [hh]
    norm_num
  · rcases exact_or_raise hπ hB with hv | ⟨B',hB'⟩
    · have hh := delta_three_scaled hπ h₂ 3 4 5 12 _ _ _ hA' hB hC
        (by decide) (by decide) (by decide) (by decide) (by decide) (by
          norm_num [hv,h32])
      rw [hh]
      norm_num
    · have hh := delta_three_scaled hπ h₂ 3 5 5 13 _ _ _ hA' hB' hC
        (by decide) (by decide) (by decide) (by decide) (by decide) (by
          norm_num [hunit,hfour])
      rw [hh]
      norm_num


/-- With 3 as uniformizer the wild part of Ogg's conductor exponent is at
most three, including for the additive terminal types. -/
theorem algorithmicOggExponent_le_five_at_three (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [PerfectField (ResidueField R)] {K : Type*} [Field K]
    [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) [W.IsElliptic]
    (hp : Irreducible (3:R)) : W.algorithmicOggExponent R ≤ 5 := by
  have hz : (3 : ResidueField R) = 0 := by simpa only [map_ofNat] using residue_uniformizer hp
  have h₂ : (2:ResidueField R) ≠ 0 := by
    intro h
    apply one_ne_zero (α := ResidueField R)
    linear_combination hz-h
  obtain ⟨V,D,π,hmin,hD,hπ,ht⟩ := W.exists_isTateTerminal_reductionSymbol R
  have ht' := (isTateTerminal_iff_of_associated (associated_of_irreducible R hπ hp)).mp ht
  have hv := W.localMinimalDiscriminantValuation_eq_addVal_of_isMinimal_baseChange R D hD
  have he := W.natCast_algorithmicOggExponent (R := R)
  cases hs : W.reductionSymbol R with
  | I n =>
    have hΔ := ((reductionSymbol_eq_I_iff W n).mp hs).2
    rw [hs,hΔ] at he
    cases n with
    | zero => rw [TauCeti.ReductionSymbol.algorithmicOggExponent_I_zero] at he; omega
    | succ n => rw [TauCeti.ReductionSymbol.algorithmicOggExponent_I _ (by omega)] at he; omega
  | IStar n => rw [algorithmicOggExponent_of_IStar R W h₂ hs]; decide
  | III | IIIStar =>
    rw [hs] at ht' he
    first | have hh := delta_III ht' hp h₂ | have hh := delta_IIIStar ht' hp h₂
    rw [hh] at hv
    norm_cast at hv
    norm_num [hv] at he
    omega
  | _ =>
    rw [hs] at ht' he
    first
    | obtain ⟨A,B,C,hA,hB,hC,hU⟩ := data_II ht' hp h₂
    | obtain ⟨A,B,C,hA,hB,hC,hU⟩ := data_IV ht' hp
    | obtain ⟨A,B,C,hA,hB,hC,hU⟩ := data_IVStar ht' hp
    | obtain ⟨A,B,C,hA,hB,hC,hU⟩ := data_IIStar ht' hp h₂
    first
    | have hh := delta_three_II hp h₂ (by simpa only [pow_one] using hA)
          (by simpa only [pow_one] using hB) (by simpa only [pow_one] using hC) hU
    | have hh := delta_three_IV hp h₂ (by simpa only [pow_one] using hA) hB hC hU
    | have hh := delta_three_IVStar hp h₂ hA hB hC hU
    | have hh := delta_three_IIStar hp h₂ hA hB hC hU
    rw [←hv] at hh
    norm_cast at hh
    simp at he
    omega

end WeierstrassCurve

