import AbcLFunctions.FreyReflectionSupport
import AbcLFunctions.FreyReflectionLevelProduct
import AbcLFunctions.FreyLeftDirichletEntry
import AbcLFunctions.ReflectionClassCount
import AbcLFunctions.FreyLeftEllipticEntry

namespace AbcLFunctions
open DirichletSide
open scoped BigOperators Classical
noncomputable section

private theorem projection_norm {H : Type*} [CommGroup H] [Fintype H]
    (χ : ProjectionChar H) (c : H) : ‖χ (Additive.ofMul c)‖ = 1 := AddChar.norm_apply _ _

private theorem wReflection_row_bound {G : Type*} [CommGroup G] [Fintype G]
    (A : ProjectionChar G → G → ℂ) (u : ProjectionChar G → ProjectionChar G → ℂ)
    (ψ ξ : ProjectionChar G) {L : ℝ} (hL : ∀ C η, ‖A ψ C‖ * ‖u ψ η‖ ≤ L) :
    ‖wReflectionMatrix A u ψ ξ‖ ≤ (Fintype.card G:ℝ)*L := by
  let n := (Fintype.card G:ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  rw [wReflectionMatrix, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ n⁻¹ * ∑ _C : G, ∑ _η : ProjectionChar G, L := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hn.le)
      apply (norm_sum_le ..).trans (Finset.sum_le_sum ?_)
      intro C _
      apply (norm_sum_le ..).trans (Finset.sum_le_sum ?_)
      intro η _
      simpa only [norm_mul,AddChar.norm_apply,mul_one] using hL C (ξ+η)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,AddChar.card_eq,Fintype.card_additive]
      change n⁻¹ * (n*(n*L)) = n*L
      field_simp

variable (F : TateLevelFrickeForms) (t : AbcTriple)
local notation "E" => freyCurve t
local notation "G" => CurveResidueClasses F.bsdInvariants E
local notation "D" => F.paperReflectionClasses E
local instance : Fintype (ProjectionChar G) :=
  @AddChar.instFintype (Additive G) ℂ inferInstance inferInstance (Finite.of_fintype G)

/-- Three normalized sums cost at most three class numbers. The two inner
entries need a joint bound only for characters surviving the middle reflection. -/
theorem frey_left_triple_matrix_bound (w : ℂ) (A : ProjectionChar G → G → ℂ)
    (u : ProjectionChar G → ProjectionChar G → ℂ) (ξ : ProjectionChar G) {a b U : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hU : 0 ≤ U)
    (outer : ∀ C, ‖A 0 C‖ ≤ a) (hu : ∀ χ η, ‖u χ η‖ ≤ U)
    (joint : ∀ (η χ : ProjectionChar G),
      (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ (squareClassDirichletCharacter η).conductor →
        ¬p ∣ (squareClassDirichletCharacter χ).conductor) →
      ∀ C B, ‖(D).entry w η C‖ * ‖A χ B‖ ≤ b) :
    ‖wReflectionMatrix A (sReflectionMatrix ((D).entry w) (wReflectionMatrix A u)) 0 ξ‖ ≤
      (Fintype.card G:ℝ)^3 * a * b * U := by
  let n := (Fintype.card G:ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have middle (η : ProjectionChar G) : ‖sReflectionMatrix ((D).entry w) (wReflectionMatrix A u) 0 η‖ ≤
      n*(n*b*U) := by
    let survives (χ : ProjectionChar G) := ∀ p : ℕ, p.Prime → p ≠ 2 →
      p ∣ (squareClassDirichletCharacter η).conductor → ¬p ∣ (squareClassDirichletCharacter χ).conductor
    let S := Finset.univ.filter survives
    have inner (χ : ProjectionChar G) (hχ : survives χ) (C : G) :
        ‖(D).entry w η C‖ * ‖wReflectionMatrix A u χ η‖ ≤ n*b*U := by
      let v := ‖(D).entry w η C‖
      let bound := Finset.univ.sup' Finset.univ_nonempty (fun B : G => ‖A χ B‖)
      have hsup (B : G) : ‖A χ B‖ ≤ bound := Finset.le_sup' (fun B : G => ‖A χ B‖) (Finset.mem_univ B)
      have hpos : 0 ≤ bound := (norm_nonneg _).trans (hsup 1)
      have hpair : v*bound ≤ b := by
        obtain ⟨B, _, hB⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun B : G => ‖A χ B‖)
        change v * Finset.univ.sup' _ (fun B : G => ‖A χ B‖) ≤ b
        rw [hB]
        exact joint η χ hχ C B
      have h := wReflection_row_bound A u χ η (fun B ζ =>
        mul_le_mul (hsup B) (hu χ ζ) (norm_nonneg _) hpos)
      calc
        _ ≤ v*(n*(bound*U)) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
        _ = n*(v*bound)*U := by ring
        _ ≤ _ := by gcongr
    rw [frey_sReflectionMatrix_eq_sum_disjoint_odd, norm_mul, norm_inv,Complex.norm_natCast]
    calc
      _ ≤ n⁻¹ * ∑ _χ ∈ S, n*(n*b*U) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hn.le)
        apply (norm_sum_le ..).trans (Finset.sum_le_sum ?_)
        intro χ hχ
        rw [zero_add, Finset.sum_mul]
        calc
          _ ≤ ∑ _C : G, n*b*U := (norm_sum_le ..).trans (Finset.sum_le_sum (fun C _ => by
            have hnχ := projection_norm (H := G) χ C
            simpa only [norm_mul,hnχ,mul_one] using inner χ (Finset.mem_filter.mp hχ).2 C))
          _ = _ := by simp [n]
      _ ≤ n⁻¹ * (n*(n*(n*b*U))) := by
        rw [Finset.sum_const,nsmul_eq_mul]
        have hcard : (S.card:ℝ) ≤ n := by
          change (S.card:ℝ) ≤ (Fintype.card G:ℝ)
          exact_mod_cast (Finset.card_le_univ S).trans_eq
            ((AddChar.card_eq (α := Additive G)).trans (Fintype.card_additive G))
        gcongr
      _ = _ := by field_simp
  calc
    _ ≤ n*(a*(n*(n*b*U))) := wReflection_row_bound _ _ 0 ξ (fun C η =>
      mul_le_mul (outer C) (middle η) (norm_nonneg _) ha)
    _ = _ := by change _ = n^3*a*b*U; ring

private theorem collect_triple_powers (N H K R T ρ e U : ℝ) (hN : 0 < N) (d k : ℕ) :
    (K*N^e)^3*(R*H^d*N^(ρ+e))*
        ((T*H^k*N^e)*(R*H^d*N^(ρ+e))*((2:ℝ)^15*N^(1+2*ρ)))*U =
      K^3*R^2*T*2^15*H^(d+d+k)*N^(1+4*ρ+6*e)*U := by
  have hc : (N^e)^3 = N^(3*e) := by
    rw [← Real.rpow_mul_natCast hN.le]
    congr 1
    push_cast
    ring
  have he : N^(1+4*ρ+6*e) = N^(3*e)*N^(ρ+e)*N^e*N^(ρ+e)*N^(1+2*ρ) := by
    repeat rw [← Real.rpow_add hN]
    congr 1
    ring
  rw [he,← hc]
  simp only [pow_add,mul_pow]
  ring

set_option maxHeartbeats 650000 in
/-- The operator norm on every initial scalar row of the actual three
reflections, before applying the right boundary. -/
theorem frey_left_triple_matrix_uniform (F : TateLevelFrickeForms) :
    ∃ k : ℕ, ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 0 < B ∧
      ∀ (ρ : ℝ), 0 ≤ ρ → ρ ≤ 1/4 → ∀ (t : AbcTriple)
      (ξ : ProjectionChar (CurveResidueClasses F.bsdInvariants (freyCurve t))) (w : ℂ), w.re = -ρ →
      ∀ (u : ProjectionChar (CurveResidueClasses F.bsdInvariants (freyCurve t)) →
        ProjectionChar (CurveResidueClasses F.bsdInvariants (freyCurve t)) → ℂ) (U : ℝ), 0 ≤ U →
      (∀ α β, ‖u α β‖ ≤ U) →
      let A := fun (ψ : ProjectionChar (CurveResidueClasses F.bsdInvariants (freyCurve t)))
        (C : CurveResidueClasses F.bsdInvariants (freyCurve t)) =>
        jacobiReflectionEntry (2*curveAlgorithmicConductor (freyCurve t)).primeFactors ψ C w
      ‖wReflectionMatrix A (sReflectionMatrix ((F.paperReflectionClasses (freyCurve t)).entry w)
        (wReflectionMatrix A u)) 0 ξ‖ ≤
        B*(1+|w.im|)^k*(curveAlgorithmicConductor (freyCurve t):ℝ)^(1+4*ρ+δ)*U := by
  obtain ⟨kd,hD⟩ := jacobiReflectionEntry_left_uniform
  obtain ⟨ke,hE⟩ := frey_elliptic_reflection_entry_left_uniform F
  refine ⟨kd+kd+ke,fun δ hδ => ?_⟩
  let e := δ/6
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨K,hK,hg⟩ := curveResidueClasses_card_subpower he
  obtain ⟨R,hR,hr⟩ := hD e he
  obtain ⟨T,hT,ht⟩ := hE e he
  let R' := R*(2:ℝ)^(1/4+e)
  have hR' : 0 < R' := by dsimp [R']; positivity
  refine ⟨K^3*R'^2*T*2^15, by positivity, ?_⟩
  intro ρ hρ hρ' t ξ w hw u U hU hu
  let N := curveAlgorithmicConductor (freyCurve t)
  let H := 1+|w.im|
  let m := residueClassModulus F.bsdInvariants (freyCurve t)
  let A := fun (ψ : ProjectionChar (CurveResidueClasses F.bsdInvariants (freyCurve t)))
    (C : CurveResidueClasses F.bsdInvariants (freyCurve t)) => jacobiReflectionEntry (2*N).primeFactors ψ C w
  let a := R'*H^kd*(N:ℝ)^(ρ+e)
  let b := T*H^ke*(N:ℝ)^e
  let l := 1/2+ρ
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero _))
  have hH : 0 < H := by dsimp [H]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hl : 0 ≤ l := by dsimp [l]; linarith
  have hj (χ : ProjectionChar (UnitSquareClass m)) (C : UnitSquareClass m) :
      ‖A χ C‖ ≤ a*((squareClassDirichletCharacter χ).conductor:ℝ)^l := by
    have h := hr ρ hρ hρ' m (four_dvd_residueClassModulus _ _) (2*N) (by exact_mod_cast (show 0 < 2*(N:ℝ) by positivity)) χ C w hw
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) hN.le] at h
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by linarith : ρ+e ≤ 1/4+e)
    apply h.trans
    dsimp only [a,R',H,l]
    calc
      _ ≤ R*(1+|w.im|)^kd*((squareClassDirichletCharacter χ).conductor:ℝ)^(1/2+ρ)*
          ((2:ℝ)^(1/4+e)*(N:ℝ)^(ρ+e)) := by gcongr
      _ = _ := by ring
  have principal : squareClassDirichletCharacter (0 : ProjectionChar (UnitSquareClass m)) = 1 := by
    ext x
    rw [squareClassDirichletCharacter_apply_coe, MulChar.one_apply_coe, AddChar.zero_apply]
  let P := (2:ℝ)^15*(N:ℝ)^(1+2*ρ)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hbound := frey_left_triple_matrix_bound F t w A u ξ ha (mul_nonneg (mul_nonneg hb ha) hP)
    hU (fun C => by
      have H0 := hj 0 C
      rw [principal,DirichletCharacter.conductor_one,Nat.cast_one,Real.one_rpow,mul_one] at H0
      exact H0) hu (fun η χ hd C B => by
    let Q := (F.paperReflectionClasses (freyCurve t)).conductor η C
    let q := (squareClassDirichletCharacter χ).conductor
    have hQq : (Q:ℝ)*q ≤ (2:ℝ)^15*(N:ℝ)^2 := by
      have hNnat : 0 < N := Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero _)
      have hpos : 0 < 2^15*N^2 := by positivity
      exact_mod_cast Nat.le_of_dvd hpos
        (frey_reflection_level_mul_conductor_dvd F t η χ C hd)
    have hprod : (Q:ℝ)^l*(q:ℝ)^l ≤ P := by
      rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      apply (Real.rpow_le_rpow (by positivity) hQq hl).trans
      rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul hN.le]
      have hpow : ((2:ℝ)^15)^l ≤ (2:ℝ)^15 := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2:ℝ)^15)
          (by dsimp [l]; linarith : l ≤ 1)
      have hl' : (2:ℝ)*l = 1+2*ρ := by dsimp [l]; ring
      change _ ≤ (2:ℝ)^15*(N:ℝ)^(1+2*ρ)
      norm_num only [Nat.cast_ofNat] at *
      rw [hl']
      exact mul_le_mul_of_nonneg_right hpow (by positivity)
    have hell : ‖(F.paperReflectionClasses (freyCurve t)).entry w η C‖ ≤ b*(Q:ℝ)^l :=
      (ht ρ hρ hρ' t η C w hw).trans_eq (by dsimp only [b,Q,l,H]; ring)
    calc
      _ ≤ (b*(Q:ℝ)^l)*(a*(q:ℝ)^l) := mul_le_mul hell (hj χ B) (norm_nonneg _) (by positivity)
      _ = b*a*((Q:ℝ)^l*(q:ℝ)^l) := by ring
      _ ≤ _ := by gcongr)
  have hcard := hg F.bsdInvariants (freyCurve t)
  change (Fintype.card (CurveResidueClasses F.bsdInvariants (freyCurve t)):ℝ) ≤ K*(N:ℝ)^e at hcard
  change ‖wReflectionMatrix A (sReflectionMatrix ((F.paperReflectionClasses (freyCurve t)).entry w)
    (wReflectionMatrix A u)) 0 ξ‖ ≤ _
  let n := (Fintype.card (CurveResidueClasses F.bsdInvariants (freyCurve t)):ℝ)
  have hpow : n^3 ≤ (K*(N:ℝ)^e)^3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 3
  have hred : n^3*a*(b*a*P)*U ≤ (K*(N:ℝ)^e)^3*a*(b*a*P)*U :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpow ha) (mul_nonneg (mul_nonneg hb ha) hP)) hU
  have heq := collect_triple_powers (N:ℝ) H K R' T ρ e U hN kd ke
  rw [show 6*e = δ by dsimp [e]; ring] at heq
  change (K*(N:ℝ)^e)^3*a*(b*a*P)*U = K^3*R'^2*T*2^15*H^(kd+kd+ke)*(N:ℝ)^(1+4*ρ+δ)*U at heq
  apply le_trans hbound
  exact hred.trans_eq heq

end
end AbcLFunctions
