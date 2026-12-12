import AbcLFunctions.SmallAdjointTwistSupport
import AbcLFunctions.SectorConductorRatio
import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.Data.Rat.Squarefree

/-! The subpower estimate on a fixed rational j-fibre away from 0 and 1728. -/

namespace AbcLFunctions
open WeierstrassCurve
noncomputable section

local instance fixedJModelElliptic (E : RationalCurve) : E.val.IsElliptic := E.property

private theorem rational_squareclass {x : ℚ} (hx : x ≠ 0) :
    ∃ (r : ℚ) (d : ℤ), r ≠ 0 ∧ d ≠ 0 ∧ Squarefree d.natAbs ∧ x = r^2*(d:ℚ) := by
  obtain ⟨a,d,had,hd⟩ := exists_sq_mul_squarefree (x.num * (x.den:ℤ))
  have hden : (x.den:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have h : (a:ℚ)^2*(d:ℚ) = (x.num:ℚ)*(x.den:ℚ) := by exact_mod_cast had
  have he : x = ((a:ℚ)/x.den)^2*(d:ℚ) := by
    calc
      x = (x.num:ℚ)/x.den := x.num_div_den.symm
      _ = _ := by field_simp [hden]; nlinarith only [h]
  exact ⟨_,d,fun hz => hx (by simpa [hz] using he),hd.ne_zero,Int.squarefree_natAbs.mpr hd,he⟩

private theorem short_coefficients_nonzero (W : WeierstrassCurve ℚ) [W.IsElliptic] [W.IsShortNF]
    (h₀ : W.j ≠ 0) (h₁ : W.j ≠ 1728) : W.a₄ ≠ 0 ∧ W.a₆ ≠ 0 := by
  have hn : 4*W.a₄^3+27*W.a₆^2 ≠ 0 := by
    have h := W.Δ'.ne_zero
    rw [coe_Δ',Δ_of_isShortNF] at h
    exact right_ne_zero_of_mul h
  refine ⟨fun h => h₀ (by rw [j_of_isShortNF,h]; norm_num),fun h => h₁ ?_⟩
  rw [j_of_isShortNF,div_eq_iff hn,h]
  ring

/-- Over ℚ, two short equations with the same j away from 0 and 1728 differ by
a rational quadratic twist. Extracting its square part gives the integral twist. -/
private theorem short_models_twist (W V : WeierstrassCurve ℚ) [W.IsElliptic] [V.IsElliptic]
    [W.IsShortNF] [V.IsShortNF] (hj : W.j = V.j) (h₀ : W.j ≠ 0) (h₁ : W.j ≠ 1728) :
    ∃ (d : ℤ), d ≠ 0 ∧ Squarefree d.natAbs ∧ ∃ C : VariableChange ℚ, C • V = twistModel W d := by
  obtain ⟨ha,hb⟩ := short_coefficients_nonzero W h₀ h₁
  obtain ⟨hA,hB⟩ := short_coefficients_nonzero V (hj ▸ h₀) (hj ▸ h₁)
  have den (U : WeierstrassCurve ℚ) [U.IsElliptic] [U.IsShortNF] :
      4*U.a₄^3 + 27*U.a₆^2 ≠ 0 := by
    have h := U.Δ'.ne_zero
    rw [coe_Δ',Δ_of_isShortNF] at h
    exact right_ne_zero_of_mul h
  have hrel : W.a₄^3*V.a₆^2 = V.a₄^3*W.a₆^2 := by
    rw [j_of_isShortNF,j_of_isShortNF,div_eq_div_iff (den W) (den V)] at hj
    nlinarith only [hj]
  let t := V.a₆*W.a₄/(V.a₄*W.a₆)
  have ht : t ≠ 0 := div_ne_zero (mul_ne_zero hB ha) (mul_ne_zero hA hb)
  have h₄ : t^2*W.a₄ = V.a₄ := by
    dsimp only [t]
    field_simp [hA,hb]
    nlinarith only [hrel]
  have h₆ : t^3*W.a₆ = V.a₆ := by
    calc
      t^3*W.a₆ = t*W.a₆/W.a₄ * (t^2*W.a₄) := by field_simp [ha]
      _ = _ := by rw [h₄]; dsimp only [t]; field_simp [hA,ha,hb]
  obtain ⟨r,d,hr,hd,hs,he⟩ := rational_squareclass ht
  let C : VariableChange ℚ := ⟨Units.mk0 r hr,0,0,0⟩
  refine ⟨d,hd,hs,C,?_⟩
  ext <;> simp [C,twistModel,variableChange_def,a₂_of_isShortNF,← h₄,← h₆,he] <;> field_simp [hr]

private theorem same_conductor_of_change {E G : RationalCurve} (C : VariableChange ℚ)
    (he : C • E.val = G.val) : curveAlgorithmicConductor G = curveAlgorithmicConductor E := by
  rcases E with ⟨W,hW⟩
  rcases G with ⟨V,hV⟩
  change C • W = V at he
  subst V
  let _ : W.IsElliptic := hW
  exact congrArg Ideal.absNorm (algorithmicConductor_smul ℤ C W)

private theorem same_trace_of_change {E G : RationalCurve} (C : VariableChange ℚ)
    (he : C • E.val = G.val) (v : RationalEulerPlace) :
    E.val.LFunction (rationalPlacePrime v) = G.val.LFunction (rationalPlacePrime v) := by
  rw [rationalLFunction_prime,rationalLFunction_prime]
  congr 2
  unfold rationalPlacePolynomial
  rw [← he,← baseChange_smul_baseChange,localPolynomial_smul_of_elliptic]

/-- Lemma 3.3 for the entire family of rational curves with a prescribed
j-invariant distinct from 0 and 1728. The elliptic conductors are unbounded
in this family. The lower-bound constant may depend on j. -/
theorem TateLevelFrickeForms.residue_lower_fixed_j (F : TateLevelFrickeForms) (j : ℚ)
    (h₀ : j ≠ 0) (h₁ : j ≠ 1728) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ E : RationalCurve, E.val.j = j →
      c*(curveAlgorithmicConductor E:ℝ)^(-δ) ≤ F.incompleteAdjointResidue E := by
  let W := ofJ j
  let G : RationalCurve := ⟨W.toShortNF • W,inferInstanceAs ((ofJ j).toShortNF • (ofJ j)).IsElliptic⟩
  have hG : G.val.j = j := (variableChange_j W W.toShortNF).trans (ofJ_j j)
  let _ : G.val.IsShortNF := W.toShortNF_spec
  let K := curveAlgorithmicConductor G
  obtain ⟨c,hc,H⟩ := F.residue_lower_of_supported_trace_representative
    (K := K) (Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero G)) hδ
  refine ⟨c,hc,fun E hj => ?_⟩
  let V := E.val.toShortNF • E.val
  have hV : V.j = j := (variableChange_j E.val E.val.toShortNF).trans hj
  obtain ⟨d,hd,hs,C,hC⟩ := short_models_twist G.val V (hG.trans hV.symm)
    (fun h => h₀ (hG.symm.trans h)) (fun h => h₁ (hG.symm.trans h))
  let T := twistAt G d
  have he : (C * E.val.toShortNF) • E.val = T.val := by
    rw [mul_smul]
    change C • V = (twistAt G d).val
    rw [twistAt_of_ne_zero G hd]
    exact hC
  have hN := same_conductor_of_change (E := E) (G := T) _ he
  apply H E G (fun _ _ => id)
  intro p hp
  obtain ⟨v,hv⟩ := rationalPlacePrime_cover p p.property
  have hsupp := Nat.coprime_mul_iff_right.mp hp
  have hcop : p.val.Coprime (2*curveAlgorithmicConductor G) := hsupp.1
  have hgood : rationalPlaceGoodAt G v := (rationalPlaceGoodAt_iff_not_dvd_curveAlgorithmicConductor G v).mpr
    (hv ▸ (p.property.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_right.mp hcop).2))
  have hodd : rationalPlacePrime v ≠ 2 := by
    rw [hv]
    intro h
    exact p.property.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_right.mp hcop).1 (dvd_of_eq h)
  have hlocal := curveOggExponent_twistAt_at_good_odd G hd hs v hodd hgood
  rw [← curveAlgorithmicConductor_factorization _ (rationalPlacePrime_prime v),hv,hN,
    Nat.factorization_eq_zero_of_not_dvd (p.property.coprime_iff_not_dvd.mp hsupp.2)] at hlocal
  have hpd : p.val.Coprime d.natAbs := p.property.coprime_iff_not_dvd.mpr (fun h => by
    have := p.property.factorization_pos_of_dvd hs.ne_zero h
    omega)
  have htr := same_trace_of_change (E := E) (G := T) _ he v
  rw [hv] at htr
  rw [htr]
  exact quadraticTwist_trace_sq G hd hs hcop hpd

/-- A prescribed finite set of nonexceptional rational j-invariants shares
one constant, even when their quadratic twists have unbounded conductors. -/
theorem TateLevelFrickeForms.residue_lower_finite_j (F : TateLevelFrickeForms) (J : Finset ℚ)
    (h₀ : 0 ∉ J) (h₁ : 1728 ∉ J) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ E : RationalCurve, E.val.j ∈ J →
      c*(curveAlgorithmicConductor E:ℝ)^(-δ) ≤ F.incompleteAdjointResidue E := by
  induction J using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert j J hj ih =>
    obtain ⟨a,ha,hA⟩ := F.residue_lower_fixed_j j
      (fun h => h₀ (h ▸ Finset.mem_insert_self j J))
      (fun h => h₁ (h ▸ Finset.mem_insert_self j J)) hδ
    obtain ⟨b,hb,hB⟩ := ih (fun h => h₀ (Finset.mem_insert_of_mem h))
      (fun h => h₁ (Finset.mem_insert_of_mem h))
    refine ⟨min a b,lt_min ha hb,fun E h => ?_⟩
    rcases Finset.mem_insert.mp h with he | he
    · exact (mul_le_mul_of_nonneg_right (min_le_left a b) (by positivity)).trans (hA E he)
    · exact (mul_le_mul_of_nonneg_right (min_le_right a b) (by positivity)).trans (hB E he)

end
end AbcLFunctions
