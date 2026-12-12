import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion

namespace AbcLFunctions
noncomputable section
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [IsAlgClosed K]

/-- The x-coordinate doubling map on y² = x(x − A)(x − B) away from its
three two-torsion abscissas. -/
def splitCubicDoubleX (A B x : K) : K := (x^2 - A*B)^2 / (4*x*(x-A)*(x-B))

omit [IsAlgClosed K] in
private theorem signedRoot {r s : K} (he : ‖r‖ = ‖s‖) (h₂ : ‖(2:K)‖ = 1) :
    ∃ t : K, t^2 = s^2 ∧ ‖r+t‖ = ‖r‖ := by
  by_cases h : ‖r+s‖ = ‖r‖
  · exact ⟨s,rfl,h⟩
  have ha : ‖r+s‖ < ‖r‖ := lt_of_le_of_ne
    ((IsUltrametricDist.norm_add_le_max r s).trans_eq (by rw [he,max_self])) h
  refine ⟨-s,by ring,le_antisymm
    ((IsUltrametricDist.norm_add_le_max r (-s)).trans_eq (by rw [norm_neg,he,max_self])) ?_⟩
  have hb := IsUltrametricDist.norm_add_le_max (r+s) (r+(-s))
  rw [show r+s+(r+(-s)) = 2*r by ring,norm_mul,h₂,one_mul] at hb
  exact (le_max_iff.mp hb).resolve_left ha.not_ge

private theorem halfCoordinate {A B x : K} (hA : ‖A‖ < ‖x‖) (hx : ‖x‖ < 1)
    (hB : ‖B‖ = 1) (h₂ : ‖(2:K)‖ = 1) :
    ∃ q, splitCubicDoubleX A B q = x ∧ ‖q‖ ^ 2 = ‖x‖ := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq x (by decide : 0 < 2)
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (x-A) (by decide : 0 < 2)
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (x-B) (by decide : 0 < 2)
  have hrn : ‖r‖^2 = ‖x‖ := by rw [←norm_pow,hr]
  have htn : ‖t‖^2 = ‖x‖ := by
    rw [← norm_pow,ht,sub_eq_add_neg,IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (by rw [norm_neg]; exact hA.ne'),norm_neg,max_eq_left hA.le]
  obtain ⟨s,hs,hplus⟩ := signedRoot (r := r) (s := t) (by nlinarith [norm_nonneg r,norm_nonneg t]) h₂
  have hun : ‖u‖^2 = 1 := by
    rw [← norm_pow,hu,sub_eq_add_neg,IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (by rw [norm_neg,hB]; exact hx.ne),norm_neg,hB,max_eq_right hx.le]
  have hu₁ : ‖u‖ = 1 := by nlinarith [norm_nonneg u]
  have hr₁ : ‖r‖ < 1 := by nlinarith [norm_nonneg r]
  have hru : ‖r+u‖ = 1 := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hu₁]; exact hr₁.ne),hu₁,max_eq_right hr₁.le]
  let q := (r+s)*(r+u)
  have hq : ‖q‖ = ‖r‖ := by rw [show q = _ from rfl,norm_mul,hplus,hru,mul_one]
  have hqnorm : ‖q‖^2 = ‖x‖ := by rw [hq,hrn]
  have hx₀ : 0 < ‖x‖ := (norm_nonneg A).trans_lt hA
  have hqA : ‖A‖ < ‖q‖ := by nlinarith [norm_nonneg q, hq.trans_lt hr₁]
  have hq₀ : q ≠ 0 := norm_pos_iff.mp ((norm_nonneg A).trans_lt hqA)
  have hqa : q - A ≠ 0 := sub_ne_zero.mpr (fun h => hqA.ne (congrArg norm h.symm))
  have hqb : q - B ≠ 0 := sub_ne_zero.mpr (fun h => (hq.trans_lt hr₁).ne ((congrArg norm h).trans hB))
  have htwo : (2:K) ≠ 0 := norm_pos_iff.mp (h₂.symm ▸ zero_lt_one)
  have hfour : (4:K) ≠ 0 := by rw [show (4:K)=2^2 by ring]; exact pow_ne_zero _ htwo
  refine ⟨q,(div_eq_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hfour hq₀) hqa) hqb)).mpr ?_,hqnorm⟩
  have hArep : A = r^2-s^2 := by linear_combination hs + ht - hr
  have hBrep : B = r^2-u^2 := by linear_combination hu - hr
  rw [hArep,hBrep,← hr]
  dsimp only [q]
  ring

/-- Begin with the order-two abscissa zero. At the nth halving one can
choose a preimage whose norm raised to 2^(n+1) is the distance of the two
colliding roots. The residue characteristic only has to differ from two. -/
theorem splitCubic_division_coordinates (A B : K) (hA₀ : 0 < ‖A‖) (hA : ‖A‖ < 1)
    (hB : ‖B‖ = 1) (h₂ : ‖(2:K)‖ = 1) (n : ℕ) :
    ∃ x : K, (splitCubicDoubleX A B)^[n+1] x = 0 ∧ ‖A‖ < ‖x‖ ∧ ‖x‖ < 1 ∧
      ‖x‖ ^ (2^(n+1)) = ‖A‖ := by
  induction n with
  | zero =>
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (A*B) (by decide : 0 < 2)
    have he : ‖x‖^2 = ‖A‖ := by rw [← norm_pow,hx,norm_mul,hB,mul_one]
    have hx₁ : ‖x‖ < 1 := by nlinarith [norm_nonneg x]
    refine ⟨x,?_,by nlinarith [norm_nonneg x],hx₁,by simpa using he⟩
    simp [splitCubicDoubleX,hx]
  | succ n ih =>
    obtain ⟨x,hx,ha,h₁,he⟩ := ih
    obtain ⟨q,hq,hn⟩ := halfCoordinate ha h₁ hB h₂
    have hq₁ : ‖q‖ < 1 := by nlinarith [norm_nonneg q]
    refine ⟨q,?_,by nlinarith [norm_nonneg q],hq₁,?_⟩
    · rw [Function.iterate_succ_apply,hq,hx]
    · rw [pow_succ 2 (n+1),Nat.mul_comm, pow_mul,hn,he]

/-- The split cubic after translating one of its two colliding roots to zero. -/
def splitCubicModel (A B : K) : WeierstrassCurve K := ⟨0,-(A+B),0,A*B,0⟩

omit [IsAlgClosed K] [IsUltrametricDist K] in
private theorem splitCubic_equation {A B x y : K} :
    (splitCubicModel A B).toAffine.Equation x y ↔ y^2 = x*(x-A)*(x-B) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  change y^2 + 0*x*y + 0*y = x^3 + -(A+B)*x^2 + (A*B)*x+0 ↔ _
  ring_nf

variable [DecidableEq K]
open WeierstrassCurve.Affine

omit [IsAlgClosed K] [IsUltrametricDist K] in
private theorem xCoord_double_splitCubic (A B : K) (h₂ : (2:K) ≠ 0)
    (P : (splitCubicModel A B).toAffine.Point) :
    (2 • P).xCoord = splitCubicDoubleX A B P.xCoord := by
  cases P with
  | zero => change (2 • (0 : (splitCubicModel A B).toAffine.Point)).xCoord = splitCubicDoubleX A B 0
            simp [splitCubicDoubleX]
  | some x y h =>
    have hy := splitCubic_equation.mp h.1
    let W := (splitCubicModel A B).toAffine
    have hψ : W.polynomialY.evalEval x y = 2*y := by
      simp [W,splitCubicModel,evalEval_polynomialY]
    have hψ₀ : W.polynomialY.evalEval 0 0 = 0 := by simp [W,splitCubicModel]
    have hT : W.Equation 0 0 := splitCubic_equation.mpr (by ring)
    rw [two_nsmul,Point.xCoord_some]
    by_cases hz : y = 0
    · have hzero := (Point.some_add_self_eq_zero_iff h).mpr (hψ.trans (by rw [hz,mul_zero]))
      rw [hzero,Point.xCoord_zero]
      have hden : 4*x*(x-A)*(x-B) = 0 := by rw [hz] at hy; linear_combination -4*hy
      simp [splitCubicDoubleX,hden]
    · have hmul := Point.xCoord_add_self_sub_mul_sq hT hψ₀ h (hψ ▸ mul_ne_zero h₂ hz)
      have hX : W.polynomialX.evalEval 0 0 = -(A*B) := by simp [W,splitCubicModel]
      rw [hψ,hX,sub_zero,← sub_eq_add_neg] at hmul
      have hden : 4*x*(x-A)*(x-B) = (2*y)^2 := by linear_combination -4*hy
      unfold splitCubicDoubleX
      rw [hden]
      exact (eq_div_iff (pow_ne_zero _ (mul_ne_zero h₂ hz))).mpr (by simpa only [sub_zero] using hmul)

/-- The division coordinates are realized by actual geometric 2-power
torsion points on the specified Weierstrass model. -/
theorem splitCubic_twoPowerTorsion_norm (A B : K) (hA₀ : 0 < ‖A‖) (hA : ‖A‖ < 1)
    (hB : ‖B‖ = 1) (h₂ : ‖(2:K)‖ = 1) (n : ℕ) :
    ∃ P : (splitCubicModel A B).toAffine.Point,
      (2^(n+2) : ℕ) • P = 0 ∧ ‖A‖ < ‖P.xCoord‖ ∧ ‖P.xCoord‖ < 1 ∧
      ‖P.xCoord‖^(2^(n+1)) = ‖A‖ := by
  obtain ⟨x,hd,hax,hx₁,hpow⟩ := splitCubic_division_coordinates A B hA₀ hA hB h₂ n
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x*(x-A)*(x-B)) (by decide : 0 < 2)
  have hx : x ≠ 0 := norm_pos_iff.mp (hA₀.trans hax)
  have hxA : x-A ≠ 0 := sub_ne_zero.mpr (fun h => hax.ne (congrArg norm h.symm))
  have hxB : x-B ≠ 0 := sub_ne_zero.mpr (fun h => hx₁.ne ((congrArg norm h).trans hB))
  have hy₀ : y ≠ 0 := fun h => (mul_ne_zero (mul_ne_zero hx hxA) hxB) (by rw [←hy,h]; simp)
  have htwo : (2:K) ≠ 0 := norm_pos_iff.mp (h₂.symm ▸ zero_lt_one)
  have hns : (splitCubicModel A B).toAffine.Nonsingular x y := by
    apply (nonsingular_iff' ..).mpr ⟨splitCubic_equation.mpr hy,Or.inr ?_⟩
    simpa [splitCubicModel] using mul_ne_zero htwo hy₀
  let P := Point.some x y hns
  refine ⟨P,?_,hax,hx₁,hpow⟩
  have hi (m : ℕ) : ((2^m:ℕ) • P).xCoord = (splitCubicDoubleX A B)^[m] x := by
    induction m with
    | zero => simp [P]
    | succ m hm => rw [pow_succ',mul_smul,xCoord_double_splitCubic A B htwo,hm,Function.iterate_succ_apply']
  have hxz := (hi (n+1)).trans hd
  rw [pow_succ',mul_smul,two_nsmul]
  generalize (2^(n+1) : ℕ) • P = R at hxz ⊢
  cases R with
  | zero => exact zero_add _
  | some z w h =>
    change z = 0 at hxz
    subst z
    have he := splitCubic_equation.mp h.1
    have hw : w = 0 := by simpa using he
    apply (Point.some_add_self_eq_zero_iff h).mpr
    simp [hw,evalEval_polynomialY,splitCubicModel]

/-- No fixed discrete subgroup of positive real numbers contains the norms
of all nonzero two-power torsion abscissas. -/
theorem splitCubic_torsion_near_unit (A B : K) (hA₀ : 0 < ‖A‖) (hA : ‖A‖ < 1)
    (hB : ‖B‖ = 1) (h₂ : ‖(2:K)‖ = 1) {b : ℝ} (hb : 0 ≤ b) (hb₁ : b < 1) :
    ∃ (n : ℕ) (P : (splitCubicModel A B).toAffine.Point), (2^n : ℕ) • P = 0 ∧
      b < ‖P.xCoord‖ ∧ ‖P.xCoord‖ < 1 := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hA₀ hb₁
  obtain ⟨P,hP,_,hx,hpow⟩ := splitCubic_twoPowerTorsion_norm A B hA₀ hA hB h₂ n
  refine ⟨n+2,P,hP,?_,hx⟩
  by_contra! h
  have hk : n ≤ 2^(n+1) := (Nat.lt_two_pow_self (n := n+1)).le.trans' (by omega)
  exact hn.not_ge ((hpow ▸ pow_le_pow_left₀ (norm_nonneg _) h (2^(n+1))).trans
    (pow_le_pow_of_le_one hb hb₁.le hk))

end
end AbcLFunctions
