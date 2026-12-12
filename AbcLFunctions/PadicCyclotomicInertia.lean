import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.RingTheory.Valuation.RamificationGroup
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

namespace AbcLFunctions
open Polynomial IntermediateField
open scoped Pointwise
noncomputable section

variable (p : ℕ) [Fact p.Prime]

/-- Ring of integers in the algebraic closure of the local field. -/
abbrev padicAlgClIntegers := (PadicAlgCl.valued p).v.valuationSubring

private theorem residue_diff (a b : padicAlgClIntegers p) :
    IsLocalRing.residue _ a = IsLocalRing.residue _ b ↔ ‖(a.val-b.val)‖ < 1 := by
  rw [←sub_eq_zero,←map_sub,IsLocalRing.residue_eq_zero_iff,Valuation.mem_maximalIdeal_iff]
  rfl

private theorem residue_characteristic : CharP (IsLocalRing.ResidueField (padicAlgClIntegers p)) p := by
  apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
  rw [←map_natCast (IsLocalRing.residue (padicAlgClIntegers p)),IsLocalRing.residue_eq_zero_iff,
    Valuation.mem_maximalIdeal_iff]
  change Valued.v (p : PadicAlgCl p) < 1
  rw [PadicAlgCl.valuation_p]
  exact (div_lt_one (by exact_mod_cast (Fact.out : p.Prime).pos)).mpr
    (by exact_mod_cast (Fact.out : p.Prime).one_lt)

private theorem close_powers (x : PadicAlgCl p) (hx : ‖x‖ ≤ 1) :
    ∃ i j : ℕ, i < j ∧ ‖x^(p^i)-x^(p^j)‖ < 1 := by
  let E := ℚ_[p]⟮x⟯
  let z : E := IntermediateField.AdjoinSimple.gen ℚ_[p] x
  have : FiniteDimensional ℚ_[p] E := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) x)
  have : ProperSpace E := FiniteDimensional.proper ℚ_[p] E
  have hz : ‖z‖ ≤ 1 := hx
  obtain ⟨a,_,φ,hφ,ha⟩ := (isCompact_closedBall (0:E) 1).tendsto_subseq
    (x := fun n : ℕ => z^(p^n)) (fun n => by simpa [Metric.mem_closedBall,norm_pow] using
      (pow_le_one₀ (norm_nonneg z) hz : ‖z‖^(p^n) ≤ 1))
  obtain ⟨m,hm⟩ := Metric.cauchySeq_iff.mp ha.cauchySeq 1 zero_lt_one
  exact ⟨φ m,φ (m+1),hφ (Nat.lt_succ_self m),by
    change ‖z^(p^φ m)-z^(p^φ (m+1))‖ < 1
    simpa only [dist_eq_norm,Function.comp_apply] using hm m le_rfl (m+1) (by omega)⟩

/-- Each nonzero residue class has a representative of finite order prime to p. -/
theorem padicAlgCl_exists_tame_root_near (x : PadicAlgCl p) (hx : ‖x‖ = 1) :
    ∃ (m : ℕ) (ζ : PadicAlgCl p), 0 < m ∧ ¬p ∣ m ∧ ζ^m = 1 ∧ ‖x-ζ‖ < 1 := by
  classical
  let A := padicAlgClIntegers p
  let k := IsLocalRing.ResidueField A
  let z : A := ⟨x,show ‖x‖₊ ≤ 1 from hx.le⟩
  let a : k := IsLocalRing.residue A z
  have ha : a ≠ 0 := by
    intro he
    have h : ‖x-(0:PadicAlgCl p)‖ < 1 := (residue_diff p z 0).mp (he.trans (map_zero _).symm)
    simp [hx] at h
  have : CharP k p := residue_characteristic p
  obtain ⟨i,j,hij,hclose⟩ := close_powers p x hx.le
  have he : a^(p^i) = a^(p^j) := by
    simpa only [a, ←map_pow] using (residue_diff p (z^(p^i)) (z^(p^j))).mpr hclose
  let d := j-i
  have hd : 0 < d := by dsimp [d]; omega
  have hp := (Fact.out : Nat.Prime p)
  have hpd : 1 < p^d := one_lt_pow₀ hp.one_lt hd.ne'
  have hej : j = d+i := by dsimp [d]; omega
  rw [hej,pow_add,pow_mul] at he
  have hh : a = a^(p^d) := iterateFrobenius_inj k p i he
  let m := p^d-1
  have hm : 0 < m := by dsimp [m]; omega
  have hpm : ¬p ∣ m := by
    intro h
    have hdiv : p ∣ p^d := dvd_pow_self p hd.ne'
    have h1 := Nat.dvd_sub hdiv h
    exact hp.not_dvd_one (by convert h1 using 1; dsimp [m]; omega)
  have ham : a^m = 1 := by
    have hd' : p^d = m+1 := by dsimp [m]; omega
    rw [hd',pow_succ] at hh
    exact mul_right_cancel₀ ha ((hh.symm.trans (one_mul a).symm))
  have hclose' : ‖x^m-1‖ < 1 := (residue_diff p (z^m) 1).mp (by simpa [a] using ham)
  have : NeZero (m : PadicAlgCl p) := ⟨Nat.cast_ne_zero.mpr hm.ne'⟩
  obtain ⟨η,hη⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl p) m
  have hprod := congrArg (eval x) (X_pow_sub_one_eq_prod hm hη)
  simp only [eval_sub,eval_pow,eval_X,eval_one,eval_prod,eval_C] at hprod
  rw [hprod,norm_prod] at hclose'
  by_contra! h
  exact hclose'.not_ge (Finset.one_le_prod₀ fun ζ hζ => h m ζ hm hpm
    ((mem_nthRootsFinset hm 1).mp hζ))


/-- Every local Galois automorphism preserves the unique p-adic valuation ring. -/
def padicDecompositionElement (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    (padicAlgClIntegers p).decompositionSubgroup ℚ_[p] := by
  refine ⟨g,MulAction.mem_stabilizer_iff.mpr ?_⟩
  ext x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  change ‖g.symm x‖₊ ≤ 1 ↔ ‖x‖₊ ≤ 1
  have hn := spectralNorm_eq_of_equiv g.symm x
  change ‖x‖ = ‖g.symm x‖ at hn
  exact_mod_cast (show ‖g.symm x‖ ≤ 1 ↔ ‖x‖ ≤ 1 by rw [hn])

/-- Fixing the prime-to-p roots of unity forces membership in the absolute
inertia subgroup defined by the action on the residue field. -/
theorem padic_inertia_of_fixes_tame_roots
    (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (h : ∀ (m : ℕ) (ζ : PadicAlgCl p), 0 < m → ¬p ∣ m → ζ^m = 1 → g ζ = ζ) :
    padicDecompositionElement p g ∈ (padicAlgClIntegers p).inertiaSubgroup ℚ_[p] := by
  apply (ValuationSubring.mem_inertiaSubgroup_iff ..).mpr
  intro z
  apply (residue_diff p _ _).mpr
  change ‖g z.val-z.val‖ < 1
  have norm_g (a : PadicAlgCl p) : ‖g a‖ = ‖a‖ := (spectralNorm_eq_of_equiv g a).symm
  have hz : ‖z.val‖ ≤ 1 := z.property
  rcases hz.lt_or_eq with hz | hz
  · simpa [sub_eq_add_neg,norm_g,norm_neg] using
      (lt_of_le_of_lt (PadicAlgCl.isNonarchimedean p (g z.val) (-z.val))
        (max_lt (by rwa [norm_g]) (by rwa [norm_neg])))
  · obtain ⟨m,ζ,hm,hp,hζ,hclose⟩ := padicAlgCl_exists_tame_root_near p z.val hz
    have hf := h m ζ hm hp hζ
    calc ‖g z.val-z.val‖ = ‖g (z.val-ζ)+(ζ-z.val)‖ := by rw [map_sub,hf]; congr 1; abel
      _ ≤ _ := PadicAlgCl.isNonarchimedean p _ _
      _ < 1 := max_lt (by rwa [norm_g]) (by rwa [norm_sub_rev])

theorem padic_norm_root_of_unity {m : ℕ} (hm : 0 < m) {x : PadicAlgCl p}
    (hx : x^m = 1) : ‖x‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').mp (by rw [←norm_pow,hx,norm_one])

/-- Distinct roots of unity of order dividing a prime-to-p integer have distance one. -/
theorem padic_tame_roots_separated {m : ℕ} (hm : 0 < m) (hpm : ¬p ∣ m)
    {x y : PadicAlgCl p} (hx : x^m = 1) (hy : y^m = 1) (hne : x ≠ y) : ‖x-y‖ = 1 := by
  have hnx := padic_norm_root_of_unity p hm hx
  have hny := padic_norm_root_of_unity p hm hy
  have hle : ‖x-y‖ ≤ 1 := by simpa [sub_eq_add_neg,hnx,hny] using PadicAlgCl.isNonarchimedean p x (-y)
  apply le_antisymm hle
  by_contra! hc
  let A := padicAlgClIntegers p
  let k := IsLocalRing.ResidueField A
  let X : A := ⟨x,show ‖x‖₊ ≤ 1 from hnx.le⟩
  let Y : A := ⟨y,show ‖y‖₊ ≤ 1 from hny.le⟩
  let r := IsLocalRing.residue A
  have hr : r X = r Y := (residue_diff p _ _).mpr hc
  have hsum : ∑ i ∈ Finset.range m, X^i * Y^(m-1-i) = 0 := by
    apply (mul_eq_zero.mp ((geom_sum₂_mul X Y m).trans ?_)).resolve_right
      (sub_ne_zero.mpr (fun e => hne (congrArg Subtype.val e)))
    exact Subtype.ext (sub_eq_zero.mpr (hx.trans hy.symm))
  have h0 : r Y ≠ 0 := fun h => by
    have H := (residue_diff p Y 0).mp (h.trans (map_zero _).symm)
    change ‖y-0‖ < 1 at H
    simp [hny] at H
  have : CharP k p := residue_characteristic p
  have herr := congrArg r hsum
  simp only [map_sum,map_mul,map_pow,map_zero,hr,geom_sum₂_self] at herr
  exact (mul_ne_zero ((CharP.cast_eq_zero_iff k p m).not.mpr hpm)
    (pow_ne_zero _ h0)) herr

end
end AbcLFunctions
