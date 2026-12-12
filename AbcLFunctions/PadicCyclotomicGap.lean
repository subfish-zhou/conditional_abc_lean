import AbcLFunctions.PadicCyclotomicInertia
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.FieldTheory.Galois.Infinite

namespace AbcLFunctions
open Polynomial IntermediateField
noncomputable section
variable (p : ℕ) [Fact p.Prime]

private theorem padic_basis_coeff_integral {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → PadicAlgCl p) (hv : ∀ i, ‖v i‖ ≤ 1)
    (hsep : ∀ i j, i ≠ j → ‖v i-v j‖ = 1) (i : I) (n : ℕ) :
    ‖(Lagrange.basis Finset.univ v i).coeff n‖ ≤ 1 := by
  classical
  let A := padicAlgClIntegers p
  let a (j : I) : A := ⟨v j,show ‖v j‖₊ ≤ 1 from hv j⟩
  let d (j : I) : A := ⟨(v i-v j)⁻¹,by
    change ‖(v i-v j)⁻¹‖₊ ≤ 1
    by_cases he : i = j
    · simp [he]
    · exact_mod_cast (show ‖(v i-v j)⁻¹‖ ≤ 1 by rw [norm_inv,hsep _ _ he,inv_one])⟩
  let B : A[X] := ∏ j ∈ Finset.univ.erase i, C (d j) * (X-C (a j))
  have hmap : B.map A.subtype = Lagrange.basis Finset.univ v i := by
    simp [B,Lagrange.basis,Lagrange.basisDivisor,Polynomial.map_prod,a,d]
  rw [←hmap,coeff_map]
  exact (B.coeff n).property

/-- A single prime-to-p cyclotomic field over Qp has no norms strictly between 1/p and 1. -/
theorem padic_tame_cyclotomic_norm_gap {m : ℕ} (hm : 0 < m) (hpm : ¬p ∣ m)
    {ζ x : PadicAlgCl p} (hζ : ζ^m = 1) (hx : x ∈ ℚ_[p]⟮ζ⟯) (hsmall : ‖x‖ < 1) :
    ‖x‖ ≤ (p:ℝ)⁻¹ := by
  classical
  let K := PadicAlgCl p
  have hint := Algebra.IsIntegral.isIntegral (R := ℚ_[p]) ζ
  obtain ⟨f,hf,he⟩ := (adjoin.powerBasis hint).exists_eq_aeval (⟨x,hx⟩ : ℚ_[p]⟮ζ⟯)
  let P := f.map (algebraMap ℚ_[p] K)
  have heval : P.eval ζ = x := by
    have hh := congrArg Subtype.val he
    rw [adjoin.powerBasis_gen] at hh
    rw [eval_map_algebraMap]
    exact (aeval_algHom_apply (ℚ_[p]⟮ζ⟯).val (AdjoinSimple.gen ℚ_[p] ζ) f).trans hh.symm
  let I := (minpoly ℚ_[p] ζ).rootSet K
  let v (i : I) := i.val
  have hconj (i : I) : ∃ g : K ≃ₐ[ℚ_[p]] K, g ζ = v i := by
    exact ((isConjRoot_iff_mem_minpoly_rootSet hint).mpr i.property).symm.exists_algEquiv
  have hroot (i : I) : v i ^ m = 1 := by
    obtain ⟨g,hg⟩ := hconj i
    rw [←hg,←map_pow,hζ,map_one]
  have hv (i : I) : ‖v i‖ = 1 := padic_norm_root_of_unity p hm (hroot i)
  have hsep (i j : I) (h : i ≠ j) : ‖v i-v j‖ = 1 :=
    padic_tame_roots_separated p hm hpm (hroot i) (hroot j) (fun e => h (Subtype.ext e))
  have hnorm (i : I) : ‖P.eval (v i)‖ = ‖x‖ := by
    obtain ⟨g,hg⟩ := hconj i
    rw [←heval,←hg]
    change ‖(f.map _).eval _‖ = ‖(f.map _).eval _‖
    rw [eval_map_algebraMap,eval_map_algebraMap,aeval_algHom_apply]
    exact (spectralNorm_eq_of_equiv g _).symm
  have hdegree : P.degree < (Finset.univ : Finset I).card := by
    have hcard := Polynomial.card_rootSet_eq_natDegree (K := K)
      (Algebra.IsSeparable.isSeparable ℚ_[p] ζ) (IsAlgClosed.splits _)
    rw [Finset.card_univ]
    change _ < (Fintype.card ((minpoly ℚ_[p] ζ).rootSet K) : WithBot ℕ)
    rw [hcard]
    exact P.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (by
      simpa [P,adjoin.powerBasis_dim] using hf))
  have hcoef (n : ℕ) : ‖f.coeff n‖ ≤ (p:ℝ)⁻¹ := by
    have heq := Lagrange.eq_interpolate (f := P) (s := Finset.univ) (v := v)
      (Subtype.val_injective.injOn) hdegree
    have H : ‖P.coeff n‖ ≤ ‖x‖ := by
      conv_lhs => rw [heq,Lagrange.interpolate_apply,finsetSum_coeff]
      apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
      intro i _
      rw [coeff_C_mul,norm_mul,hnorm]
      exact mul_le_of_le_one_right (norm_nonneg _) (padic_basis_coeff_integral p v
        (fun j => (hv j).le) hsep i n)
    have H' : ‖f.coeff n‖ < 1 := by simpa [P] using H.trans_lt hsmall
    simpa using (Padic.norm_lt_pow_iff_norm_le_pow_sub_one (f.coeff n) 0).mp (by simpa using H')
  rw [←heval,eval_eq_sum_range]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro i _
  simpa [P,K,norm_mul,norm_pow,padic_norm_root_of_unity p hm hζ] using hcoef i

/-- The intermediate field obtained by adjoining every root of unity of order prime to p. -/
def padicTameRootsField : IntermediateField ℚ_[p] (PadicAlgCl p) :=
  IntermediateField.adjoin ℚ_[p] {ζ | ∃ m : ℕ, 0 < m ∧ ¬p ∣ m ∧ ζ^m = 1}

private theorem tame_cyclotomic_common {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {a b : PadicAlgCl p} (ha : a^m = 1) (hb : b^n = 1) :
    ∃ ζ : PadicAlgCl p, ζ^(m*n) = 1 ∧ ℚ_[p]⟮a⟯ ≤ ℚ_[p]⟮ζ⟯ ∧ ℚ_[p]⟮b⟯ ≤ ℚ_[p]⟮ζ⟯ := by
  have hmn := Nat.mul_pos hm hn
  have : NeZero (m*n) := ⟨hmn.ne'⟩
  have : NeZero ((m*n : ℕ) : PadicAlgCl p) := ⟨Nat.cast_ne_zero.mpr hmn.ne'⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl p) (m*n)
  have hsub (z : PadicAlgCl p) (h : z^(m*n) = 1) : ℚ_[p]⟮z⟯ ≤ ℚ_[p]⟮ζ⟯ := by
    obtain ⟨k,_,rfl⟩ := hζ.eq_pow_of_pow_eq_one h
    exact IntermediateField.adjoin_simple_le_iff.mpr (pow_mem (mem_adjoin_simple_self _ _) _)
  exact ⟨ζ,hζ.pow_eq_one,hsub a (by rw [pow_mul,ha,one_pow]),
    hsub b (by rw [Nat.mul_comm,pow_mul,hb,one_pow])⟩

/-- Every element of the infinite cyclotomic union belongs to a single prime-to-p cyclotomic
extension, so the finite-layer norm bound holds uniformly throughout the union. -/
theorem padic_tame_roots_field_norm_gap {x : PadicAlgCl p} (hx : x ∈ padicTameRootsField p)
    (hsmall : ‖x‖ < 1) : ‖x‖ ≤ (p:ℝ)⁻¹ := by
  let member (z : PadicAlgCl p) := ∃ (m : ℕ) (a : PadicAlgCl p),
    0 < m ∧ ¬p ∣ m ∧ a^m = 1 ∧ z ∈ ℚ_[p]⟮a⟯
  have join {x y : PadicAlgCl p} (hx : member x) (hy : member y)
      (f : PadicAlgCl p → PadicAlgCl p → PadicAlgCl p)
      (hf : ∀ L : IntermediateField ℚ_[p] (PadicAlgCl p), x ∈ L → y ∈ L → f x y ∈ L) :
      member (f x y) := by
    obtain ⟨m,a,hm,hpm,ha,hx⟩ := hx
    obtain ⟨n,b,hn,hpn,hb,hy⟩ := hy
    obtain ⟨ζ,hζ,ha',hb'⟩ := tame_cyclotomic_common p hm hn ha hb
    exact ⟨m*n,ζ,Nat.mul_pos hm hn,fun h => ((Fact.out : p.Prime).dvd_mul.mp h).elim hpm hpn,
      hζ,hf _ (ha' hx) (hb' hy)⟩
  have hmem : member x := by
    refine IntermediateField.adjoin_induction ℚ_[p] (motive := fun z _ => member z) ?_ ?_ ?_ ?_ ?_ hx
    · rintro a ⟨m,hm,hpm,ha⟩
      exact ⟨m,a,hm,hpm,ha,mem_adjoin_simple_self _ _⟩
    · intro a
      exact ⟨1,1,by decide,(Fact.out : p.Prime).not_dvd_one,one_pow _,IntermediateField.algebraMap_mem _ _⟩
    · intro a b _ _ ha hb
      exact join ha hb (·+·) (fun L => L.add_mem)
    · rintro a _ ⟨m,b,hm,hpm,hb,ha⟩
      exact ⟨m,b,hm,hpm,hb,inv_mem ha⟩
    · intro a b _ _ ha hb
      exact join ha hb (·*·) (fun L => L.mul_mem)
  obtain ⟨m,ζ,hm,hpm,hζ,hx'⟩ := hmem
  exact padic_tame_cyclotomic_norm_gap p hm hpm hζ hx' hsmall

end
end AbcLFunctions
