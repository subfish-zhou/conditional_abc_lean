import AbcLFunctions.PrimeAdicTate
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
import Mathlib.RingTheory.TensorProduct.Finite

namespace AbcLFunctions
open WeierstrassCurve Affine
noncomputable section

/-- Every geometric point killed by q^n lifts to a compatible sequence of all levels. -/
theorem primeAdicTateModule_lift {q : ℕ} [Fact q.Prime] {K : Type*} [Field K] [CharZero K] [IsSepClosed K]
    [DecidableEq K] (W : Affine K) [W.IsElliptic] (n : ℕ) (P : W.Point)
    (hP : (q^n : ℕ) • P = 0) : ∃ s : primeAdicTateModule q W.Point, s.val n = P := by
  classical
  let T := {Q : W.Point // ∃ m : ℕ, (q^m : ℕ) • Q = 0}
  have divisionPoint (Q : T) : ∃ R : T, q • R.val = Q.val := by
    obtain ⟨m,hm⟩ := Q.property
    have hm' : (q^(m+1) : ℤ) • Q.val = 0 := by
      exact_mod_cast (show (q^(m+1) : ℕ) • Q.val = 0 by rw [pow_succ',mul_smul,hm,smul_zero])
    obtain ⟨S,hS⟩ := W.exists_point_zsmul_eq_of_zsmul_eq_zero
      (n := (q:ℤ)^(m+1)) (by push_cast; exact pow_ne_zero _ (by exact_mod_cast (Fact.out : q.Prime).ne_zero)) hm'
    have h : (q^(m+1) : ℕ) • S = Q.val := by exact_mod_cast hS
    let R := (q^m : ℕ) • S
    have hR : q • R = Q.val := by simpa [R,pow_succ',mul_smul] using h
    exact ⟨⟨R,m+1,by rw [pow_succ,mul_smul,hR,hm]⟩,hR⟩
  let liftPoint (Q : T) := (divisionPoint Q).choose
  let T₀ : T := ⟨P,n,hP⟩
  let tail (k : ℕ) : W.Point := ((liftPoint^[k]) T₀).val
  have tail_zero : tail 0 = P := rfl
  have tail_succ (k : ℕ) : q • tail (k+1) = tail k := by
    simp only [tail,Function.iterate_succ_apply']
    exact (divisionPoint _).choose_spec
  let s (j : ℕ) := if j ≤ n then (q^(n-j) : ℕ) • P else tail (j-n)
  refine ⟨⟨s,?_,?_⟩,by simp [s]⟩
  · simpa [s] using hP
  · intro j
    by_cases hj : j < n
    · have hi : n-j = (n-(j+1))+1 := by omega
      simp only [s,ite_eq_left (by omega : j+1 ≤ n),ite_eq_left hj.le,hi,pow_succ',mul_smul]
    · by_cases he : j = n
      · subst j
        simpa [s,tail_zero] using tail_succ 0
      · have hj' : j+1-n = (j-n)+1 := by omega
        simp only [s,ite_eq_right (by omega : ¬ j+1 ≤ n),ite_eq_right (by omega : ¬ j ≤ n),hj',tail_succ]


variable {q : ℕ} [Fact q.Prime] {A : Type*} [AddCommGroup A]

omit [Fact q.Prime] in
private theorem tate_split_of_level_one (u v : primeAdicTateModule q A)
    (h : ∀ s : primeAdicTateModule q A, ∃ a b : ℕ, s.val 1 = a • u.val 1 + b • v.val 1)
    (s : primeAdicTateModule q A) :
    ∃ (a b : ℕ) (z : primeAdicTateModule q A), s = a • u + b • v + q • z := by
  obtain ⟨a,b,hab⟩ := h s
  let t := s-(a • u+b • v)
  have h₁ : t.val 1 = 0 := sub_eq_zero.mpr hab
  let z : primeAdicTateModule q A := ⟨fun j => t.val (j+1),h₁,fun j => t.property.2 (j+1)⟩
  have he : q • z = t := Subtype.ext (funext (fun j => t.property.2 j))
  exact ⟨a,b,z,by rw [he]; dsimp [t]; abel⟩

private theorem padic_partial_sums_lift (digits : ℕ → ℕ) :
    ∃ a : ℤ_[q], ∀ n, PadicInt.toZModPow n a = ((∑ i ∈ Finset.range n, q^i*digits i : ℕ) : ZMod (q^n)) := by
  let f (n : ℕ) : ℤ := ∑ i ∈ Finset.range n, (q:ℤ)^i*digits i
  have hc (i : ℕ) : (q:ℤ)^i ∣ f (i+1)-f i := by simp [f,Finset.sum_range_succ]
  refine ⟨PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub f q hc),fun n => ?_⟩
  rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub f q hc n]
  simp [f]

private theorem level_smul_of_residue (s : primeAdicTateModule q A) (j : ℕ) (a : ℤ_[q]) (n : ℕ)
    (h : PadicInt.toZModPow j a = (n : ZMod (q^j))) : (a • s).val j = n • s.val j := by
  change (PadicInt.toZModPow j a).val • s.val j = n • s.val j
  apply nsmul_eq_nsmul_iff_modEq.mpr
  apply Nat.ModEq.of_dvd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (primeAdicTateModule_killed s j))
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp ((ZMod.natCast_zmod_val _).trans h)

/-- Lifts of two generators at the first level generate the entire inverse limit
over the q-adic integers. The coefficients are limits of compatible q-adic expansions. -/
theorem primeAdicTate_generated_of_level_one (u v : primeAdicTateModule q A)
    (h : ∀ s : primeAdicTateModule q A, ∃ a b : ℕ, s.val 1 = a • u.val 1 + b • v.val 1) :
    ∀ s : primeAdicTateModule q A, ∃ a b : ℤ_[q], s = a • u + b • v := by
  classical
  choose d e rest he using tate_split_of_level_one u v h
  intro s
  let r (n : ℕ) := rest^[n] s
  let D (n : ℕ) := ∑ i ∈ Finset.range n, q^i*d (r i)
  let E (n : ℕ) := ∑ i ∈ Finset.range n, q^i*e (r i)
  have hr (n : ℕ) : r (n+1) = rest (r n) := Function.iterate_succ_apply' rest n s
  have approx (n : ℕ) : s = D n • u + E n • v + (q^n:ℕ) • r n := by
    induction n with
    | zero => simp [D,E,r]
    | succ n ih =>
      calc s = D n • u + E n • v + (q^n:ℕ) • r n := ih
        _ = _ := by
          nth_rw 1 [he (r n)]
          simp only [D,E,Finset.sum_range_succ,add_nsmul,mul_nsmul',nsmul_add,hr,pow_succ]
          abel
  obtain ⟨a,ha⟩ := padic_partial_sums_lift (q := q) fun i => d (r i)
  obtain ⟨b,hb⟩ := padic_partial_sums_lift (q := q) fun i => e (r i)
  refine ⟨a,b,Subtype.ext (funext (fun j => ?_))⟩
  change s.val j = (a • u).val j+(b • v).val j
  rw [level_smul_of_residue u j a (D j) (ha j),level_smul_of_residue v j b (E j) (hb j)]
  have hj := congrArg (fun z : primeAdicTateModule q A => z.val j) (approx j)
  change s.val j = D j • u.val j + E j • v.val j + (q^j:ℕ) • (r j).val j at hj
  simpa only [primeAdicTateModule_killed,add_zero] using hj

open WeierstrassCurve Affine

open Classical in
/-- The q-adic Tate module of an elliptic curve over a separably closed
field of characteristic zero is generated by two elements. -/
theorem elliptic_primeAdicTate_two_generators {K : Type*} [Field K] [CharZero K] [IsSepClosed K]
    (W : WeierstrassCurve K) [W.IsElliptic] :
    ∃ u v : primeAdicTateModule q W.toAffine.Point,
      ∀ s : primeAdicTateModule q W.toAffine.Point, ∃ a b : ℤ_[q], s = a • u+b • v := by
  classical
  obtain ⟨e⟩ := W.torsion_addEquiv_prod q (by exact_mod_cast (Fact.out : q.Prime).ne_zero)
  let U := e.symm (1,0)
  let V := e.symm (0,1)
  have ht (P : AddSubgroup.torsionBy W.toAffine.Point (q:ℤ)) : q • P.val = 0 := by
    exact_mod_cast (Submodule.mem_torsionBy_iff _ _).mp P.property
  obtain ⟨u,hu⟩ := primeAdicTateModule_lift W.toAffine 1 U.val (by simpa using ht U)
  obtain ⟨v,hv⟩ := primeAdicTateModule_lift W.toAffine 1 V.val (by simpa using ht V)
  refine ⟨u,v,primeAdicTate_generated_of_level_one u v ?_⟩
  intro s
  let P : AddSubgroup.torsionBy W.toAffine.Point (q:ℤ) := ⟨s.val 1,by
    apply (Submodule.mem_torsionBy_iff _ _).mpr
    exact_mod_cast (show q • s.val 1 = 0 by simpa using primeAdicTateModule_killed s 1)⟩
  let a := (e P).1
  let b := (e P).2
  refine ⟨a.val,b.val,?_⟩
  rw [hu,hv]
  have hp : P = a.val • U + b.val • V := by
    apply e.injective
    simp only [map_add,map_nsmul,U,V,AddEquiv.apply_symm_apply]
    ext <;> simp [nsmul_eq_mul,a,b]
  exact congrArg Subtype.val hp

end
end AbcLFunctions
