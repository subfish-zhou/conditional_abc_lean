import AbcLFunctions.FreyTorsionRamification
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed

namespace AbcLFunctions

/-- The inverse limit of the geometric two-power torsion subgroups under doubling. -/
def twoAdicTateModule (A : Type*) [AddCommGroup A] : AddSubgroup (ℕ → A) where
  carrier := {s | s 0 = 0 ∧ ∀ j, 2 • s (j+1) = s j}
  zero_mem' := by simp
  add_mem' := by
    rintro s t ⟨hs,h⟩ ⟨ht,h'⟩
    exact ⟨by simp [hs,ht], fun j => by simp [h,h']⟩
  neg_mem' := by
    rintro s ⟨hs,h⟩
    exact ⟨by simp [hs], fun j => by simp [h]⟩

theorem twoAdicTateModule_killed {A : Type*} [AddCommGroup A]
    (s : twoAdicTateModule A) (n : ℕ) : (2^n : ℕ) • s.val n = 0 := by
  induction n with
  | zero => simpa using s.property.1
  | succ j h => rw [pow_succ,mul_smul,s.property.2 j,h]

/-- An additive map acts componentwise on the Tate module. -/
def twoAdicTateMap {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :
    twoAdicTateModule A →+ twoAdicTateModule B where
  toFun s := ⟨fun j => f (s.val j),by
    exact ⟨by simp only [s.property.1,map_zero], fun j => by rw [←map_nsmul,s.property.2 j]⟩⟩
  map_zero' := by ext j; exact map_zero f
  map_add' x y := by ext j; exact map_add f _ _

open WeierstrassCurve WeierstrassCurve.Affine

/-- Every geometric point killed by 2^n lifts to a compatible sequence of all levels. -/
theorem twoAdicTateModule_lift {K : Type*} [Field K] [CharZero K] [IsSepClosed K]
    [DecidableEq K] (W : Affine K) [W.IsElliptic] (n : ℕ) (P : W.Point)
    (hP : (2^n : ℕ) • P = 0) : ∃ s : twoAdicTateModule W.Point, s.val n = P := by
  classical
  let T := {Q : W.Point // ∃ m : ℕ, (2^m : ℕ) • Q = 0}
  have half (Q : T) : ∃ R : T, 2 • R.val = Q.val := by
    obtain ⟨m,hm⟩ := Q.property
    have hm' : (2^(m+1) : ℤ) • Q.val = 0 := by
      exact_mod_cast (show (2^(m+1) : ℕ) • Q.val = 0 by rw [pow_succ',mul_smul,hm,smul_zero])
    obtain ⟨S,hS⟩ := W.exists_point_zsmul_eq_of_zsmul_eq_zero
      (n := (2:ℤ)^(m+1)) (by push_cast; exact pow_ne_zero _ (by norm_num)) hm'
    have h : (2^(m+1) : ℕ) • S = Q.val := by exact_mod_cast hS
    let R := (2^m : ℕ) • S
    have hR : 2 • R = Q.val := by simpa [R,pow_succ',mul_smul] using h
    exact ⟨⟨R,m+1,by rw [pow_succ,mul_smul,hR,hm]⟩,hR⟩
  let liftHalf (Q : T) := (half Q).choose
  let T₀ : T := ⟨P,n,hP⟩
  let tail (k : ℕ) : W.Point := ((liftHalf^[k]) T₀).val
  have tail_zero : tail 0 = P := rfl
  have tail_succ (k : ℕ) : 2 • tail (k+1) = tail k := by
    simp only [tail,Function.iterate_succ_apply']
    exact (half _).choose_spec
  let s (j : ℕ) := if j ≤ n then (2^(n-j) : ℕ) • P else tail (j-n)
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

open Classical in
/-- At an odd bad prime, some automorphism fixing any intermediate field with
a norm gap moves an actual vector of the Frey Tate module modulo both signs. -/
theorem frey_twoAdicTate_galois_nonscalar (t : AbcTriple) (p : ℕ) [Fact p.Prime]
    (hp₂ : p ≠ 2) (hbad : p ∣ t.a*t.b*t.c)
    (U : IntermediateField ℚ_[p] (PadicAlgCl p))
    (hgap : ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∀ x ∈ U, ‖x‖ < 1 → ‖x‖ ≤ b) :
    ∃ (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
      (s : twoAdicTateModule ((freyCurve t).val.baseChange (PadicAlgCl p)).toAffine.Point),
      g ∈ U.fixingSubgroup ∧ twoAdicTateMap (Point.map g.toAlgHom) s ≠ s ∧
        twoAdicTateMap (Point.map g.toAlgHom) s ≠ -s := by
  obtain ⟨n,P,g,hg,hP,hg₁,hg₂⟩ := frey_twoPower_galois_nonscalar t p hp₂ hbad U hgap
  let : (freyCurve t).val.IsElliptic := (freyCurve t).property
  obtain ⟨s,hs⟩ := twoAdicTateModule_lift _ n P hP
  refine ⟨g,s,hg,fun h => hg₁ ?_,fun h => hg₂ ?_⟩
  · simpa only [twoAdicTateMap,AddMonoidHom.coe_mk,ZeroHom.coe_mk,hs] using
      congrArg (fun v : twoAdicTateModule ((freyCurve t).val.baseChange (PadicAlgCl p)).toAffine.Point => v.val n) h
  · simpa only [twoAdicTateMap,AddMonoidHom.coe_mk,ZeroHom.coe_mk,AddSubgroup.coe_neg,
      Pi.neg_apply,hs] using congrArg (fun v : twoAdicTateModule ((freyCurve t).val.baseChange (PadicAlgCl p)).toAffine.Point => v.val n) h

end AbcLFunctions
