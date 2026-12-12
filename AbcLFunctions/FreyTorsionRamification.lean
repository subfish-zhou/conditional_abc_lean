import AbcLFunctions.FreyKummerHalving
import AbcLFunctions.Curves
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.FieldTheory.Galois.Infinite
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange

namespace AbcLFunctions
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
open Classical in
/-- At each odd bad prime the p-adic abscissas of actual geometric 2-power
torsion approach norm one from below after translation by an integral root. -/
theorem frey_torsion_abscissas_at_odd_bad (t : AbcTriple) (p : ℕ) [Fact p.Prime]
    (hp₂ : p ≠ 2) (hbad : p ∣ t.a*t.b*t.c) {b : ℝ} (hb : 0 ≤ b) (hb₁ : b < 1) :
    ∃ (e : ℕ) (n : ℕ) (P : ((freyCurve t).val.baseChange (PadicAlgCl p)).toAffine.Point),
      (e = 0 ∨ e = t.a) ∧ (2^n : ℕ) • P = 0 ∧
      b < ‖P.xCoord-(e : PadicAlgCl p)‖ ∧ ‖P.xCoord-(e : PadicAlgCl p)‖ < 1 := by
  let K := PadicAlgCl p
  let W := (freyCurve t).val.baseChange K
  let C (e : ℕ) : VariableChange K := ⟨1,e,0,0⟩
  have hp := (Fact.out : p.Prime)
  have normnat (m : ℕ) : ‖(m:K)‖ = ‖(m:ℚ_[p])‖ := by
    convert PadicAlgCl.norm_extends p (m:ℚ_[p]) using 2
    exact (map_natCast (algebraMap ℚ_[p] K) m).symm
  have hunit (m : ℕ) (h : ¬ p ∣ m) : ‖(m:K)‖ = 1 :=
    (normnat m).trans (Padic.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr h))
  have hsmall (m : ℕ) (h : p ∣ m) : ‖(m:K)‖ < 1 :=
    (normnat m).trans_lt (Padic.norm_natCast_lt_one_iff.mpr h)
  have h₂ : ‖(2:K)‖ = 1 := hunit 2 (fun h => hp₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  have lift (e : ℕ) (he : e = 0 ∨ e = t.a) (A B : K)
      (hW : C e • W = splitCubicModel A B) (ha₀ : 0 < ‖A‖) (ha : ‖A‖ < 1) (hB : ‖B‖ = 1) :
      ∃ (e : ℕ) (n : ℕ) (P : W.toAffine.Point), (e = 0 ∨ e = t.a) ∧
        (2^n : ℕ) • P = 0 ∧ b < ‖P.xCoord-(e:K)‖ ∧ ‖P.xCoord-(e:K)‖ < 1 := by
    have h : ∃ (n : ℕ) (P : (C e • W).toAffine.Point), (2^n:ℕ) • P = 0 ∧
        b < ‖P.xCoord‖ ∧ ‖P.xCoord‖ < 1 := by
      rw [hW]
      exact splitCubic_torsion_near_unit A B ha₀ ha hB h₂ hb hb₁
    obtain ⟨n,P,ht,hlo,hhi⟩ := h
    let f := Point.addEquivVariableChange W (C e)
    refine ⟨e,n,f P,he,by rw [←map_nsmul,ht,map_zero],?_⟩
    have hP : P ≠ 0 := fun he => by rw [he,Point.xCoord_zero,norm_zero] at hlo; linarith
    obtain ⟨x,y,hn,rfl⟩ := Point.exists_eq_some_of_ne_zero hP
    simpa [f,C,Point.coe_addEquivVariableChange] using (show b < ‖x‖ ∧ ‖x‖ < 1 from ⟨hlo,hhi⟩)
  have base : W = splitCubicModel (t.a:K) (-(t.b:K)) := by
    ext <;> simp [W,freyCurve,freyModel,WeierstrassCurve.baseChange,WeierstrassCurve.map,splitCubicModel]; ring
  have hzero : C 0 = 1 := by ext <;> simp [C,VariableChange.one_def]
  have sep {m n : ℕ} (hc : m.Coprime n) (hm : p ∣ m) : ¬p ∣ n := fun hn =>
    hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hm hn)
  rcases hp.dvd_mul.mp hbad with hab | hc
  · rcases hp.dvd_mul.mp hab with ha | hb'
    · exact lift 0 (Or.inl rfl) _ _ (by rw [hzero,one_smul,base])
        (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr t.a_pos.ne')) (hsmall _ ha)
        (by rw [norm_neg]; exact hunit _ (sep t.coprime_ab ha))
    · have hswap : splitCubicModel (t.a:K) (-(t.b:K)) = splitCubicModel (-(t.b:K)) (t.a:K) := by
        ext <;> simp [splitCubicModel,add_comm,mul_comm]
      exact lift 0 (Or.inl rfl) _ _ (by rw [hzero,one_smul,base,hswap])
        (by rw [norm_neg]; exact norm_pos_iff.mpr (Nat.cast_ne_zero.mpr t.b_pos.ne'))
        (by rw [norm_neg]; exact hsmall _ hb') (hunit _ (sep t.coprime_ab.symm hb'))
  · have ht : C t.a • W = splitCubicModel (-(t.c:K)) (-(t.a:K)) := by
      rw [base,← t.add_eq]
      ext <;> simp [C,variableChange_def,splitCubicModel] <;> ring
    exact lift t.a (Or.inr rfl) _ _ ht
      (by rw [norm_neg]; exact norm_pos_iff.mpr (Nat.cast_ne_zero.mpr t.c_pos.ne'))
      (by rw [norm_neg]; exact hsmall _ hc) (by rw [norm_neg]; exact hunit _ (sep t.coprime_ac.symm hc))

open Classical in
/-- Over every intermediate p-adic field having a discrete norm gap at one,
some Galois element moves a two-power torsion point even modulo sign. -/
theorem frey_twoPower_galois_nonscalar (t : AbcTriple) (p : ℕ) [Fact p.Prime]
    (hp₂ : p ≠ 2) (hbad : p ∣ t.a*t.b*t.c)
    (U : IntermediateField ℚ_[p] (PadicAlgCl p))
    (hgap : ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∀ x ∈ U, ‖x‖ < 1 → ‖x‖ ≤ b) :
    ∃ (n : ℕ) (P : ((freyCurve t).val.baseChange (PadicAlgCl p)).toAffine.Point)
      (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p), g ∈ U.fixingSubgroup ∧
      (2^n : ℕ) • P = 0 ∧ Point.map g.toAlgHom P ≠ P ∧ Point.map g.toAlgHom P ≠ -P := by
  obtain ⟨b,hb,hb₁,hU⟩ := hgap
  obtain ⟨e,n,P,_,hP,hlo,hhi⟩ := frey_torsion_abscissas_at_odd_bad t p hp₂ hbad hb hb₁
  have hx : P.xCoord ∉ U := fun h => hlo.not_ge (hU _ (U.sub_mem h (U.natCast_mem e)) hhi)
  have hg : ∃ g ∈ U.fixingSubgroup, g P.xCoord ≠ P.xCoord := by
    by_contra! h
    apply hx
    rw [← InfiniteGalois.fixedField_fixingSubgroup U]
    exact (IntermediateField.mem_fixedField_iff _ _).mpr h
  obtain ⟨g,hg,hmove⟩ := hg
  have he := Point.xCoord_map g.toAlgHom P
  refine ⟨n,P,g,hg,hP,fun h => hmove ?_,fun h => hmove ?_⟩
  · exact he.symm.trans (congrArg Point.xCoord h)
  · exact he.symm.trans ((congrArg Point.xCoord h).trans (Point.xCoord_neg P))

end
end AbcLFunctions
