import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic

namespace AbcLFunctions.HeathBrown
open Finset ArithmeticFunction
noncomputable section

private abbrev A := MonoidAlgebra ℤ ℕ

/-- Monomial for one column of the arithmetic Dirichlet polynomial. -/
private def monomial (j n : ℕ) : A := MonoidAlgebra.single (n^j) 1

private def monomialAF (j : ℕ) : ArithmeticFunction A where
  toFun n := if n=0 then 0 else monomial j n
  map_zero' := by simp

private theorem monomialAF_mul (j : ℕ) : (monomialAF j).IsMultiplicative := by
  apply IsMultiplicative.iff_ne_zero.mpr
  constructor
  · simp [monomialAF,monomial,MonoidAlgebra.one_def]
  · intro m n hm hn _
    simp [monomialAF,monomial,hm,hn,mul_ne_zero hm hn,mul_pow,MonoidAlgebra.single_mul_single]

private def coprimeMonomial (Δ : ℕ) : ArithmeticFunction A where
  toFun n := if n=0 ∨ ¬n.Coprime Δ then 0 else monomial 1 n
  map_zero' := by simp

private theorem coprimeMonomial_mul (Δ : ℕ) : (coprimeMonomial Δ).IsMultiplicative := by
  apply IsMultiplicative.iff_ne_zero.mpr
  constructor
  · simp [coprimeMonomial,monomial,MonoidAlgebra.one_def]
  · intro m n hm hn _
    by_cases h₁ : m.Coprime Δ <;> by_cases h₂ : n.Coprime Δ <;>
      simp [coprimeMonomial,monomial,hm,hn,mul_ne_zero hm hn,Nat.coprime_mul_iff_left,h₁,h₂,
        MonoidAlgebra.single_mul_single]

private theorem minus_product {D : ℕ} (hD : D ≠ 0) (j : ℕ) :
    (∏ p ∈ D.primeFactors, (1-monomial j p)) =
      ∑ d ∈ D.divisors,MonoidAlgebra.single (d^j) (moebius d) := by
  have h := (monomialAF_mul j).prodPrimeFactors_one_sub (monomialAF j) hD
  calc
    _ = ∏ p ∈ D.primeFactors,(1-monomialAF j p) := by
      apply prod_congr rfl
      intro p hp
      simp [monomialAF,(Nat.prime_of_mem_primeFactors hp).ne_zero]
    _ = _ := h.trans (sum_congr rfl (fun d hd => by
      simp only [monomialAF,ArithmeticFunction.coe_mk,ite_eq_right (Nat.pos_of_mem_divisors hd).ne',monomial]
      by_cases hzero : moebius d = 0
      · simp [hzero]
      rcases moebius_ne_zero_iff_eq_or.mp hzero with h|h <;> simp [h,MonoidAlgebra.single_neg]
    ))

private theorem plus_product {P : ℕ} (hP : Squarefree P) :
    (∏ p ∈ P.primeFactors,(1+monomial 1 p)) = ∑ d ∈ P.divisors,monomial 1 d := by
  have h := (monomialAF_mul 1).prodPrimeFactors_one_add_of_squarefree hP
  calc
    _ = ∏ p ∈ P.primeFactors,(1+monomialAF 1 p) := by
      apply prod_congr rfl
      intro p hp
      simp [monomialAF,(Nat.prime_of_mem_primeFactors hp).ne_zero]
    _ = _ := h.trans (sum_congr rfl (fun d hd => by simp [monomialAF,(Nat.pos_of_mem_divisors hd).ne']))

private theorem coprime_product {P : ℕ} (hP : Squarefree P) (Δ : ℕ) :
    (∏ p ∈ P.primeFactors,(if p.Coprime Δ then 1+monomial 1 p else 1)) =
      ∑ d ∈ P.divisors,(if d.Coprime Δ then monomial 1 d else 0) := by
  have h := (coprimeMonomial_mul Δ).prodPrimeFactors_one_add_of_squarefree hP
  calc
    _ = ∏ p ∈ P.primeFactors,(1+coprimeMonomial Δ p) := by
      apply prod_congr rfl
      intro p hp
      by_cases hc : p.Coprime Δ <;> simp [coprimeMonomial,(Nat.prime_of_mem_primeFactors hp).ne_zero,hc]
    _ = _ := h.trans (sum_congr rfl (fun d hd => by
      by_cases hc : d.Coprime Δ <;> simp [coprimeMonomial,(Nat.pos_of_mem_divisors hd).ne',hc]))

/-- The local factors (1-[p])(1+[p]) coincide with 1-[p²] at every
prime dividing Δ. Equality here is coefficientwise at every integer. -/
private theorem cancellation_polynomial {P Δ : ℕ} (hP : Squarefree P) (hΔ : Δ∣P) :
    (∑ d ∈ Δ.divisors,MonoidAlgebra.single d (moebius d):A)*(∑ d ∈ P.divisors,monomial 1 d) =
    (∑ d ∈ Δ.divisors,MonoidAlgebra.single (d^2) (moebius d):A)*
      ∑ d ∈ P.divisors,(if d.Coprime Δ then monomial 1 d else 0) := by
  have hd := (hP.squarefree_of_dvd hΔ).ne_zero
  have hs := Nat.primeFactors_mono hΔ hP.ne_zero
  have hcut (j : ℕ) : (∏ p ∈ P.primeFactors,if p ∈ Δ.primeFactors then (1-monomial j p) else 1) =
      ∏ p ∈ Δ.primeFactors,(1-monomial j p) := by
    rw [←prod_filter]
    congr 1
    ext x
    exact mem_filter.trans (and_iff_right_of_imp (fun hx => hs hx))
  have hfirst := minus_product hd 1
  simp only [pow_one] at hfirst
  rw [←hfirst,←plus_product hP,←minus_product hd 2,←coprime_product hP,←hcut,←hcut,←prod_mul_distrib,←prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hiff : p ∈ Δ.primeFactors ↔ ¬p.Coprime Δ := by
    simp [Nat.mem_primeFactors,hprime,hd,hprime.coprime_iff_not_dvd]
  by_cases hm : p∈Δ.primeFactors
  · simp only [hm,ite_true,ite_eq_right (hiff.mp hm),mul_one]
    have he : monomial 1 p ^2 = monomial 2 p := by simp [monomial,sq,MonoidAlgebra.single_mul_single]
    rw [←he]
    ring
  · simp [hm,not_not.mp (mt hiff.mpr hm)]



private theorem polynomial_coefficients {P Δ : ℕ} (hP : Squarefree P) (hΔ : Δ∣P) (w : ℕ) :
    (∑ e ∈ Δ.divisors, ∑ b ∈ P.divisors,if e*b=w then moebius e else 0) =
      ∑ u ∈ Δ.divisors, ∑ v ∈ P.divisors,if v.Coprime Δ ∧ u^2*v=w then moebius u else 0 := by
  have h := congrArg (fun f : A => f.coeff w) (cancellation_polynomial hP hΔ)
  simp only [sum_mul,mul_sum,monomial,pow_one,mul_ite,mul_zero,MonoidAlgebra.single_mul_single,mul_one,
    MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,MonoidAlgebra.coeff_single,Finsupp.single_apply,
    apply_ite MonoidAlgebra.coeff,MonoidAlgebra.coeff_zero] at h
  rw [sum_comm (s:=Δ.divisors),sum_comm (s:=Δ.divisors)]
  apply h.trans
  apply sum_congr rfl
  intro b _
  by_cases hc : b.Coprime Δ
  · rw [ite_eq_left hc]
    simp only [Finsupp.finsetSum_apply,Finsupp.single_apply]
    apply sum_congr rfl
    intro u _
    by_cases hu : u^2*b=w <;> simp [hc,hu]
  · rw [ite_eq_right hc]
    simp only [hc,false_and,ite_false,sum_const_zero,Finsupp.zero_apply]

/-- Coefficients of Σ₃ and Σ₄ can be computed with b ranging over the
squarefree divisors of the coefficient index w. -/
private theorem sum_on_divisors {P w e : ℕ} (hP : Squarefree P) (hw : w ≠ 0)
    (hcover : ∀ b ∈ w.divisors, Squarefree b → b∣P) (ok : ℕ → Prop) [DecidablePred ok]
    (z : ℤ) :
    (∑ b ∈ P.divisors,if ok b ∧ e*b=w then z else 0) =
    ∑ b ∈ w.divisors.filter Squarefree,if ok b ∧ e*b=w then z else 0 := by
  symm
  apply sum_subset
  · intro b hb
    obtain ⟨hd,hs⟩ := mem_filter.mp hb
    exact Nat.mem_divisors.mpr ⟨hcover b hd hs,hP.ne_zero⟩
  · intro b hb hnot
    apply ite_eq_right
    rintro ⟨_,he⟩
    apply hnot
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨he ▸ dvd_mul_left b e,hw⟩,
      hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors hb)⟩

/-- The first coefficient α(w) of Heath–Brown's Lemma 5 on odd w. -/
def sigmaThreeCoefficient (Δ K w : ℕ) : ℤ :=
  ∑ e ∈ Δ.divisors, ∑ b ∈ w.divisors.filter Squarefree,
    if b≤K ∧ e*b=w then moebius e else 0

/-- The second coefficient β(w), with the coprimality condition on the
squarefree part of w. On odd w the parity restriction on this part is automatic. -/
def sigmaFourCoefficient (Δ K w : ℕ) : ℤ :=
  ∑ u ∈ Δ.divisors, ∑ v ∈ w.divisors.filter Squarefree,
    if v≤K ∧ v.Coprime Δ ∧ u^2*v=w then moebius u else 0

/-- The exact low-index cancellation in Section 7, before applying any
analytic bounds or taking absolute values. -/
theorem main_coefficients_eq_of_le {Δ K w : ℕ} (hΔ : Squarefree Δ) (hw : w ≤ K) :
    sigmaThreeCoefficient Δ K w = sigmaFourCoefficient Δ K w := by
  by_cases h0 : w=0
  · simp [sigmaThreeCoefficient,sigmaFourCoefficient,h0]
  let P := ∏ p ∈ (Δ*w).primeFactors,p
  have hp : Squarefree P := Nat.squarefree_prod_primeFactors _
  have hp' (b : ℕ) (hb : Squarefree b) (hd : b∣Δ*w) : b∣P := by
    rw [←Nat.prod_primeFactors_of_squarefree hb]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono hd (mul_ne_zero hΔ.ne_zero h0))
  have hcover (b : ℕ) (hb : b∈w.divisors) (hs : Squarefree b) : b∣P :=
    hp' b hs ((Nat.dvd_of_mem_divisors hb).trans (dvd_mul_left w Δ))
  have hcut (b : ℕ) (hb : b ∈ w.divisors.filter Squarefree) : b≤K :=
    (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (Nat.dvd_of_mem_divisors (mem_filter.mp hb).1)).trans hw
  have h := polynomial_coefficients hp (hp' Δ hΔ (dvd_mul_right Δ w)) w
  calc
    sigmaThreeCoefficient Δ K w =
      ∑ e ∈ Δ.divisors, ∑ b ∈ P.divisors,if e*b=w then moebius e else 0 := by
      apply sum_congr rfl
      intro e _
      have he := sum_on_divisors (e:=e) hp h0 hcover (fun _ => True) (moebius e)
      simp only [true_and] at he
      rw [he]
      exact sum_congr rfl (fun b hb => by simp [hcut b hb])
    _ = _ := h
    _ = sigmaFourCoefficient Δ K w := by
      apply sum_congr rfl
      intro u _
      rw [sum_on_divisors hp h0 hcover (fun v => v.Coprime Δ) (moebius u)]
      exact sum_congr rfl (fun v hv => by simp [hcut v hv])

/-- Consequently the coefficient γ=α−β in M₃−M₄ is supported on
K < w ≤ KΔ², independently of the Jacobi modulus q. -/
theorem main_coefficient_support {Δ K w : ℕ} (hΔ : Squarefree Δ)
    (h : sigmaThreeCoefficient Δ K w - sigmaFourCoefficient Δ K w ≠ 0) :
    K < w ∧ w ≤ K*Δ^2 := by
  constructor
  · by_contra! hc
    exact h (sub_eq_zero.mpr (main_coefficients_eq_of_le hΔ hc))
  · by_contra! hc
    have hd : 1≤Δ := Nat.one_le_iff_ne_zero.mpr hΔ.ne_zero
    have h₃ : sigmaThreeCoefficient Δ K w = 0 := by
      apply sum_eq_zero
      intro e he
      apply sum_eq_zero
      intro b _
      apply ite_eq_right
      rintro ⟨hb,rfl⟩
      have h₁ := Nat.le_of_dvd (Nat.pos_of_ne_zero hΔ.ne_zero) (Nat.dvd_of_mem_divisors he)
      have h₂ : Δ ≤ Δ^2 := by nlinarith
      exact hc.not_ge (by simpa only [mul_comm K] using Nat.mul_le_mul (h₁.trans h₂) hb)
    have h₄ : sigmaFourCoefficient Δ K w = 0 := by
      apply sum_eq_zero
      intro u hu
      apply sum_eq_zero
      intro v _
      apply ite_eq_right
      rintro ⟨hv,_,rfl⟩
      have h₁ := Nat.le_of_dvd (Nat.pos_of_ne_zero hΔ.ne_zero) (Nat.dvd_of_mem_divisors hu)
      exact hc.not_ge (by simpa only [mul_comm K] using Nat.mul_le_mul (Nat.pow_le_pow_left h₁ 2) hv)
    exact h (by rw [h₃,h₄,sub_zero])


/-- Each nonzero coefficient left after cancellation comes from a squarefree
index times a square whose root divides Δ. -/
theorem main_coefficient_square_support {Δ K w : ℕ} (hΔ : Squarefree Δ)
    (h : sigmaThreeCoefficient Δ K w - sigmaFourCoefficient Δ K w ≠ 0) :
    ∃ r s : ℕ, Squarefree r ∧ s∣Δ ∧ w=r*s^2 := by
  by_cases h₃ : sigmaThreeCoefficient Δ K w = 0
  · have h₄ : sigmaFourCoefficient Δ K w ≠ 0 := fun hz => h (by rw [h₃,hz,sub_zero])
    obtain ⟨u,hu,H⟩ := exists_ne_zero_of_sum_ne_zero h₄
    obtain ⟨v,hv,H⟩ := exists_ne_zero_of_sum_ne_zero H
    have hp : v≤K ∧ v.Coprime Δ ∧ u^2*v=w := by
      by_contra hn
      exact H (ite_eq_right hn)
    exact ⟨v,u,(mem_filter.mp hv).2,Nat.dvd_of_mem_divisors hu,hp.2.2.symm.trans (mul_comm ..)⟩
  · obtain ⟨e,he,H⟩ := exists_ne_zero_of_sum_ne_zero h₃
    obtain ⟨b,hb,H⟩ := exists_ne_zero_of_sum_ne_zero H
    have hp : b≤K ∧ e*b=w := by
      by_contra hn
      exact H (ite_eq_right hn)
    have hd := Nat.dvd_of_mem_divisors he
    have hed := Nat.gcd_dvd_left e b
    have hbd := Nat.gcd_dvd_right e b
    let s := e.gcd b
    have hs : 0<s := Nat.gcd_pos_of_pos_left b (Nat.pos_of_mem_divisors he)
    have hc : (e/s).Coprime (b/s) := Nat.coprime_div_gcd_div_gcd hs
    refine ⟨e/s*(b/s),s,(Nat.squarefree_mul hc).mpr ⟨(hΔ.squarefree_of_dvd hd).squarefree_of_dvd
      (Nat.div_dvd_of_dvd hed), (mem_filter.mp hb).2.squarefree_of_dvd (Nat.div_dvd_of_dvd hbd)⟩,hed.trans hd,?_⟩
    calc
      w = (s*(e/s))*(s*(b/s)) := by rw [Nat.mul_div_cancel' hed,Nat.mul_div_cancel' hbd,hp.2]
      _ = _ := by ring

private theorem coefficient_abs_le_divisors (Δ w j : ℕ) (hj : j≠0) (ok : ℕ → Prop) [DecidablePred ok] :
    |∑ e ∈ Δ.divisors, ∑ b ∈ w.divisors.filter Squarefree,
        if ok b ∧ e^j*b=w then moebius e else 0| ≤ (w.divisors.card : ℤ) := by
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ b ∈ w.divisors.filter Squarefree, (1:ℤ) := by
      apply sum_le_sum
      intro b hb
      by_cases he : ∃ e ∈ Δ.divisors,ok b ∧ e^j*b=w
      · obtain ⟨e,hem,he⟩ := he
        rw [sum_eq_single_of_mem e hem]
        · simpa only [ite_eq_left he] using (abs_moebius_le_one (n:=e))
        · intro d _ hde
          apply ite_eq_right
          rintro ⟨_,hd⟩
          have Hb := Nat.pos_of_mem_divisors (mem_filter.mp hb).1
          exact hde (Nat.pow_left_injective hj (Nat.eq_of_mul_eq_mul_right Hb (hd.trans he.2.symm)))
      · have hz : (∑ e ∈ Δ.divisors,if ok b ∧ e^j*b=w then moebius e else 0) = 0 :=
          sum_eq_zero (fun e hem => ite_eq_right (fun h' => he ⟨e,hem,h'⟩))
        rw [hz]
        norm_num
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast card_le_card (filter_subset _ _)

/-- The implied absolute constant in |γ(w)| ≪ τ(w) can be taken as two. -/
theorem main_coefficient_abs_bound (Δ K w : ℕ) :
    |sigmaThreeCoefficient Δ K w - sigmaFourCoefficient Δ K w| ≤ 2*(w.divisors.card : ℤ) := by
  have h₃ : |sigmaThreeCoefficient Δ K w| ≤ (w.divisors.card : ℤ) := by
    simpa only [sigmaThreeCoefficient,pow_one] using
      coefficient_abs_le_divisors Δ w 1 one_ne_zero (fun b => b≤K)
  have h₄ : |sigmaFourCoefficient Δ K w| ≤ (w.divisors.card : ℤ) := by
    simpa only [sigmaFourCoefficient,and_assoc] using
      coefficient_abs_le_divisors Δ w 2 (by decide) (fun b => b≤K ∧ b.Coprime Δ)
  exact (abs_sub _ _).trans (by linarith only [h₃,h₄])


end
end AbcLFunctions.HeathBrown
