import AbcLFunctions.JacobiSigmaThreeDyadic
import AbcLFunctions.JacobiMainBilinear
import DirichletGaussBridge

namespace AbcLFunctions.HeathBrown
open Finset ArithmeticFunction DirichletSide
noncomputable section

/-- The local factor at 2 contributed by the Möbius sum over e∣2Δ. -/
theorem sigmaThree_even_divisor_factor (q : ℕ) {Δ : ℕ} (hd : Odd Δ) :
    ∑ e∈(2*Δ).divisors,(moebius e:ℂ)*mainJacobiWeight q e =
      (1-mainJacobiWeight q 2)*∏ p∈Δ.primeFactors,(1-mainJacobiWeight q p) := by
  have hp : Δ≠0 := by intro hz;simp [hz] at hd
  have h₂ : 2∉Δ.primeFactors := fun h => (Nat.not_even_iff_odd.mpr hd)
    (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors h))
  rw [←main_kappa_divisor_sum q (mul_ne_zero (by decide : 2≠0) hp),
    Nat.primeFactors_mul (by decide) hp,Nat.prime_two.primeFactors,singleton_union,prod_insert h₂]

/-- The Fresnel phase in the leading term of a single signed branch. -/
def sigmaThreePhase (α : ℤ) : ℂ :=
  (1-(Real.sign (α:ℝ):ℂ)*Complex.I)/(Real.sqrt |(α:ℝ)|:ℂ)

private theorem four_phase_sum (q : ℕ) :
    (∑ i : Bool, let m : ℤ := if i then 2 else 1
      (jacobiSym m q:ℂ)*sigmaThreePhase m + (jacobiSym (-m) q:ℂ)*sigmaThreePhase (-m)) =
       ((1-Complex.I)+(jacobiSym (-1) q:ℂ)*(1+Complex.I))*(1+mainJacobiWeight q 2) := by
  have hn : jacobiSym (-2) q=jacobiSym (-1) q*jacobiSym 2 q := by
    rw [←jacobiSym.mul_left];norm_num
  rw [Fintype.sum_bool]
  norm_num [sigmaThreePhase,mainJacobiWeight,hn,jacobiSym.one_left,Real.sign_of_neg,Real.sign_of_pos]
  ring

private theorem two_weight_square {q : ℕ} (ho : Odd q) :
    (mainJacobiWeight q 2)^2=(1/2:ℂ) := by
  have hs := jacobiSym.sq_one (a:=2) (b:=q) (by
    change ((2:ℕ):ℤ).gcd (q:ℤ)=1
    rw [Int.gcd_natCast_natCast]
    exact Nat.coprime_two_left.mpr ho)
  have hsq : (Real.sqrt 2:ℂ)^2=2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  simp only [mainJacobiWeight,Nat.cast_ofNat,div_pow,←Int.cast_pow,hs,Int.cast_one,hsq]

private theorem jacobi_signed_gauss {q : ℕ} [NeZero q] (hq : Squarefree q) (ho : Odd q) :
    gaussSum (squarefreeJacobiChar q) ZMod.stdAddChar*
      (((1-Complex.I)+(jacobiSym (-1) q:ℂ)*(1+Complex.I))/2)=(Real.sqrt q:ℂ) := by
  let χ := squarefreeJacobiChar q
  have hroot := rootNumber_eq_one_of_quadratic_primitive χ (squarefreeJacobiChar_isPrimitive hq ho)
    (squarefreeJacobiChar_quadratic q)
  have hsN : (q:ℂ)^(1/2:ℂ)=(Real.sqrt q:ℂ) := by rw [DBN.Gen.natCast_cpow_half,Real.sqrt_eq_rpow]
  have hsr : (Real.sqrt q:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos q))).ne'
  have hχ : χ (-1)=(jacobiSym (-1) q:ℂ) := by
    simpa only [Int.cast_neg,Int.cast_one] using squarefreeJacobiChar_intCast hq (-1)
  unfold DirichletCharacter.rootNumber at hroot
  rw [hsN] at hroot
  change gaussSum χ ZMod.stdAddChar*_ = _
  rcases χ.even_or_odd with h|h
  · have he := hχ.symm.trans h
    rw [ite_eq_left h,pow_zero,div_one] at hroot
    rw [he,(div_eq_one_iff_eq hsr).mp hroot]
    ring
  · have he := hχ.symm.trans h
    have hn : ¬χ.Even := by intro hh;have h1 := (show χ (-1)=1 from hh).symm.trans h;norm_num at h1
    rw [ite_eq_right hn,pow_one] at hroot
    have ht := (div_eq_iff Complex.I_ne_zero).mp ((div_eq_one_iff_eq hsr).mp hroot)
    rw [ht,he]
    linear_combination (norm:=ring_nf) -(Real.sqrt q:ℂ)*Complex.I_sq

/-- The complete signed Gauss/divisor coefficient in Heath–Brown §5.
The phase of the Gauss sum and the extra 2-local factor both cancel. -/
theorem sigmaThree_zero_kappa {q Δ : ℕ} [NeZero q] (hq : Squarefree q) (ho : Odd q) (hd : Odd Δ) :
    gaussSum (squarefreeJacobiChar q) ZMod.stdAddChar*
      (∑ e∈(2*Δ).divisors,(moebius e:ℂ)*mainJacobiWeight q e)*
      (∑ i : Bool,let m : ℤ := if i then 2 else 1
        (jacobiSym m q:ℂ)*sigmaThreePhase m + (jacobiSym (-m) q:ℂ)*sigmaThreePhase (-m)) =
      (Real.sqrt q:ℂ)*∏ p∈Δ.primeFactors,(1-mainJacobiWeight q p) := by
  rw [sigmaThree_even_divisor_factor q hd,four_phase_sum,←jacobi_signed_gauss hq ho]
  linear_combination (norm:=ring_nf)
    -(gaussSum (squarefreeJacobiChar q) ZMod.stdAddChar)*
    (∏ p∈Δ.primeFactors,(1-mainJacobiWeight q p))*
    ((1-Complex.I)+(jacobiSym (-1) q:ℂ)*(1+Complex.I))*two_weight_square ho

end
end AbcLFunctions.HeathBrown
