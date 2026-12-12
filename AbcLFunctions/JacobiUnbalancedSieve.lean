import AbcLFunctions.PrimitiveCharacterSieve
import SquarefreeJacobiChar
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace AbcLFunctions
open Finset DirichletSide PrimitiveSieve
open scoped ComplexConjugate
noncomputable section

private theorem sum_support_range {N : ℕ} (s : Finset ℕ) (hs : ∀ n ∈ s, n < N)
    (f : ℕ → ℝ) :
    (∑ i : Fin N, if (i:ℕ) ∈ s then f i else 0) = ∑ n ∈ s,f n := by
  rw [Fin.sum_univ_eq_sum_range (fun n => if n ∈ s then f n else 0), ←sum_filter]
  congr 1
  ext n
  simp only [mem_filter,mem_range]
  exact and_iff_right_of_imp (hs n)

private theorem jacobi_seq_sum {q N : ℕ} (hq : Squarefree q) (s : Finset ℕ)
    (hs : ∀ n ∈ s, n < N) (a : ℕ → ℂ) :
    sequenceCharacterSum (fun i : Fin N => if (i:ℕ) ∈ s then a i else 0)
        (squarefreeJacobiChar q) = ∑ n ∈ s,a n*(jacobiSym n q:ℂ) := by
  have ht (n : ℕ) : squarefreeJacobiChar q (n:ZMod q) = (jacobiSym n q:ℂ) := by
    simpa only [Int.cast_natCast] using squarefreeJacobiChar_intCast hq (n:ℤ)
  simp only [sequenceCharacterSum,ite_mul,zero_mul,ht]
  rw [Fin.sum_univ_eq_sum_range (fun n => if n ∈ s then a n*(jacobiSym n q:ℂ) else 0),←sum_filter]
  congr 1
  ext n
  simp only [mem_filter,mem_range]
  exact and_iff_right_of_imp (hs n)

/-- Primitive-character large sieve restricted to the squarefree odd Jacobi rows. -/
theorem jacobi_row_large_sieve (Q N : ℕ) (rows cols : Finset ℕ) (c : ℕ → ℂ)
    (hr : ∀ q ∈ rows, Odd q ∧ Squarefree q ∧ q ≤ Q) (hc : ∀ n ∈ cols, n < N) :
    ∑ q ∈ rows, ‖∑ n ∈ cols, c n*(jacobiSym n q:ℂ)‖^2 ≤
      ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*∑ n ∈ cols, ‖c n‖^2 := by
  classical
  let a : Fin N → ℂ := fun n => if (n:ℕ) ∈ cols then c n else 0
  let F (q : ℕ) := ‖∑ n ∈ cols,c n*(jacobiSym n q:ℂ)‖^2
  have hzero : 0 ∉ rows := fun h => by simpa using (hr 0 h).1
  have hsum : (∑ q : Fin Q, if q.val+1 ∈ rows then F (q.val+1) else 0) = ∑ q ∈ rows,F q := by
    have h := sum_support_range (N := Q+1) rows (fun q hq => Nat.lt_succ_of_le (hr q hq).2.2) F
    rw [Fin.sum_univ_eq_sum_range (fun n => if n+1 ∈ rows then F (n+1) else 0)]
    rw [Fin.sum_univ_eq_sum_range (fun n => if n ∈ rows then F n else 0),sum_range_succ',
      ite_eq_right hzero,add_zero] at h
    exact h
  have ha : (∑ n : Fin N, ‖a n‖^2) = ∑ n ∈ cols, ‖c n‖^2 := by
    simpa only [a,apply_ite norm,norm_zero,ite_pow,zero_pow (by decide : 2≠0)] using
      (sum_support_range cols hc (fun n => ‖c n‖^2))
  rw [←hsum,←ha]
  refine le_trans (sum_le_sum (fun (i : Fin Q) _ => ?_)) (multiplicative_large_sieve Q N a)
  let q := i.val+1
  let S := (univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive)
  have hp : 0 < q := Nat.succ_pos _
  have hS : 0 ≤ ∑ χ ∈ S,‖sequenceCharacterSum a χ‖^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  change (if q ∈ rows then F q else 0) ≤ (q:ℝ)/q.totient * ∑ χ ∈ S,‖sequenceCharacterSum a χ‖^2
  have hwt : 1 ≤ (q:ℝ)/q.totient := (one_le_div (by exact_mod_cast Nat.totient_pos.mpr hp)).mpr
    (by exact_mod_cast Nat.totient_le q)
  apply le_trans _ (le_mul_of_one_le_left hS hwt)
  split_ifs with hq
  · obtain ⟨ho,hs,_⟩ := hr q hq
    rw [show F q = ‖sequenceCharacterSum a (squarefreeJacobiChar q)‖^2 by
      rw [show a = _ from rfl,jacobi_seq_sum hs cols hc c]]
    exact single_le_sum (fun χ (_ : χ ∈ S) => sq_nonneg ‖sequenceCharacterSum a χ‖)
      (mem_filter.mpr ⟨mem_univ _,squarefreeJacobiChar_isPrimitive hs ho⟩)
  · exact hS

-- The following reciprocity argument is adapted from the Tau Ceti project's
-- JacobiSymbol/LargeSieve.lean (Apache-2.0).
/-- For a fixed odd denominator and odd summation indices, the squared norm of a Jacobi sum
is bounded by the two reversed sums with the original and sign-twisted coefficients.
This is the row-wise estimate in the proof of Heath-Brown's Lemma 1. -/
theorem norm_sum_mul_jacobiSym_sq_le_add_swap {T : Finset ℕ} {m : ℕ}
    (hm : Odd m) (hT : ∀ n ∈ T, Odd n) (a : ℕ → ℂ) :
    ‖∑ n ∈ T, a n * (jacobiSym n m : ℂ)‖ ^ 2 ≤
      ‖∑ n ∈ T, a n * (jacobiSym m n : ℂ)‖ ^ 2 +
        ‖∑ n ∈ T, a n * (-1 : ℂ) ^ (n / 2) * (jacobiSym m n : ℂ)‖ ^ 2 := by
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hm) with hm₁ | hm₃
  · have he : (∑ n ∈ T, a n * (jacobiSym n m : ℂ)) = ∑ n ∈ T, a n * (jacobiSym m n : ℂ) :=
      Finset.sum_congr rfl fun n hn ↦
        congrArg (fun x : ℤ ↦ a n * (x : ℂ))
          (jacobiSym.quadratic_reciprocity_one_mod_four' (hT n hn) hm₁)
    rw [he]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · have he : (∑ n ∈ T, a n * (jacobiSym n m : ℂ)) =
        ∑ n ∈ T, a n * (-1 : ℂ) ^ (n / 2) * (jacobiSym m n : ℂ) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hsign : jacobiSym n m = (-1 : ℤ) ^ (n / 2) * jacobiSym m n := by
        rw [jacobiSym.quadratic_reciprocity (hT n hn) hm, Nat.mul_comm, pow_mul,
          ZMod.neg_one_pow_div_two_of_three_mod_four hm₃]
      rw [hsign]
      push_cast
      rw [mul_assoc]
    rw [he]
    exact le_add_of_nonneg_left (sq_nonneg _)

/-- For odd index sets, reversing the Jacobi symbol costs at most a factor of two in the
second moment, after a choice of coefficients of the same magnitudes.
This is the fixed-coefficient part of Heath-Brown's Lemma 1. -/
theorem exists_sum_norm_sq_jacobiSym_le_two_mul_swap {S T : Finset ℕ}
    (hS : ∀ m ∈ S, Odd m) (hT : ∀ n ∈ T, Odd n) (a : ℕ → ℂ) :
    ∃ b : ℕ → ℂ, (∀ n, ‖b n‖ = ‖a n‖) ∧
      ∑ m ∈ S, ‖∑ n ∈ T, a n * (jacobiSym n m : ℂ)‖ ^ 2 ≤
        2 * ∑ m ∈ S, ‖∑ n ∈ T, b n * (jacobiSym m n : ℂ)‖ ^ 2 := by
  let b : ℕ → ℂ := fun n ↦ a n * (-1 : ℂ) ^ (n / 2)
  have hab (n : ℕ) : ‖b n‖ = ‖a n‖ := by
    simp only [b, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one]
  let F (c : ℕ → ℂ) (m : ℕ) := ∑ n ∈ T, c n * (jacobiSym m n : ℂ)
  have hsum := Finset.sum_le_sum fun m hm ↦ norm_sum_mul_jacobiSym_sq_le_add_swap (hS m hm) hT a
  rw [Finset.sum_add_distrib] at hsum
  rcases le_total (∑ m ∈ S, ‖F a m‖ ^ 2) (∑ m ∈ S, ‖F b m‖ ^ 2) with h | h
  · exact ⟨b, hab, by linarith⟩
  · exact ⟨a, fun _ ↦ rfl, by linarith⟩

/-- Duality for finite matrices, expressed in the same second-moment sums
as the paper. -/
theorem energy_of_transpose_bound (S T : Finset ℕ) (M : ℕ → ℕ → ℂ)
    {B : ℝ} (hB₀ : 0 ≤ B) (bound : ∀ b : ℕ → ℂ, ∑ t ∈ T, ‖∑ s ∈ S,b s*M s t‖^2 ≤
      B*∑ s ∈ S,‖b s‖^2) (a : ℕ → ℂ) :
    ∑ s ∈ S, ‖∑ t ∈ T,a t*M s t‖^2 ≤ B*∑ t ∈ T, ‖a t‖^2 := by
  let Y (s : ℕ) := ∑ t ∈ T, a t*M s t
  let Z (t : ℕ) := ∑ s ∈ S, conj (Y s)*M s t
  let A := ∑ s ∈ S, ‖Y s‖^2
  have hA : 0 ≤ A := sum_nonneg (fun _ _ => sq_nonneg _)
  have he : (A:ℂ) = ∑ t ∈ T,a t*Z t := by
    dsimp only [A,Z]
    push_cast
    calc
      _ = ∑ s ∈ S,conj (Y s)*Y s := by
        apply sum_congr rfl
        intro s _
        rw [Complex.conj_mul']
      _ = ∑ s ∈ S,∑ t ∈ T, a t*(conj (Y s)*M s t) := by
        apply sum_congr rfl
        intro s _
        conv_lhs => rhs; unfold Y
        rw [mul_sum]
        apply sum_congr rfl
        intro t _
        ring
      _ = _ := by rw [sum_comm]; simp only [mul_sum]
  have hAZ : A ≤ ∑ t ∈ T, ‖a t‖*‖Z t‖ := by
    have hh := norm_sum_le T (fun t => a t*Z t)
    rw [←he,Complex.norm_real,Real.norm_of_nonneg hA] at hh
    simpa only [norm_mul] using hh
  have hs := Finset.sum_mul_sq_le_sq_mul_sq T (fun t => ‖a t‖) (fun t => ‖Z t‖)
  have hz : ∑ t ∈ T, ‖Z t‖^2 ≤ B*A := by simpa [A,Z] using bound (fun s => conj (Y s))
  have hsq : A^2 ≤ (∑ t ∈ T, ‖a t‖^2)*(B*A) :=
    ((pow_le_pow_left₀ hA hAZ 2).trans hs).trans
      (mul_le_mul_of_nonneg_left hz (sum_nonneg (fun _ _ => sq_nonneg _)))
  have hB := mul_nonneg hB₀ (sum_nonneg (s := T) (f := fun t => ‖a t‖^2) (fun _ _ => sq_nonneg _))
  change A ≤ _
  by_contra! h
  nlinarith only [hsq,mul_pos (sub_pos.mpr h) (hB.trans_lt h)]

/-- The dual large-sieve estimate after quadratic reciprocity; the odd
squarefree short side now consists of the column indices. -/
theorem jacobi_column_large_sieve (Q N : ℕ) (rows cols : Finset ℕ) (c : ℕ → ℂ)
    (hr : ∀ q ∈ rows, Odd q ∧ q < N)
    (hc : ∀ n ∈ cols, Odd n ∧ Squarefree n ∧ n ≤ Q) :
    ∑ q ∈ rows, ‖∑ n ∈ cols,c n*(jacobiSym n q:ℂ)‖^2 ≤
      2*((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*∑ n ∈ cols, ‖c n‖^2 := by
  let B := (N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ)
  have hB : 0 ≤ B := by
    have hh : 0 ≤ (harmonic (Q^2) : ℝ) := by
      rw [harmonic_eq_sum_Icc,Rat.cast_sum]
      exact sum_nonneg (fun _ _ => by simp only [Rat.cast_inv,Rat.cast_natCast]; positivity)
    dsimp only [B]
    positivity
  obtain ⟨b,hb,hswap⟩ := exists_sum_norm_sq_jacobiSym_le_two_mul_swap
    (fun q hq => (hr q hq).1) (fun q hq => (hc q hq).1) c
  have hd := energy_of_transpose_bound rows cols (fun q n => (jacobiSym q n:ℂ)) hB
    (fun a => jacobi_row_large_sieve Q N cols rows a hc (fun q hq => (hr q hq).2)) b
  simp only [hb] at hd
  exact hswap.trans ((mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ)≤2)).trans_eq (mul_assoc ..).symm)

private theorem harmonic_sieve_coefficient {Q N : ℕ} {P X ε : ℝ} (hε : 0 < ε) (hP : 1 ≤ P)
    (hX : 0 ≤ X) (hQ : 1 ≤ Q) (hN : (N:ℝ) ≤ 3*X)
    (hQX : (Q:ℝ)^2 ≤ 4*X) (hQP : (Q:ℝ)^2 ≤ 4*P) :
    (N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ) ≤ (3+4*(1+4^ε/ε))*P^ε*X := by
  have hp := zero_lt_one.trans_le hP
  have hx : 1 ≤ P^ε := Real.one_le_rpow hP hε.le
  have hq : 0 < (Q:ℝ)^2 := pow_pos (Nat.cast_pos.mpr (by omega)) 2
  have hh : (harmonic (Q^2):ℝ) ≤ (1+4^ε/ε)*P^ε := by
    have h := harmonic_le_one_add_log (Q^2)
    rw [Nat.cast_pow] at h
    have hl := (Real.log_le_log hq hQP).trans (Real.log_le_rpow_div (by positivity) hε)
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤4) hp.le] at hl
    calc
      _ ≤ 1+Real.log ((Q:ℝ)^2) := h
      _ ≤ P^ε + (4^ε*P^ε)/ε := add_le_add hx hl
      _ = _ := by ring
  have hN' := hN.trans (le_mul_of_one_le_left (by positivity) hx)
  have hmul := mul_le_mul hQX hh (by
    rw [harmonic_eq_sum_Icc,Rat.cast_sum]
    exact sum_nonneg (fun _ _ => by simp only [Rat.cast_inv,Rat.cast_natCast]; positivity)) (by positivity)
  linarith only [add_le_add hN' hmul]

/-- Heath--Brown's estimate with the quantifiers and normalization of Section 4.2
whenever either side is at least the square of the other. -/
theorem heathBrown_of_square_separation {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (D U : ℝ) (rows cols : Finset ℕ), 1 ≤ D → 1 ≤ U →
      (D^2 ≤ U ∨ U^2 ≤ D) →
      (∀ d ∈ rows, Odd d ∧ Squarefree d ∧ D ≤ d ∧ (d:ℝ)<2*D) →
      (∀ n ∈ cols, Odd n ∧ Squarefree n ∧ (n:ℝ) ≤ U) →
      ∀ c : ℕ → ℂ, ∑ d ∈ rows, ‖∑ n ∈ cols,c n*(jacobiSym n d:ℂ)‖^2 ≤
        K*(D*U)^ε*(D+U)*∑ n ∈ cols, ‖c n‖^2 := by
  let L := 3+4*(1+4^ε/ε)
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨2*L,by positivity,?_⟩
  intro D U rows cols hD hU hsep hr hc c
  have hP := one_le_mul_of_one_le_of_one_le hD hU
  have hpD := zero_lt_one.trans_le hD
  have hpU := zero_lt_one.trans_le hU
  have hDX : (⌊2*D⌋₊:ℝ) ≤ 2*D := Nat.floor_le (by positivity)
  have hUX : (⌊U⌋₊:ℝ) ≤ U := Nat.floor_le hpU.le
  have hX : 0 ≤ D+U := by positivity
  have huProd := le_mul_of_one_le_left hpU.le hD
  have hdProd := le_mul_of_one_le_right hpD.le hU
  have hsum : 0 ≤ ∑ n ∈ cols,‖c n‖^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have hdq : 1 ≤ ⌊2*D⌋₊ := Nat.le_floor (by norm_num; linarith)
  have huq : 1 ≤ ⌊U⌋₊ := Nat.le_floor (by simpa using hU)
  rcases hsep with h | h
  · have hh := jacobi_row_large_sieve ⌊2*D⌋₊ (⌊U⌋₊+1) rows cols c
      (fun q hq => ⟨(hr q hq).1,(hr q hq).2.1,Nat.le_floor (hr q hq).2.2.2.le⟩)
      (fun n hn => Nat.lt_succ_of_le (Nat.le_floor (hc n hn).2.2))
    have hq₂ := (pow_le_pow_left₀ (Nat.cast_nonneg _) hDX 2).trans
      (show (2*D)^2 ≤ 4*U by nlinarith only [h])
    have hk := harmonic_sieve_coefficient hε hP hX hdq (N := ⌊U⌋₊+1)
      (by push_cast; linarith) (by linarith only [hq₂,hpD]) (by linarith only [hq₂,huProd])
    have hbig : L*(D*U)^ε*(D+U) ≤ (2*L)*(D*U)^ε*(D+U) := by
      gcongr; linarith
    exact hh.trans (mul_le_mul_of_nonneg_right (hk.trans hbig) hsum)
  · have hh := jacobi_column_large_sieve ⌊U⌋₊ (⌊2*D⌋₊+1) rows cols c
      (fun q hq => ⟨(hr q hq).1,Nat.lt_succ_of_le (Nat.le_floor (hr q hq).2.2.2.le)⟩)
      (fun n hn => ⟨(hc n hn).1,(hc n hn).2.1,Nat.le_floor (hc n hn).2.2⟩)
    have hq₂ := (pow_le_pow_left₀ (Nat.cast_nonneg _) hUX 2).trans h
    have hk := harmonic_sieve_coefficient hε hP hX huq (N := ⌊2*D⌋₊+1)
      (by push_cast; linarith) (by linarith only [hq₂,hpD,hpU]) (by linarith only [hq₂,hdProd,hpD])
    apply hh.trans
    apply mul_le_mul_of_nonneg_right _ hsum
    exact (mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ)≤2)).trans_eq (by dsimp [L]; ring)

end
end AbcLFunctions
