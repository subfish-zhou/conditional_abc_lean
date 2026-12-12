import AbcLFunctions.JacobiUnbalancedSieve
import AbcLFunctions.DirichletRearrangement
import AbcLFunctions.DivisorMajorant
import Mathlib.NumberTheory.Chebyshev

namespace AbcLFunctions
open Finset DirichletSide
noncomputable section

private theorem squarefreePart_of_mul_sq {r m : ℕ} (hr : Squarefree r) (hm : 0 < m) :
    squarefreePart (r*m^2) = r ∧ squarePart (r*m^2) = m := by
  let x : {i : ℕ × ℕ // Squarefree i.1 ∧ 0 < i.2 ∧ (i.1*i.2).Coprime 1} :=
    ⟨(r,m),hr,hm,Nat.coprime_one_right _⟩
  have h := congrArg Subtype.val ((squarefreeIndexEquiv 1).left_inv x)
  exact Prod.mk.inj h

private theorem jacobi_mul_square {r m q : ℕ} (hq : q ≠ 0) :
    (jacobiSym (r*m^2:ℕ) q : ℂ) = if m.Coprime q then (jacobiSym r q:ℂ) else 0 := by
  push_cast
  rw [jacobiSym.mul_left,Int.cast_mul]
  by_cases hm : m.Coprime q
  · rw [ite_eq_left hm,jacobiSym.sq_one' (by simpa only [Int.gcd_natCast_natCast] using hm)]
    simp
  · rw [ite_eq_right hm,jacobiSym.pow_left,((jacobiSym.eq_zero_iff (a := (m:ℤ))).mpr ⟨hq,by
        simpa only [Int.gcd_natCast_natCast] using hm⟩)]
    norm_num

/-- Extend the column support from r to rm². For each row q the enlarged
sum gains exactly one copy per multiplier coprime to q. -/
theorem jacobi_square_amplification (Q U R : ℕ) (rows cols mult : Finset ℕ) (c : ℕ → ℂ)
    (hr : ∀ q ∈ rows, Odd q ∧ Squarefree q ∧ q ≤ Q)
    (hc : ∀ r ∈ cols, Squarefree r ∧ r ≤ U) (hm : ∀ m ∈ mult, 0 < m ∧ m ≤ R) :
    ∑ q ∈ rows, ((mult.filter (fun m => m.Coprime q)).card:ℝ)^2 *
        ‖∑ r ∈ cols,c r*(jacobiSym r q:ℂ)‖^2 ≤
      ((U*R^2+1:ℕ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ)) *
        mult.card * ∑ r ∈ cols, ‖c r‖^2 := by
  classical
  let prod := cols ×ˢ mult
  let idx (i : ℕ × ℕ) := i.1*i.2^2
  let a (v : ℕ) := c (squarefreePart v)
  have hparts (i : ℕ × ℕ) (hi : i ∈ prod) :
      squarefreePart (idx i) = i.1 ∧ squarePart (idx i) = i.2 :=
    squarefreePart_of_mul_sq (hc i.1 (mem_product.mp hi).1).1 (hm i.2 (mem_product.mp hi).2).1
  have hinj : Set.InjOn idx (↑prod) := by
    intro i hi j hj he
    exact Prod.ext ((hparts i hi).1.symm.trans ((congrArg squarefreePart he).trans (hparts j hj).1))
      ((hparts i hi).2.symm.trans ((congrArg squarePart he).trans (hparts j hj).2))
  have ha (i : ℕ × ℕ) (hi : i ∈ prod) : a (idx i) = c i.1 :=
    congrArg c (hparts i hi).1
  have h := jacobi_row_large_sieve Q (U*R^2+1) rows (prod.image idx) a hr (fun v hv => by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact Nat.lt_succ_of_le (Nat.mul_le_mul (hc i.1 (mem_product.mp hi).1).2
      (Nat.pow_le_pow_left (hm i.2 (mem_product.mp hi).2).2 2)))
  have henergy : (∑ v ∈ prod.image idx,‖a v‖^2) = mult.card * ∑ r ∈ cols,‖c r‖^2 := by
    rw [sum_image hinj]
    calc
      _ = ∑ i ∈ prod, ‖c i.1‖^2 := sum_congr rfl (fun i hi => by rw [ha i hi])
      _ = _ := by simp [prod,sum_product,mul_sum]
  have hrow (q : ℕ) (hq : q ∈ rows) :
      (∑ v ∈ prod.image idx,a v*(jacobiSym v q:ℂ)) =
        ((mult.filter (fun m => m.Coprime q)).card : ℂ)*∑ r ∈ cols,c r*(jacobiSym r q:ℂ) := by
    rw [sum_image hinj]
    calc
      _ = ∑ i ∈ prod, if i.2.Coprime q then c i.1*(jacobiSym i.1 q:ℂ) else 0 := by
        apply sum_congr rfl
        intro i hi
        rw [ha i hi,jacobi_mul_square (hr q hq).2.1.ne_zero]
        split_ifs <;> simp
      _ = _ := by
        rw [show prod = cols ×ˢ mult from rfl,sum_product,mul_sum]
        apply sum_congr rfl
        intro r _
        rw [← sum_filter]
        simp
  calc
    _ = ∑ q ∈ rows,‖∑ v ∈ prod.image idx,a v*(jacobiSym v q:ℂ)‖^2 := by
      apply sum_congr rfl
      intro q hq
      rw [hrow q hq,norm_mul,mul_pow]
      simp
    _ ≤ _ := h
    _ = _ := by rw [henergy]; ring

private def primeAmplifiers (R : ℕ) : Finset ℕ :=
  insert 1 ((range (R+1)).filter Nat.Prime)

private theorem primeAmplifiers_size (R : ℕ) :
    (primeAmplifiers R).card = R.primeCounting+1 := by
  rw [primeAmplifiers,card_insert_of_notMem (by simp [Nat.not_prime_one])]
  simp only [Nat.primeCounting,Nat.primeCounting',Nat.count_eq_card_filter_range]

private theorem primeAmplifiers_coverage (R q : ℕ) (hq : q ≠ 0) :
    (primeAmplifiers R).card ≤ (1+q.divisors.card)*
      ((primeAmplifiers R).filter (fun m => m.Coprime q)).card := by
  let P := primeAmplifiers R
  let G := P.filter (fun m => m.Coprime q)
  have hg : 1 ≤ G.card := card_pos.mpr ⟨1, mem_filter.mpr ⟨mem_insert_self _ _,Nat.coprime_one_left _⟩⟩
  have hbad : (P.filter (fun m => ¬m.Coprime q)) ⊆ q.divisors := by
    intro m hm
    obtain ⟨hp,hnc⟩ := mem_filter.mp hm
    rcases mem_insert.mp hp with rfl | hp
    · exact False.elim (hnc (Nat.coprime_one_left _))
    · exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hp).2.dvd_iff_not_coprime.mpr hnc,hq⟩
  have hsplit := card_filter_add_card_filter_not (s := P) (fun m => m.Coprime q)
  have hle := card_le_card hbad
  change P.card ≤ (1+q.divisors.card)*G.card
  rw [add_mul,one_mul]
  have hmul := Nat.le_mul_of_pos_right q.divisors.card hg
  change G.card + _ = P.card at hsplit
  omega

/-- The loss from primes dividing each row modulus is at most a divisor
factor, uniformly over arbitrary coefficients and squarefree columns. -/
theorem jacobi_prime_square_amplification {Q U R : ℕ} (hR : 1 ≤ R) (rows cols : Finset ℕ)
    (c : ℕ → ℂ) (hr : ∀ q ∈ rows, Odd q ∧ Squarefree q ∧ q ≤ Q)
    (hc : ∀ r ∈ cols, Squarefree r ∧ r ≤ U) {T : ℝ}
    (hT : ∀ q ∈ rows, (q.divisors.card:ℝ)+1 ≤ T) :
    ((R.primeCounting:ℝ)+1) * ∑ q ∈ rows, ‖∑ r ∈ cols,c r*(jacobiSym r q:ℂ)‖^2 ≤
      T^2 * ((U*R^2+1:ℕ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ)) * ∑ r ∈ cols, ‖c r‖^2 := by
  let P := primeAmplifiers R
  let E (q : ℕ) := ‖∑ r ∈ cols,c r*(jacobiSym r q:ℂ)‖^2
  let G (q : ℕ) := (P.filter (fun m => m.Coprime q)).card
  let B := ((U*R^2+1:ℕ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))
  have h := jacobi_square_amplification Q U R rows cols P c hr hc (fun m hm => by
    rcases mem_insert.mp hm with rfl|hp
    · exact ⟨by decide,hR⟩
    · exact ⟨(mem_filter.mp hp).2.pos,Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)⟩)
  have hcov (q : ℕ) (hq : q ∈ rows) : (P.card:ℝ) ≤ T*G q := by
    have h₁ := primeAmplifiers_coverage R q (hr q hq).2.1.ne_zero
    have h₂ : (P.card:ℝ) ≤ ((q.divisors.card:ℝ)+1)*G q := by
      exact_mod_cast (by simpa [add_comm] using h₁ : P.card ≤ (q.divisors.card+1)*G q)
    exact h₂.trans (mul_le_mul_of_nonneg_right (hT q hq) (Nat.cast_nonneg _))
  have hmain : (P.card:ℝ)^2*(∑ q ∈ rows,E q) ≤ T^2*(B*P.card*∑ r ∈ cols,‖c r‖^2) := by
    calc
      _ ≤ T^2*∑ q ∈ rows, (G q:ℝ)^2 * E q := by
        simp only [mul_sum]
        apply sum_le_sum
        intro q hq
        have he := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (hcov q hq) 2) (show 0 ≤ E q from sq_nonneg _)
        simpa only [mul_pow,mul_assoc] using he
      _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg _)
  have hp : 0 < (P.card:ℝ) := by rw [show P = _ from rfl,primeAmplifiers_size,Nat.cast_add,Nat.cast_one]; positivity
  have hfinal : (P.card:ℝ)*(∑ q ∈ rows,E q) ≤ T^2*B*∑ r ∈ cols,‖c r‖^2 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [hmain]
  simpa only [P,primeAmplifiers_size,Nat.cast_add,Nat.cast_one,E,B] using hfinal

/-- At balanced scale X=R², prime-square amplification gives
Oε(X^(3/2+ε)) for arbitrary squarefree input columns. -/
theorem jacobi_balanced_square_scale {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (R : ℕ), 4 ≤ R → ∀ (rows cols : Finset ℕ) (c : ℕ → ℂ),
      (∀ q ∈ rows, Odd q ∧ Squarefree q ∧ q ≤ R^2) →
      (∀ n ∈ cols, Squarefree n ∧ n ≤ R^2) →
      ∑ q ∈ rows, ‖∑ n ∈ cols,c n*(jacobiSym n q:ℂ)‖^2 ≤
        K*((R:ℝ)^2)^(3/2+ε)*∑ n ∈ cols,‖c n‖^2 := by
  let e := ε/3
  have he : 0 < e := by dsimp [e]; linarith
  obtain ⟨A,hA,htau⟩ := cardDivisors_le_rpow he
  let J := (e*Real.log 2)⁻¹
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hJ : 0 < J := inv_pos.mpr (mul_pos he hlog2)
  let L := 3+4/e
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨J*(A+1)^2*L,by positivity,?_⟩
  intro R hR rows cols c hr hc
  let X : ℝ := R
  let Y := X^e
  let P := (R.primeCounting:ℝ)+1
  let E := ∑ q ∈ rows, ‖∑ n ∈ cols,c n*(jacobiSym n q:ℂ)‖^2
  let S := ∑ n ∈ cols,‖c n‖^2
  have hX : 1 ≤ X := by dsimp [X]; exact_mod_cast (by omega : 1 ≤ R)
  have hX1 : 1 < X := by dsimp [X]; exact_mod_cast (by omega : 1 < R)
  have hp := zero_lt_one.trans_le hX
  have hY : 1 ≤ Y := Real.one_le_rpow hX he.le
  have hy := zero_lt_one.trans_le hY
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hE : 0 ≤ E := sum_nonneg (fun _ _ => sq_nonneg _)
  have hS : 0 ≤ S := sum_nonneg (fun _ _ => sq_nonneg _)
  have hlog : Real.log X ≤ Y/e := Real.log_le_rpow_div hp.le he
  have hpi : X ≤ J*Y*P := by
    have h := (div_le_iff₀ (Real.log_pos hX1)).mp (Chebyshev.pi_ge_of_four_le hR)
    change X*Real.log 2 ≤ (R.primeCounting:ℝ)*Real.log X at h
    have hh := h.trans (mul_le_mul (by dsimp [P]; linarith : (R.primeCounting:ℝ) ≤ P)
      hlog (Real.log_nonneg hX) hP)
    apply le_of_mul_le_mul_right _ hlog2
    calc
      _ ≤ _ := hh
      _ = _ := by dsimp [J]; field_simp
  have hT (q : ℕ) (hq : q ∈ rows) : (q.divisors.card:ℝ)+1 ≤ (A+1)*Y^2 := by
    have h := Real.rpow_le_rpow (Nat.cast_nonneg q)
      (by dsimp only [X]; exact_mod_cast (hr q hq).2.2 : (q:ℝ) ≤ X^2) he.le
    have hx2 : (X^2)^e = Y^2 := by
      dsimp only [Y]
      rw [←Real.rpow_natCast X 2, ←Real.rpow_mul hp.le,
        ←Real.rpow_mul_natCast hp.le]
      congr 1
      ring
    rw [hx2] at h
    have hq' := (htau q).trans (mul_le_mul_of_nonneg_left h hA.le)
    nlinarith only [hq',one_le_pow₀ hY (n:=2)]
  have hB : ((R^2*R^2+1:ℕ)+((R^2:ℕ):ℝ)^2*(harmonic ((R^2)^2):ℝ)) ≤ L*X^4*Y := by
    have hh := harmonic_le_one_add_log ((R^2)^2)
    simp only [Nat.cast_pow,Real.log_pow] at hh
    change (harmonic ((R^2)^2):ℝ) ≤ 1+2*(2*Real.log X) at hh
    have hh' : (harmonic ((R^2)^2):ℝ) ≤ (1+4/e)*Y := by
      calc
        _ ≤ 1+2*(2*Real.log X) := hh
        _ ≤ Y+2*(2*(Y/e)) := by gcongr
        _ = _ := by ring
    push_cast
    change X^2*X^2+1+(X^2)^2*_ ≤ _
    have hx4 : 1 ≤ X^4 := one_le_pow₀ hX
    have hxy := le_mul_of_one_le_right (by positivity : 0 ≤ X^4) hY
    have hm := mul_le_mul_of_nonneg_left hh' (by positivity : 0 ≤ X^4)
    dsimp only [L]
    linarith only [hm,hxy,hx4]
  have hamp := jacobi_prime_square_amplification (Q:=R^2) (U:=R^2) (R:=R)
    (by omega) rows cols c hr hc hT
  change P*E ≤ ((A+1)*Y^2)^2*_*S at hamp
  have hbound : P*E ≤ ((A+1)*Y^2)^2*(L*X^4*Y)*S :=
    hamp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (sq_nonneg _)) hS)
  have hpow : X^3*Y^6 = (X^2)^(3/2+ε) := by
    dsimp only [Y]
    rw [← Real.rpow_natCast X 3,← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp,
      ← Real.rpow_natCast X 2,← Real.rpow_mul hp.le]
    congr 1
    dsimp only [e]
    norm_num
    ring
  change E ≤ J*(A+1)^2*L*(X^2)^(3/2+ε)*S
  rw [← hpow]
  apply le_of_mul_le_mul_left _ hp
  calc
    X*E ≤ (J*Y*P)*E := mul_le_mul_of_nonneg_right hpi hE
    _ = J*Y*(P*E) := mul_assoc .. 
    _ ≤ J*Y*(((A+1)*Y^2)^2*(L*X^4*Y)*S) :=
      mul_le_mul_of_nonneg_left hbound (mul_nonneg hJ.le hy.le)
    _ = _ := by ring

/-- On the full balanced box q,n ≤ X the squared Jacobi operator norm
is Oε(X^(3/2+ε)), uniformly in real X ≥ 1 and arbitrary complex coefficients.
The Heath--Brown bound in the same box is Oε(X^(1+ε)). -/
theorem jacobi_balanced_three_halves {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ), 1 ≤ X → ∀ (rows cols : Finset ℕ) (c : ℕ → ℂ),
      (∀ q ∈ rows, Odd q ∧ Squarefree q ∧ (q:ℝ) ≤ X) →
      (∀ n ∈ cols, Squarefree n ∧ (n:ℝ) ≤ X) →
      ∑ q ∈ rows, ‖∑ n ∈ cols,c n*(jacobiSym n q:ℂ)‖^2 ≤
        C*X^(3/2+ε)*∑ n ∈ cols,‖c n‖^2 := by
  let e := 3/2+ε
  have he : 0 ≤ e := by dsimp [e]; linarith
  obtain ⟨K,hK,h⟩ := jacobi_balanced_square_scale hε
  refine ⟨K*36^e,by positivity,?_⟩
  intro X hX rows cols c hr hc
  let R := ⌈Real.sqrt X⌉₊+4
  have hR : 4 ≤ R := Nat.le_add_left _ _
  have hsr : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr hX
  have hs := Real.sq_sqrt (zero_le_one.trans hX)
  have hlo : Real.sqrt X ≤ (R:ℝ) := by
    dsimp only [R]; push_cast; linarith only [Nat.le_ceil (Real.sqrt X)]
  have hhi : (R:ℝ) ≤ 6*Real.sqrt X := by
    dsimp only [R]; push_cast
    linarith only [Nat.ceil_lt_add_one (Real.sqrt_nonneg X),hsr]
  have h₁ := pow_le_pow_left₀ (Real.sqrt_nonneg X) hlo 2
  rw [hs] at h₁
  have h₂ : (R:ℝ)^2 ≤ 36*X := by
    simpa only [mul_pow,hs,show (6:ℝ)^2=36 by norm_num] using
      pow_le_pow_left₀ (Nat.cast_nonneg _) hhi 2
  have hh := h R hR rows cols c (fun q hq => ⟨(hr q hq).1,(hr q hq).2.1,by
    exact_mod_cast ((hr q hq).2.2.trans h₁)⟩) (fun n hn => ⟨(hc n hn).1,by
    exact_mod_cast ((hc n hn).2.trans h₁)⟩)
  apply hh.trans
  have hpow := Real.rpow_le_rpow (sq_nonneg (R:ℝ)) h₂ he
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤36) (zero_le_one.trans hX)] at hpow
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun _ _ => sq_nonneg _))
  exact (mul_le_mul_of_nonneg_left hpow hK.le).trans_eq (mul_assoc ..).symm

end
end AbcLFunctions
