import AbcLFunctions.JacobiSigmaFourBox
import Mathlib.Data.Finset.NatDivisors

namespace AbcLFunctions.HeathBrown
open Finset
open scoped SchwartzMap FourierTransform ComplexConjugate
noncomputable section

private theorem sum_coprime_divisors {m n : ℕ} (h : m.Coprime n) (f : ℕ → ℂ) :
    ∑ d∈(m*n).divisors,f d = ∑ i∈m.divisors,∑ j∈n.divisors,f (i*j) := by
  rw [h.divisors_mul,sum_map]
  change (∑ p∈(m.divisors ×ˢ n.divisors).attach,f (p.val.1*p.val.2)) = _
  rw [sum_attach (m.divisors ×ˢ n.divisors) (fun p => f (p.1*p.2)),sum_product]

/-- Common divisor kernel in both the tail and nonzero frequencies of Σ₅. -/
def correctionWeight (W : 𝓢(ℝ,ℂ)) (X U Y L : ℝ) (d : ℕ) : ℂ :=
  let I := ∫ x in Set.Ioi (0:ℝ),W (x^2)
  let c := (ArithmeticFunction.moebius d:ℂ)*((X/d:ℝ):ℂ)
  (if Y<(d:ℝ) then -(c*I) else 0) +
    if (d:ℝ)≤Y ∧ U<(d:ℝ) then c*boundedSchwartzSum
      (𝓕 (parabolicRestriction W one_ne_zero)) (X/d) L/2 else 0

theorem sigmaFiveCorrection_eq_divisors (W : 𝓢(ℝ,ℂ)) (k : ℕ) (X U Y L : ℝ) :
    sigmaFiveCorrection W k X U Y L = ∑ d∈k.divisors,correctionWeight W X U Y L d := by
  unfold sigmaFiveCorrection correctionWeight
  simp only [sum_add_distrib,←sum_filter,sum_neg_distrib,sum_div]

private theorem divisor_sum_to_range {m H : ℕ} (hm : 0<m) (hmH : m≤H) (f : ℕ → ℂ) :
    ∑ d∈m.divisors,f d = ∑ d∈Icc 1 H,if d∣m then f d else 0 := by
  rw [←sum_filter]
  congr 1
  ext d
  simp only [Nat.mem_divisors,mem_filter,mem_Icc]
  exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hm,(Nat.le_of_dvd hm h.1).trans hmH⟩,h.1⟩,
    fun h => ⟨h.2,hm.ne'⟩⟩

/-- The two columns now have *separate* divisor conditions, retaining
the coprimality condition and the full complex Jacobi Gram row. -/
def separatedDivisorRow (cols : Finset ℕ) (a : ℕ → ℂ) (v i j : ℕ) : ℂ :=
  ∑ m∈cols,∑ n∈cols,if m.Coprime n ∧ i∣m ∧ j∣n then
    a m*conj (a n)*(jacobiSym v (m*n):ℂ) else 0

/-- Exact separation d=eij, e|2Δ, i|m, j|n, for both actual correction
terms. The common kernel may depend on d and v but no longer on m or n. -/
theorem sigmaFourBox_divisor_separation {Δ H : ℕ} (rows cols : Finset ℕ) (a : ℕ → ℂ)
    (hc : ∀ n∈cols,0<n ∧ n≤H ∧ (2*Δ).Coprime n) (F : ℕ → ℕ → ℂ) :
    sigmaFourBox rows cols a (fun v q => ∑ d∈(2*q*Δ).divisors,F v d) =
      ∑ v∈rows,∑ e∈(2*Δ).divisors,∑ i∈Icc 1 H,∑ j∈Icc 1 H,
        F v (e*(i*j))*separatedDivisorRow cols a v i j := by
  unfold sigmaFourBox
  apply sum_congr rfl
  intro v _
  let D := Icc 1 H
  let G (i j m n : ℕ) := if m.Coprime n ∧ i∣m ∧ j∣n then
    a m*conj (a n)*(jacobiSym v (m*n):ℂ) else 0
  have hentry (m : ℕ) (hm : m∈cols) (n : ℕ) (hn : n∈cols) :
      (if m.Coprime n then a m*star (a n)*(jacobiSym v (m*n):ℂ)*
        ∑ d∈(2*(m*n)*Δ).divisors,F v d else 0) =
      ∑ e∈(2*Δ).divisors,∑ i∈D,∑ j∈D,F v (e*(i*j))*G i j m n := by
    by_cases h : m.Coprime n
    · have hcop := Nat.coprime_mul_iff_right.mpr ⟨(hc m hm).2.2,(hc n hn).2.2⟩
      rw [ite_eq_left h,show 2*(m*n)*Δ=(2*Δ)*(m*n) by ring,sum_coprime_divisors hcop,mul_sum]
      apply sum_congr rfl
      intro e _
      rw [sum_coprime_divisors h,divisor_sum_to_range (hc m hm).1 (hc m hm).2.1,mul_sum]
      apply sum_congr rfl
      intro i _
      by_cases hi : i∣m
      · rw [ite_eq_left hi,divisor_sum_to_range (hc n hn).1 (hc n hn).2.1,mul_sum]
        apply sum_congr rfl
        intro j _
        by_cases hj : j∣n <;> simp [G,h,hi,hj,mul_comm]
      · simp [G,hi]
    · simp [G,h]
  calc
    _ = ∑ m∈cols,∑ n∈cols,∑ e∈(2*Δ).divisors,∑ i∈D,∑ j∈D,F v (e*(i*j))*G i j m n :=
      sum_congr rfl fun m hm => sum_congr rfl fun n hn => hentry m hm n hn
    _ = _ := by
      unfold separatedDivisorRow
      simp only [mul_sum]
      change _ = ∑ e∈(2*Δ).divisors,∑ i∈D,∑ j∈D,∑ m∈cols,∑ n∈cols,F v (e*(i*j))*G i j m n
      conv_lhs => arg 2; ext m; rw [sum_comm]; arg 2; ext e; rw [sum_comm]; arg 2; ext i; rw [sum_comm]
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]

/-- A column sum with one progression constraint i|n and the common
Möbius divisor s|n. -/
def correctionColumn (cols : Finset ℕ) (a : ℕ → ℂ) (v i s : ℕ) : ℂ :=
  ∑ n∈cols,if i∣n ∧ s∣n then a n*(jacobiSym v n:ℂ) else 0

/-- Removing (m,n)=1 gives the actual product of two independently
shortenable column sums for every fixed divisor pair (i,j). -/
theorem separatedDivisorRow_mobius {H : ℕ} (cols : Finset ℕ) (a : ℕ → ℂ)
    (hc : ∀ n∈cols,0<n ∧ n≤H) (v i j : ℕ) :
    separatedDivisorRow cols a v i j =
      ∑ s∈Icc 1 H,(ArithmeticFunction.moebius s:ℂ)*
        correctionColumn cols a v i s*conj (correctionColumn cols a v j s) := by
  let D := Icc 1 H
  let A (n : ℕ) := a n*(jacobiSym v n:ℂ)
  let f (m n s : ℕ) : ℂ := (ArithmeticFunction.moebius s:ℂ)*
    (if i∣m ∧ s∣m then A m else 0)*conj (if j∣n ∧ s∣n then A n else 0)
  have he (m : ℕ) (hm : m∈cols) (n : ℕ) (hn : n∈cols) :
      (if m.Coprime n ∧ i∣m ∧ j∣n then a m*conj (a n)*(jacobiSym v (m*n):ℂ) else 0) =
        ∑ s∈D,f m n s := by
    have hi := gcd_indicator (δ:=1) (m:=n) zero_lt_one (hc m hm).1 (hc m hm).2
    simp only [one_mul] at hi
    have hJ := jacobiSym.mul_right' (v:ℤ) (hc m hm).1.ne' (hc n hn).1.ne'
    by_cases him : i∣m
    · by_cases hjn : j∣n
      · have hprod : a m*conj (a n)*(jacobiSym v (m*n):ℂ) = A m*conj (A n) := by
          rw [hJ,Int.cast_mul]
          simp only [A,map_mul,map_intCast]
          ring
        rw [hprod]
        calc
          _ = (if m.Coprime n then 1 else 0 : ℂ)*(A m*conj (A n)) := by
            by_cases h : m.Coprime n <;> simp [h,him,hjn]
          _ = _ := by
            rw [←hi,sum_mul]
            apply sum_congr rfl
            intro s _
            by_cases hsm : s∣m <;> by_cases hsn : s∣n <;> simp [f,him,hjn,hsm,hsn,mul_assoc]
      · simp [f,hjn]
    · simp [f,him]
  unfold separatedDivisorRow
  calc
    _ = ∑ m∈cols,∑ n∈cols,∑ s∈D,f m n s :=
      sum_congr rfl fun m hm => sum_congr rfl fun n hn => he m hm n hn
    _ = ∑ s∈D,∑ m∈cols,∑ n∈cols,f m n s := by
      conv_lhs => arg 2; ext m; rw [sum_comm]
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro s _
      simp only [correctionColumn,map_sum,mul_sum,sum_mul,f,A]
      rw [sum_comm]

/-- The two correction weights in Σ₅, applied to the original three
indices and then split into the separate columns from Lemma 10. -/
theorem sigmaFourBox_correction_factorization {Δ H : ℕ} (W : 𝓢(ℝ,ℂ))
    (rows cols : Finset ℕ) (a : ℕ → ℂ) (X : ℕ → ℝ) (U Y L : ℝ)
    (hc : ∀ n∈cols,0<n ∧ n≤H ∧ (2*Δ).Coprime n) :
    sigmaFourBox rows cols a (fun v q => sigmaFiveCorrection W (2*q*Δ) (X v) U Y L) =
      ∑ v∈rows,∑ e∈(2*Δ).divisors,∑ i∈Icc 1 H,∑ j∈Icc 1 H,
        correctionWeight W (X v) U Y L (e*(i*j)) *
        ∑ s∈Icc 1 H,(ArithmeticFunction.moebius s:ℂ)*
          correctionColumn cols a v i s*conj (correctionColumn cols a v j s) := by
  simp_rw [sigmaFiveCorrection_eq_divisors]
  rw [sigmaFourBox_divisor_separation rows cols a hc]
  simp_rw [separatedDivisorRow_mobius cols a (fun n hn => ⟨(hc n hn).1,(hc n hn).2.1⟩)]

/-- The squared mass of the coefficients restricted by i|n and s|n. -/
def correctionMass (cols : Finset ℕ) (a : ℕ → ℂ) (i s : ℕ) : ℝ :=
  ∑ n∈cols.filter (fun n => i∣n ∧ s∣n),‖a n‖^2

private theorem correctionColumn_energy (rows cols : Finset ℕ) (a : ℕ → ℂ)
    (hc : ∀ n∈cols,0<n) (i s : ℕ) {L : ℝ}
    (h : ∀ b : ℕ → ℂ, energy rows (quotientColumns cols i) (fun _ => 1) b ≤
      L*∑ n∈quotientColumns cols i,‖b n‖^2) :
    ∑ v∈rows,‖correctionColumn cols a v i s‖^2 ≤ L*correctionMass cols a i s := by
  let b (n : ℕ) : ℂ := if s∣n then a n else 0
  have hb := quotient_energy_le rows cols (fun _ => 1) b (e:=i) (fun _ _ => zero_le_one) hc
  have hh := h (fun n => b (i*n))
  rw [quotient_mass] at hh
  apply le_trans (le_of_eq ?_) ((hb.trans hh).trans_eq ?_)
  · simp only [energy,one_mul,correctionColumn,sum_filter]
    congr 1
    ext v
    congr 2
    apply sum_congr rfl
    intro n _
    by_cases hi : i∣n <;> by_cases hs : s∣n <;> simp [b,hi,hs]
  · congr 1
    simp only [correctionMass,sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases hi : i∣n <;> by_cases hs : s∣n <;> simp [b,hi,hs]

/-- Cauchy-Schwarz on a fixed divisor pair after the Möbius expansion.
Both large-sieve bounds concern the genuinely shortened column sets. -/
theorem correctionColumn_bilinear_bound (rows cols : Finset ℕ) (a : ℕ → ℂ)
    (hc : ∀ n∈cols,0<n) (i j s : ℕ) (c : ℕ → ℂ) {E L₁ L₂ : ℝ}
    (hE : 0≤E) (hrow : ∀ v∈rows,‖c v‖≤E)
    (h₁ : ∀ b : ℕ → ℂ, energy rows (quotientColumns cols i) (fun _ => 1) b ≤
      L₁*∑ n∈quotientColumns cols i,‖b n‖^2)
    (h₂ : ∀ b : ℕ → ℂ, energy rows (quotientColumns cols j) (fun _ => 1) b ≤
      L₂*∑ n∈quotientColumns cols j,‖b n‖^2) :
    ‖∑ v∈rows,c v*correctionColumn cols a v i s*conj (correctionColumn cols a v j s)‖ ≤
      E*Real.sqrt (L₁*correctionMass cols a i s)*Real.sqrt (L₂*correctionMass cols a j s) := by
  let f (v : ℕ) := ‖correctionColumn cols a v i s‖
  let g (v : ℕ) := ‖correctionColumn cols a v j s‖
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ v∈rows,E*(f v*g v) := by
      apply sum_le_sum
      intro v hv
      simp only [norm_mul,Complex.norm_conj]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (hrow v hv) (by positivity)
    _ = E*(∑ v∈rows,f v*g v) := (mul_sum ..).symm
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hE
      apply (Real.sum_mul_le_sqrt_mul_sqrt rows f g).trans
      exact mul_le_mul (Real.sqrt_le_sqrt (correctionColumn_energy rows cols a hc i s h₁))
        (Real.sqrt_le_sqrt (correctionColumn_energy rows cols a hc j s h₂))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end
end AbcLFunctions.HeathBrown
