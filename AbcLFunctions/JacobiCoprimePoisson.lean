import AbcLFunctions.JacobiPoisson
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient

namespace AbcLFunctions
open Finset ArithmeticFunction
open scoped FourierTransform SchwartzMap

private theorem mobius_sum_divisors (k : ℕ) :
    ∑ d ∈ k.divisors,(moebius d:ℂ) = if k=1 then 1 else 0 := by
  have h := DFunLike.congr_fun (coe_zeta_mul_moebius : _ = _) k
  rw [coe_zeta_mul_apply, ArithmeticFunction.one_apply] at h
  exact_mod_cast h

theorem coprime_mobius (k : ℕ) (hk : k ≠ 0) (n : ℤ) :
    ∑ d ∈ k.divisors, (if (d:ℤ) ∣ n then (moebius d:ℂ) else 0) =
      if k.Coprime n.natAbs then 1 else 0 := by
  rw [← sum_filter,← mobius_sum_divisors (k.gcd n.natAbs)]
  congr 1
  ext d
  have hg : k.gcd n.natAbs ≠ 0 := Nat.gcd_ne_zero_left hk
  simp [Nat.mem_divisors,Int.natCast_dvd,Nat.dvd_gcd_iff,hk,hg]

private theorem lattice_multiples (d : ℕ) (hd : 0 < d) (W : 𝓢(ℝ,ℂ)) (X : ℝ) :
    (∑' n : ℤ, if (d:ℤ) ∣ n then W ((n:ℝ)/X) else 0) =
     ∑' m : ℤ, W ((d:ℝ)*m/X) := by
  let u (m : ℤ) := if (d:ℤ) ∣ m then W ((m:ℝ)/X) else 0
  have h := (mul_right_injective₀ (Int.natCast_ne_zero.mpr hd.ne')).tsum_eq
      (f:=u) (by
        intro n hn
        have hg : (d:ℤ) ∣ n := by
          by_contra hh
          exact hn (ite_eq_right hh)
        obtain ⟨m,hm⟩ := hg
        exact ⟨m,hm.symm⟩)
  rw [← h]
  apply tsum_congr
  intro m
  simp [u,Int.cast_mul]

private theorem poisson_multiples (d : ℕ) (hd : 0 < d) (W : 𝓢(ℝ,ℂ)) {X : ℝ} (hX : 0 < X) :
    (∑' m : ℤ, W ((d:ℝ)*m/X)) =
      ((X/d:ℝ):ℂ) * ∑' l : ℤ,(𝓕 W) ((l:ℝ)*X/d) := by
  have h := periodic_poisson_scaled (q:=1) (fun _ => (1:ℂ)) W (div_pos hX (Nat.cast_pos.mpr hd))
  have hf (l : ℤ) : ZMod.dft (fun _ : ZMod 1 => (1:ℂ)) (-(l:ZMod 1)) = 1 := by
    simp [ZMod.dft_apply]
    exact (congrArg (fun z : ZMod 1 => ZMod.stdAddChar z) (Subsingleton.elim _ 0)).trans
      ZMod.stdAddChar.map_zero_eq_one
  simp only [Nat.cast_one,div_one,hf,mul_one,one_mul] at h
  have harg (m : ℤ) : (m:ℝ)/(X/d) = d*m/X := by
    field_simp
  have hdual (l : ℤ) : (l:ℝ)*(X/d) = l*X/d := by ring
  simpa only [harg,hdual] using h

/-- The exact divisor split in the proof of Heath--Brown's Lemma 13: Poisson
summation is applied to small divisors while large divisors stay on the
original lattice. There is no squarefreeness condition on k. -/
theorem heathBrown_coprime_poisson_split (k : ℕ) (hk : k ≠ 0) (W : 𝓢(ℝ,ℂ)) {X : ℝ}
    (hX : 0 < X) (Y : ℝ) :
    (∑' n : ℤ, if k.Coprime n.natAbs then W ((n:ℝ)/X) else 0) =
      ∑ d ∈ k.divisors, (moebius d:ℂ) * (if (d:ℝ) ≤ Y then
        ((X/d:ℝ):ℂ)*∑' l : ℤ, (𝓕 W) ((l:ℝ)*X/d)
        else ∑' m : ℤ, W ((d:ℝ)*m/X)) := by
  classical
  let u (d : ℕ) (n : ℤ) := if (d:ℤ) ∣ n then W ((n:ℝ)/X) else 0
  have hu (d : ℕ) : Summable (u d) := by
    apply Summable.of_norm
    apply (schwartz_summable_scaled_lattice W hX).norm.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro n
    dsimp only [u]
    split_ifs <;> simp
  calc
    _ = ∑' n : ℤ,∑ d ∈ k.divisors,(moebius d:ℂ)*u d n := by
      apply tsum_congr
      intro n
      have he := congrArg (fun z : ℂ => z*W ((n:ℝ)/X)) (coprime_mobius k hk n)
      simpa only [sum_mul,ite_mul,mul_ite,zero_mul,one_mul,mul_zero,u] using he.symm
    _ = ∑ d ∈ k.divisors,(moebius d:ℂ)*∑' n : ℤ,u d n := by
      rw [Summable.tsum_finsetSum (fun d _ => (hu d).mul_left (moebius d:ℂ))]
      simp only [tsum_mul_left]
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      rw [show (∑' n : ℤ,u d n) = _ from lattice_multiples d (Nat.pos_of_mem_divisors hd) W X]
      split_ifs
      · rw [poisson_multiples d (Nat.pos_of_mem_divisors hd) W hX]
      · rfl

/-- The coefficient of the zero Fourier frequency in (15). -/
theorem coprime_poisson_density {k : ℕ} (hk : 0 < k) :
    ∑ d ∈ k.divisors, (moebius d:ℂ)/(d:ℂ) = (k.totient:ℂ)/k := by
  have hf (n : ℕ) (_ : 0 < n) : ∑ d ∈ n.divisors,(d.totient:ℂ) = (n:ℂ) := by
    exact_mod_cast Nat.sum_totient n
  have h := (sum_eq_iff_sum_mul_moebius_eq (f:=fun d : ℕ => (d.totient:ℂ))
    (g:=fun n : ℕ => (n:ℂ))).mp hf k hk
  rw [Nat.sum_divisorsAntidiagonal (fun i j => (moebius i:ℂ)*(j:ℂ))] at h
  rw [← h,Finset.sum_div]
  apply sum_congr rfl
  intro d hd
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) (Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne')]
  field_simp [(Nat.cast_ne_zero.mpr hk.ne' : (k:ℂ) ≠ 0)]


/-- The nonzero frequencies at spacing a. -/
noncomputable def puncturedSchwartzSum (W : 𝓢(ℝ,ℂ)) (a : ℝ) : ℂ :=
  ∑' l : ℤ, if l=0 then 0 else W ((l:ℝ)*a)

private theorem split_zero (W : 𝓢(ℝ,ℂ)) {a : ℝ} (ha : 0 < a) :
    (∑' l : ℤ,W ((l:ℝ)*a)) = W 0 + puncturedSchwartzSum W a := by
  have h := schwartz_summable_scaled_lattice W (inv_pos.mpr ha)
  simp only [div_inv_eq_mul] at h
  simpa only [puncturedSchwartzSum,Int.cast_zero,zero_mul] using h.tsum_eq_add_tsum_ite 0

/-- The first three terms of Heath-Brown (15), with both nonzero frequency
sums retained exactly, before cutting the middle frequencies at L. -/
theorem heathBrown_coprime_poisson_main_terms {k : ℕ} (hk : 2 ≤ k)
    (W : 𝓢(ℝ,ℂ)) {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    (∑' n : ℤ, if k.Coprime n.natAbs then W ((n:ℝ)/X) else 0) =
      ((k.totient:ℂ)/k)*X*(𝓕 W) 0 -
      W 0*(∑ d ∈ k.divisors.filter (fun d : ℕ => (d:ℝ) ≤ Y),(moebius d:ℂ)) -
      (∑ d ∈ k.divisors.filter (fun d : ℕ => ¬(d:ℝ) ≤ Y),
        (moebius d:ℂ)*((X/d:ℝ):ℂ)*(𝓕 W) 0) +
      (∑ d ∈ k.divisors.filter (fun d : ℕ => (d:ℝ) ≤ Y),
        (moebius d:ℂ)*((X/d:ℝ):ℂ)*puncturedSchwartzSum (𝓕 W) (X/d)) +
      (∑ d ∈ k.divisors.filter (fun d : ℕ => ¬(d:ℝ) ≤ Y),
        (moebius d:ℂ)*puncturedSchwartzSum W (d/X)) := by
  classical
  have hk' : 0 < k := by omega
  rw [heathBrown_coprime_poisson_split k hk'.ne' W hX Y,← coprime_poisson_density hk']
  have hzero := mobius_sum_divisors k
  simp only [ite_eq_right (by omega : k ≠ 1)] at hzero
  have hz : (∑ d ∈ k.divisors,(moebius d:ℂ)*W 0) = 0 := by rw [←sum_mul,hzero,zero_mul]
  conv_rhs => rw [← add_zero (_+_),← hz]
  simp only [sum_filter,mul_sum,sum_mul,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  have hd' := (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd) : 0 < (d:ℝ))
  by_cases hy : (d:ℝ) ≤ Y
  · simp only [hy,ite_true,not_true_eq_false,ite_false,Complex.ofReal_div,Complex.ofReal_natCast]
    simp only [mul_div_assoc]
    rw [split_zero (𝓕 W) (div_pos hX hd')]
    ring
  · simp only [hy,ite_false,not_false_eq_true,ite_true,Complex.ofReal_div,Complex.ofReal_natCast]
    have he (m : ℤ) : (d:ℝ)*m/X = (m:ℝ)*(d/X) := by ring
    simp only [he]
    rw [split_zero W (div_pos hd' hX)]
    ring


end AbcLFunctions
