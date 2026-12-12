import AbcLFunctions.Curves
import Mathlib.NumberTheory.Padics.PadicNorm

namespace AbcLFunctions
namespace AbcTriple
noncomputable section

/-- The change of coordinate sends the three marked points to 0, 1/2 and 1. -/
def ridoutCoordinate (t : AbcTriple) : ℚ := (t.a : ℚ) / (t.a + t.c)

theorem ridoutCoordinate_num_den (t : AbcTriple) :
    t.ridoutCoordinate.num = t.a ∧ t.ridoutCoordinate.den = t.a+t.c := by
  have h : t.a.Coprime (t.a+t.c) := by simpa using t.coprime_ac
  let q : ℚ := ⟨t.a,t.a+t.c,(Nat.add_pos_left t.a_pos _).ne',by simpa using h⟩
  have he : t.ridoutCoordinate = q := by simpa [ridoutCoordinate,q] using q.num_div_den
  rw [he]
  exact ⟨rfl,rfl⟩

theorem ridoutCoordinate_injective : Function.Injective ridoutCoordinate := by
  intro x y h
  obtain ⟨hxa,hxc⟩ := x.ridoutCoordinate_num_den
  obtain ⟨hya,hyc⟩ := y.ridoutCoordinate_num_den
  have ha : x.a = y.a := by exact_mod_cast hxa.symm.trans ((congrArg Rat.num h).trans hya)
  have hac := hxc.symm.trans ((congrArg Rat.den h).trans hyc)
  have hc : x.c = y.c := by omega
  have hx := x.add_eq
  have hy := y.add_eq
  have hb : x.b = y.b := by omega
  cases x
  cases y
  simp_all

/-- The finite-place targets for the three coprime entries of the triple. -/
def ridoutTarget (t : AbcTriple) (p : ℕ) : ℚ :=
  if p ∣ t.a then 0 else if p ∣ t.b then 1 / 2 else 1

private theorem prime_avoids {a b p : ℕ} (hp : p.Prime) (h : a.Coprime b) (ha : p ∣ a) :
    ¬ p ∣ b := fun hb => hp.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd ha hb)

private theorem padicNorm_den_of_dvd_b {t : AbcTriple} {p : ℕ} (hp : p.Prime)
    (hb : p ∣ t.b) (hne : p ≠ 2) : padicNorm p (t.a + t.c : ℚ) = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [← Nat.cast_add, padicNorm.nat_eq_one_iff]
  intro hd
  rw [← t.add_eq, ← Nat.add_assoc, ← two_mul] at hd
  have := hp.dvd_mul.mp ((Nat.dvd_add_left hb).mp hd)
  rcases this with h | h
  · exact hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  · exact prime_avoids hp t.coprime_ab h hb

theorem ridout_finite_place_bound (t : AbcTriple) (p : ℕ) (hp : p.Prime) :
    min 1 (padicNorm p (t.ridoutCoordinate - t.ridoutTarget p)) ≤
      (if p = 2 then 4 else 1) * padicNorm p ((t.a * t.b * t.c : ℕ) : ℚ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have ha := t.a_pos
  have hc := t.c_pos
  have hd : (t.a + t.c : ℚ) ≠ 0 := by positivity
  have hg : (t.a : ℚ) + t.c = 2 * t.a + t.b := by rw [← t.add_eq]; push_cast; ring
  have hconst : 1 ≤ (if p = 2 then 4 else 1 : ℚ) := by split <;> norm_num
  push_cast
  rw [padicNorm.mul, padicNorm.mul]
  by_cases hpa : p ∣ t.a
  · have hpc := prime_avoids hp t.coprime_ac hpa
    have hpb := prime_avoids hp t.coprime_ab hpa
    have hden : padicNorm p (t.a + t.c : ℚ) = 1 := by
      rw [← Nat.cast_add, padicNorm.nat_eq_one_iff]
      exact fun h => hpc ((Nat.dvd_add_right hpa).mp h)
    simp only [ridoutCoordinate,ridoutTarget,ite_eq_left hpa, sub_zero, padicNorm.div, hden, div_one, mul_one,
      (padicNorm.nat_eq_one_iff _).mpr hpc,(padicNorm.nat_eq_one_iff _).mpr hpb]
    exact (min_le_right ..).trans (le_mul_of_one_le_left (padicNorm.nonneg _) hconst)
  by_cases hpb : p ∣ t.b
  · have hpc := prime_avoids hp t.coprime_bc hpb
    simp only [ridoutTarget, hpa, hpb, ite_false, ite_true, (padicNorm.nat_eq_one_iff _).mpr hpa,
      (padicNorm.nat_eq_one_iff _).mpr hpc, one_mul, mul_one]
    have hdiff : t.ridoutCoordinate - 1/2 = -(t.b : ℚ)/(2*(t.a+t.c)) := by
      unfold ridoutCoordinate
      field_simp
      linarith only [hg]
    rw [hdiff,padicNorm.div,padicNorm.neg,padicNorm.mul]
    by_cases h₂ : p = 2
    · subst p
      have htwo : padicNorm 2 (2 : ℚ) = (2 : ℚ)⁻¹ := padicNorm.padicNorm_p_of_prime (p := 2)
      rw [htwo, ite_eq_left rfl]
      by_cases h4 : 4 ∣ t.b
      · obtain ⟨k,hk⟩ := h4
        have hn : ¬2 ∣ t.a + 2*k := by omega
        have hh : (t.a + t.c : ℚ) = 2 * ((t.a+2*k : ℕ) : ℚ) := by
          rw [hg,hk]; push_cast; ring
        rw [hh,padicNorm.mul, (padicNorm.nat_eq_one_iff _).mpr hn]
        rw [htwo,mul_one]
        apply (min_le_right ..).trans
        norm_num
        ring_nf
        rfl 
      · have hb2 : padicNorm 2 (t.b : ℚ) = (2:ℚ)⁻¹ := by
          obtain ⟨k,hk⟩ := hpb
          have ho : ¬2 ∣ k := by omega
          rw [hk,Nat.cast_mul,padicNorm.mul, (padicNorm.nat_eq_one_iff _).mpr ho]
          simpa only [Nat.cast_ofNat,mul_one] using htwo
        rw [hb2]
        exact (min_le_left ..).trans (by norm_num)
    · have h2 : padicNorm p (2:ℚ) = 1 := by
        exact (padicNorm.nat_eq_one_iff 2).mpr (fun h => h₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
      rw [h2, padicNorm_den_of_dvd_b hp hpb h₂, one_mul, div_one, ite_eq_right h₂, one_mul]
      exact min_le_right ..
  · simp only [ridoutTarget,hpa,hpb,ite_false,(padicNorm.nat_eq_one_iff _).mpr hpa,
      (padicNorm.nat_eq_one_iff _).mpr hpb,one_mul]
    by_cases hpc : p ∣ t.c
    · have hden : padicNorm p (t.a + t.c : ℚ) = 1 := by
        rw [← Nat.cast_add,padicNorm.nat_eq_one_iff]
        exact fun h => hpa ((Nat.dvd_add_left hpc).mp h)
      have hdiff : t.ridoutCoordinate - 1 = -(t.c:ℚ)/(t.a+t.c) := by
        unfold ridoutCoordinate
        field_simp
        ring
      rw [hdiff,padicNorm.div,padicNorm.neg,hden,div_one]
      exact (min_le_right ..).trans (le_mul_of_one_le_left (padicNorm.nonneg _) hconst)
    · rw [(padicNorm.nat_eq_one_iff _).mpr hpc,mul_one]
      exact (min_le_left ..).trans hconst


private theorem prod_padicNorm_nat (n : ℕ) (hn : n ≠ 0) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hs : n.primeFactors ⊆ S) :
    ∏ p ∈ S, padicNorm p (n : ℚ) = (n : ℚ)⁻¹ := by
  have he (p : ℕ) (hp : p ∈ S) (hn' : p ∉ n.primeFactors) : padicNorm p (n:ℚ) = 1 := by
    let _ : Fact p.Prime := ⟨hS p hp⟩
    exact (padicNorm.nat_eq_one_iff n).mpr (fun hd => hn' (Nat.mem_primeFactors.mpr ⟨hS p hp,hd,hn⟩))
  rw [← Finset.prod_subset hs he]
  have hf := congrArg (fun m : ℕ => (m : ℚ)) (Nat.prod_primeFactors_pow_factorization hn)
  push_cast at hf
  nth_rw 2 [hf]
  rw [← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  rw [padicNorm.eq_zpow_of_ne_zero (Nat.cast_ne_zero.mpr hn), padicValRat.of_nat,
    Nat.multiplicity_eq_factorization (Nat.prime_of_mem_primeFactors hp), zpow_neg, zpow_natCast]

/-- The product of all finite-place errors is at most 4/(abc). -/
theorem ridout_finite_product (t : AbcTriple) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hs : (t.a*t.b*t.c).primeFactors ⊆ S) :
    ∏ p ∈ S, min 1 (padicNorm p (t.ridoutCoordinate - t.ridoutTarget p)) ≤
      4 / ((t.a:ℚ)*t.b*t.c) := by
  let n := t.a*t.b*t.c
  have hn : n ≠ 0 := mul_ne_zero (mul_ne_zero t.a_pos.ne' t.b_pos.ne') t.c_pos.ne'
  have h := Finset.prod_le_prod₀ (s := S) (fun p _ =>
    le_min (by norm_num : (0:ℚ) ≤ 1) (padicNorm.nonneg (p := p) (t.ridoutCoordinate - t.ridoutTarget p)))
    (fun p hp => t.ridout_finite_place_bound p (hS p hp))
  have hscale : (∏ p ∈ S, (if p = 2 then 4 else 1 : ℚ)) ≤ 4 := by
    rw [Finset.prod_ite_eq' S 2 (fun _ => (4:ℚ))]; split <;> norm_num
  rw [Finset.prod_mul_distrib,prod_padicNorm_nat _ hn S hS hs] at h
  apply h.trans
  rw [div_eq_mul_inv]
  dsimp [n]
  push_cast
  exact mul_le_mul_of_nonneg_right hscale (by positivity)

/-- At the real place one of the targets 0 and 1/2 is within min(a,b)/c. -/
theorem exists_ridout_real_target (t : AbcTriple) :
    ∃ α ∈ ({0,1/2} : Finset ℚ), |t.ridoutCoordinate - α| ≤
      min (t.a:ℚ) t.b / t.c := by
  have ha : (0:ℚ) < t.a := Nat.cast_pos.mpr t.a_pos
  have hb : (0:ℚ) < t.b := Nat.cast_pos.mpr t.b_pos
  have hc : (0:ℚ) < t.c := Nat.cast_pos.mpr t.c_pos
  have hsum : (t.a:ℚ)+t.b=t.c := by exact_mod_cast t.add_eq
  rcases le_total (t.a:ℚ) t.b with hab|hba
  · refine ⟨0,by simp,?_⟩
    rw [sub_zero, ridoutCoordinate,abs_of_nonneg (by positivity),min_eq_left hab]
    apply div_le_div_of_nonneg_left ha.le hc
    linarith
  · refine ⟨1/2,by simp,?_⟩
    have he : t.ridoutCoordinate - 1/2 = -(t.b:ℚ)/(2*(t.a+t.c)) := by
      unfold ridoutCoordinate
      field_simp
      linarith
    rw [he,abs_div,abs_neg,abs_of_pos hb,abs_of_pos (by positivity),min_eq_right hba]
    apply div_le_div_of_nonneg_left hb.le hc
    linarith

/-- For triples supported on a fixed set of primes, the product of local
approximation errors, including the real place, has cubic decay. -/
theorem ridout_product_bound (t : AbcTriple) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hs : (t.a*t.b*t.c).primeFactors ⊆ S) :
    ∃ α ∈ ({0,1/2} : Finset ℚ), |t.ridoutCoordinate - α| *
      (∏ p ∈ S, min 1 (padicNorm p (t.ridoutCoordinate - t.ridoutTarget p))) ≤ 8/(t.c:ℚ)^3 := by
  obtain ⟨α,hα,hr⟩ := t.exists_ridout_real_target
  refine ⟨α,hα,?_⟩
  have ha : (0:ℚ) < t.a := Nat.cast_pos.mpr t.a_pos
  have hb : (0:ℚ) < t.b := Nat.cast_pos.mpr t.b_pos
  have hc : (0:ℚ) < t.c := Nat.cast_pos.mpr t.c_pos
  have hab : (t.a:ℚ)+t.b=t.c := by exact_mod_cast t.add_eq
  apply (mul_le_mul hr (t.ridout_finite_product S hS hs)
    (Finset.prod_nonneg (fun p _ => le_min zero_le_one (padicNorm.nonneg _))) (by positivity)).trans
  rw [div_mul_div_comm]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rcases le_total (t.a:ℚ) t.b with h|h
  · rw [min_eq_left h]
    nlinarith only [mul_nonneg (show 0 ≤ (t.a:ℚ)*t.c^2 by positivity)
      (show 0 ≤ 2*(t.b:ℚ)-t.c by linarith)]
  · rw [min_eq_right h]
    nlinarith only [mul_nonneg (show 0 ≤ (t.b:ℚ)*t.c^2 by positivity)
      (show 0 ≤ 2*(t.a:ℚ)-t.c by linarith)]

/-- The three finite-place targets for the rational Roth–Ridout theorem. -/
def ridoutMarkedPoint (i : Fin 3) : ℚ := ![0,1/2,1] i

/-- For fixed targets, this is the rational Roth–Ridout finiteness statement at
exponent 5/2 on the unit interval. Squaring clears the fractional power. -/
def ridoutSolutions (S : Finset ℕ) (α : ℚ) (τ : S → Fin 3) : Set ℚ :=
  {q | 0 ≤ q ∧ q ≤ 1 ∧
    (|q-α| * ∏ p : S, min 1 (padicNorm p.val (q - ridoutMarkedPoint (τ p))))^2 *
      (q.den : ℚ)^5 ≤ 1}

private theorem triples_small_height_finite (B : ℕ) : {t : AbcTriple | t.c < B}.Finite := by
  let f (t : AbcTriple) := (t.a,t.b)
  apply Set.Finite.of_injOn (f := f) (t := (Set.Iio B) ×ˢ (Set.Iio B)) _ _
    ((Set.finite_Iio B).prod (Set.finite_Iio B))
  · intro t ht
    have h := t.add_eq
    have := t.a_pos
    have := t.b_pos
    change t.c < B at ht
    exact ⟨by change t.a < B; omega, by change t.b < B; omega⟩
  · intro x _ y _ h
    have ha := congrArg Prod.fst h
    have hb := congrArg Prod.snd h
    change x.a = y.a at ha
    change x.b = y.b at hb
    have hc := x.add_eq
    have hd := y.add_eq
    have hxy : x.c = y.c := by omega
    cases x
    cases y
    simp_all

/-- Rational Roth–Ridout for the finite collection of targets suffices for
finiteness of positive primitive triples supported on the given primes. -/
theorem finite_triples_of_ridout (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hr : ∀ α ∈ ({0,1/2} : Finset ℚ), ∀ τ : S → Fin 3, (ridoutSolutions S α τ).Finite) :
    {t : AbcTriple | (t.a*t.b*t.c).primeFactors ⊆ S}.Finite := by
  classical
  let U := ⋃ α ∈ ({0,1/2} : Finset ℚ), ⋃ τ : S → Fin 3, ridoutSolutions S α τ
  have hfin : U.Finite := Finset.finite_toSet _ |>.biUnion (fun α hα => Set.finite_iUnion (hr α hα))
  apply ((triples_small_height_finite 2048).union
    (hfin.preimage ridoutCoordinate_injective.injOn)).subset
  intro t ht
  by_cases hc : t.c < 2048
  · exact Or.inl hc
  apply Or.inr
  obtain ⟨α,hα,herr⟩ := t.ridout_product_bound S hS ht
  let τ (p : S) : Fin 3 := if p.val ∣ t.a then 0 else if p.val ∣ t.b then 1 else 2
  have hτ (p : S) : ridoutMarkedPoint (τ p) = t.ridoutTarget p := by
    by_cases ha : p.val ∣ t.a <;> by_cases hb : p.val ∣ t.b <;>
      simp [ridoutMarkedPoint,τ,ridoutTarget,ha,hb]
  change t.ridoutCoordinate ∈ U
  simp only [U,Set.mem_iUnion]
  refine ⟨α,hα,τ,?_,?_,?_⟩
  · unfold ridoutCoordinate; positivity
  · unfold ridoutCoordinate
    have := t.c_pos
    apply (div_le_one (by positivity)).mpr
    linarith
  · simp_rw [hτ]
    rw [Finset.prod_coe_sort S (fun p => min 1 (padicNorm p (t.ridoutCoordinate - t.ridoutTarget p)))]
    let e := |t.ridoutCoordinate-α| * ∏ p ∈ S, min 1 (padicNorm p (t.ridoutCoordinate - t.ridoutTarget p))
    change e^2 * (t.ridoutCoordinate.den : ℚ)^5 ≤ 1
    have he : 0 ≤ e := mul_nonneg (abs_nonneg _) (Finset.prod_nonneg
      (fun p _ => le_min zero_le_one (padicNorm.nonneg _)))
    have hp : (0:ℚ) < t.c := Nat.cast_pos.mpr t.c_pos
    have hd : (t.ridoutCoordinate.den : ℚ) ≤ 2*t.c := by
      rw [t.ridoutCoordinate_num_den.2,Nat.cast_add]
      have hab := t.add_eq
      exact_mod_cast (show t.a+t.c ≤ 2*t.c by omega)
    calc
      _ ≤ (8/(t.c:ℚ)^3)^2 * (2*t.c)^5 := by gcongr
      _ ≤ 1 := by field_simp; norm_num; exact le_of_not_gt hc

end
end AbcTriple
end AbcLFunctions
