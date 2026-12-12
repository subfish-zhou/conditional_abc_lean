import AbcLFunctions.JacobiSigmaFourReindex
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace AbcLFunctions.HeathBrown
open Finset
open scoped SchwartzMap
noncomputable section

private theorem log_count_bound {η : ℝ} (hη : 0<η) :
    ∃ C : ℝ,0<C ∧ ∀ {n : ℕ} {P : ℝ}, 0<n → (n:ℝ)≤P →
      (Nat.log 2 n:ℝ)+1≤C*P^η := by
  have h2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1+1/(η*Real.log 2),by positivity,?_⟩
  intro n P hn hnP
  have hP := (show (1:ℝ)≤n by exact_mod_cast hn).trans hnP
  have hlog := (Real.log_le_log (Nat.cast_pos.mpr hn) hnP).trans (Real.log_le_rpow_div (by linarith) hη)
  have h := Real.natLog_le_logb n 2
  simp only [Real.logb,Nat.cast_ofNat] at h
  have h' := (le_div_iff₀ h2).mp h
  have hp := Real.one_le_rpow hP hη.le
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right h' hη.le,(le_div_iff₀ hη).mp hlog,
    mul_le_mul_of_nonneg_right hp (mul_nonneg hη.le h2.le)]

private theorem weight_mono {l L d D b B u U t T s S m R : ℝ}
    {c A δ m₀ : ℝ} (hc : 0≤c) (hA : 0≤A) (hδ : 0≤δ) (hm₀ : 0≤m₀)
    (hl : 0≤l) (hd : 0≤d) (hb : 0≤b) (hu : 0≤u) (ht : 0≤t)
    (hs : 0≤s) (hm : 0≤m)
    (h1 : l≤L) (h2 : d≤D) (h3 : b≤B) (h4 : u≤U) (h5 : t≤T)
    (h6 : s≤S) (h7 : m≤R) :
    l*(c*m₀+A*d*b^2*u*t^4*δ*s*m) ≤ L*(c*m₀+A*D*B^2*U*T^4*δ*S*R) := by
  have hL := hl.trans h1
  have hD := hd.trans h2
  have hU := hu.trans h4
  have hS := hs.trans h6
  gcongr

set_option maxHeartbeats 650000 in
/-- The original Σ₄−M₄ on the shortened columns in the scale needed
for Lemma 6, with all logarithmic and divisor weights absorbed. N bounds
both the column height and the common gcd. -/
theorem sigmaFour_original_epsilon (W : 𝓢(ℝ,ℂ)) (hw : W 0=0) {ξ : ℝ}
    (hξ : 1≤ξ) (adm : AdmissibleExponent ξ) {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {M N : ℝ} {K H Δ : ℕ}, 0<H → 0<K → Odd Δ →
      (K:ℝ)≤M → (H:ℝ)≤N → (Δ:ℝ)≤N → 2≤(M*H)^(ε/10) →
      ∀ (cols : Finset ℕ) (a : ℕ → ℂ),
      (∀ n∈cols,Odd n ∧ Squarefree n ∧ n≤H ∧ (2*Δ).Coprime n) →
      ‖sigmaFourOriginal W M K Δ cols a -
        (((Real.sqrt M:ℂ)*(∫ x in Set.Ioi (0:ℝ),W (x^2))/2)*leadingForm cols a (leadingFour Δ K))‖ ≤
        C*(M*N)^ε*Δ*(Real.sqrt M*(K:ℝ)^(ξ-1/2)+N)*∑ n∈cols,‖a n‖^2 := by
  let η := ε/10
  have hη : 0<η := by dsimp [η];positivity
  obtain ⟨C,A,hC,hA,hfull⟩ := sigmaFour_full_error W hw hξ adm hη
  obtain ⟨D,hD,hd⟩ := cardDivisors_le_rpow hη
  obtain ⟨B,hB,hlog⟩ := log_count_bound hη
  obtain ⟨S,hS,hsm⟩ := square_mass_power hη
  let A' := 1+(2:ℝ)^ξ
  have hA' : 0<A' := by dsimp [A'];positivity
  refine ⟨B*C+B*A*(D*2^η)*B^2*(2:ℝ)^η*A'*S,by positivity,?_⟩
  intro M N K H Δ hH hK hΔ hKM hHN hΔN hlarge cols a hc
  let P := M*N
  let z := P^η
  let V := Real.sqrt M*(K:ℝ)^(ξ-1/2)+N
  let m := ∑ n∈cols,‖a n‖^2
  have hm : 0≤m := sum_nonneg fun _ _ => sq_nonneg _
  have hM := (show (1:ℝ)≤K by exact_mod_cast hK).trans hKM
  have hN := (show (1:ℝ)≤H by exact_mod_cast hH).trans hHN
  have hP : 1≤P := one_le_mul_of_one_le_of_one_le hM hN
  have hMp := zero_lt_one.trans_le hM
  have hNp := zero_lt_one.trans_le hN
  have hPp := zero_lt_one.trans_le hP
  have hMP : M≤P := le_mul_of_one_le_right hMp.le hN
  have hNP : N≤P := le_mul_of_one_le_left hNp.le hM
  have hz : 1≤z := Real.one_le_rpow hP hη.le
  have hV : 1≤V := hN.trans (le_add_of_nonneg_left (by positivity))
  have hδ : 0<Δ := Nat.pos_of_ne_zero (by intro h; simp [h] at hΔ)
  have hd1 : (1:ℝ)≤Δ := by exact_mod_cast hδ
  have hz10 : z^10=P^ε := by
    rw [show z^10=P^(η*↑(10:ℕ)) by exact (Real.rpow_mul_natCast hPp.le _ _).symm]
    congr 1
    dsimp [η]
    norm_num
  have hKlog := hlog hK (hKM.trans hMP)
  have hHlog := hlog hH (hHN.trans hNP)
  have hτ : ((2*Δ).divisors.card:ℝ)≤(D*2^η)*z := by
    apply (hd (2*Δ)).trans
    push_cast
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (Nat.cast_nonneg Δ),mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (hΔN.trans hNP) hη.le) (by positivity)) hD.le
  have hMH : M*H≤P := mul_le_mul_of_nonneg_left hHN hMp.le
  have ht := Real.rpow_le_rpow (by positivity : 0≤M*(H:ℝ)) hMH hη.le
  have h2MH : ((2*M)*H)^η ≤ 2^η*z := by
    rw [mul_assoc,Real.mul_rpow (by norm_num : (0:ℝ)≤2) (by positivity)]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  have hmass : (∑ n∈cols,(n.divisors.card:ℝ)^2*‖a n‖^2)≤S*z*m :=
    (hsm H cols a (fun n hn => (hc n hn).2.2.1)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg H) (hHN.trans hNP) hη.le) hS.le) hm)
  have hsize : (2:ℝ)^ξ*Real.sqrt M*(K:ℝ)^(ξ-1/2)+H ≤ A'*V := by
    dsimp [A',V]
    nlinarith only [hHN,mul_nonneg (by positivity : 0≤(2:ℝ)^ξ) hNp.le,
      mul_nonneg (Real.sqrt_nonneg M) (Real.rpow_nonneg (Nat.cast_nonneg K) (ξ-1/2))]
  rw [sigmaFourOriginal_eq_box W hMp K hδ cols a (fun n hn => Nat.pos_of_ne_zero (hc n hn).2.1.ne_zero)]
  apply (hfull hH hK hΔ hKM hlarge cols a hc).trans
  calc
    _ ≤ (B*z)*(C*m+A*((D*2^η)*z)*(B*z)^2*(2^η*z)*z^4*Δ*(A'*V)*(S*z*m)) := by
      exact weight_mono hC.le hA.le (Nat.cast_nonneg Δ) hm (by positivity) (Nat.cast_nonneg _)
        (by positivity) (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)
        (by positivity) (sum_nonneg fun _ _ => by positivity) hKlog hτ hHlog h2MH ht hsize hmass
    _ = B*C*z*m+(B*A*(D*2^η)*B^2*2^η*A'*S)*z^10*Δ*V*m := by ring
    _ ≤ _ := by
      rw [add_mul,add_mul,add_mul,add_mul]
      apply add_le_add _ (le_of_eq (by rw [hz10]))
      have h2 : z≤z^10 := by simpa using pow_le_pow_right₀ hz (by decide : 1≤10)
      have h3 := (le_mul_of_one_le_right (show 0≤z^10 by positivity) hd1).trans
        (le_mul_of_one_le_right (show 0≤z^10*(Δ:ℝ) by positivity) hV)
      have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) (mul_nonneg hB.le hC.le)
      rw [hz10] at h4
      exact (mul_le_mul_of_nonneg_right h4 hm).trans_eq (by dsimp [P,V,m]; ring)

/-- Enlarge the auxiliary column height by an ε-dependent integer to cover
small parameters in the original Σ₄ bound. -/
theorem sigmaFour_original_uniform (W : 𝓢(ℝ,ℂ)) (hw : W 0=0) {ξ : ℝ}
    (hξ : 1≤ξ) (adm : AdmissibleExponent ξ) {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {M N : ℝ} {K H Δ : ℕ}, 0<H → 0<K → Odd Δ →
      (K:ℝ)≤M → (H:ℝ)≤N → (Δ:ℝ)≤N →
      ∀ (cols : Finset ℕ) (a : ℕ → ℂ),
      (∀ n∈cols,Odd n ∧ Squarefree n ∧ n≤H ∧ (2*Δ).Coprime n) →
      ‖sigmaFourOriginal W M K Δ cols a -
        (((Real.sqrt M:ℂ)*(∫ x in Set.Ioi (0:ℝ),W (x^2))/2)*leadingForm cols a (leadingFour Δ K))‖ ≤
        C*(M*N)^ε*Δ*(Real.sqrt M*(K:ℝ)^(ξ-1/2)+N)*∑ n∈cols,‖a n‖^2 := by
  let η := ε/10
  have hη : 0<η := by dsimp [η]; positivity
  obtain ⟨L,hL⟩ := exists_nat_gt ((2:ℝ)^(η⁻¹))
  have hL1 : (1:ℝ)≤L :=
    (Real.one_le_rpow (by norm_num : (1:ℝ)≤2) (inv_nonneg.mpr hη.le)).trans hL.le
  have hLnat : 1≤L := by exact_mod_cast hL1
  have hLp : 0<(L:ℝ) := zero_lt_one.trans_le hL1
  obtain ⟨C,hC,h⟩ := sigmaFour_original_epsilon W hw hξ adm hε
  refine ⟨C*(L:ℝ)^ε*L,by positivity,?_⟩
  intro M N K H Δ hH hK hΔ hKM hHN hΔN cols a hc
  have hM := (show (1:ℝ)≤K by exact_mod_cast hK).trans hKM
  have hHr : (1:ℝ)≤H := by exact_mod_cast hH
  have hN := hHr.trans hHN
  have hlarge : 2 ≤ (M*((L*H:ℕ):ℝ))^η := by
    rw [Nat.cast_mul,←Real.rpow_inv_rpow (by norm_num : (0:ℝ)≤2) hη.ne']
    apply Real.rpow_le_rpow (by positivity) _ hη.le
    exact hL.le.trans ((le_mul_of_one_le_right hLp.le hHr).trans
      (le_mul_of_one_le_left (by positivity) hM))
  have hLH : H≤L*H := Nat.le_mul_of_pos_left _ hLnat
  apply (h (M:=M) (N:=(L:ℝ)*N) (H:=L*H) (Nat.mul_pos hLnat hH) hK hΔ hKM
    (by rw [Nat.cast_mul];exact mul_le_mul_of_nonneg_left hHN hLp.le)
    (hΔN.trans (le_mul_of_one_le_left (zero_le_one.trans hN) hL1)) hlarge cols a
    (fun n hn => ⟨(hc n hn).1,(hc n hn).2.1,(hc n hn).2.2.1.trans hLH,(hc n hn).2.2.2⟩)).trans
  rw [show M*((L:ℝ)*N)=(L:ℝ)*(M*N) by ring,
    Real.mul_rpow hLp.le (mul_nonneg (zero_le_one.trans hM) (zero_le_one.trans hN))]
  let J := Real.sqrt M*(K:ℝ)^(ξ-1/2)
  have hJ : 0≤J := by dsimp [J];positivity
  have hs : J+(L:ℝ)*N ≤ (L:ℝ)*(J+N) := by
    rw [mul_add];exact add_le_add (le_mul_of_one_le_left hJ hL1) le_rfl
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by dsimp [J]; ring)

end
end AbcLFunctions.HeathBrown
