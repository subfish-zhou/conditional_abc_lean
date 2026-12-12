import AbcLFunctions.DivisorMajorant
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

namespace AbcLFunctions.HeathBrown
open Finset ArithmeticFunction
open scoped ComplexConjugate
noncomputable section

private theorem mobius_orthogonality (k : ℕ) :
    ∑ d ∈ k.divisors,(moebius d:ℂ) = if k=1 then 1 else 0 := by
  have h := DFunLike.congr_fun (coe_zeta_mul_moebius : _ = _) k
  rw [coe_zeta_mul_apply, ArithmeticFunction.one_apply] at h
  exact_mod_cast h

theorem gcd_indicator {δ n m H : ℕ} (hδ : 0 < δ) (hn : 0 < n) (hH : n ≤ H) :
    (∑ d ∈ Icc 1 H, if δ*d ∣ n ∧ δ*d ∣ m then (moebius d:ℂ) else 0) =
      if n.gcd m = δ then 1 else 0 := by
  let g := n.gcd m
  have hg : 0 < g := Nat.gcd_pos_of_pos_left m hn
  have hgH : g ≤ H := (Nat.le_of_dvd hn (Nat.gcd_dvd_left n m)).trans hH
  simp only [← Nat.dvd_gcd_iff]
  change (∑ d ∈ Icc 1 H, if δ*d ∣ g then _ else _) = if g=δ then _ else _
  by_cases hd : δ ∣ g
  · have hg' : 0 < g/δ := Nat.div_pos (Nat.le_of_dvd hg hd) hδ
    have he : (Icc 1 H).filter (fun d => δ*d ∣ g) = (g/δ).divisors := by
      ext d
      rw [mem_filter,mem_Icc,Nat.mem_divisors,← Nat.dvd_div_iff_mul_dvd hd]
      constructor
      · exact fun h => ⟨h.2,hg'.ne'⟩
      · intro h
        exact ⟨⟨Nat.pos_of_dvd_of_pos h.1 hg',(Nat.le_of_dvd hg' h.1).trans ((Nat.div_le_self ..).trans hgH)⟩,h.1⟩
    rw [← sum_filter,he,mobius_orthogonality]
    have hi : g/δ = 1 ↔ g=δ := by
      constructor
      · intro h
        simpa only [h,mul_one] using (Nat.mul_div_cancel' hd).symm
      · rintro rfl
        exact Nat.div_self hδ
    simp only [hi]
  · have hne : g ≠ δ := fun h => hd (h ▸ dvd_rfl)
    rw [ite_eq_right hne]
    apply sum_eq_zero
    intro d _
    exact ite_eq_right (fun h => hd (dvd_trans (dvd_mul_right δ d) h))

/-- The row energy of a Jacobi matrix with an arbitrary nonnegative row weight.
Taking the weight of (11) gives the quadratic form defining B(M,N,K). -/
def energy (rows cols : Finset ℕ) (w : ℕ → ℝ) (a : ℕ → ℂ) : ℝ :=
  ∑ m ∈ rows,w m * ‖∑ n ∈ cols,a n*(jacobiSym m n:ℂ)‖^2

/-- The part of the expanded Gram form for gcd(n₁,n₂)=δ, namely Σ₂ in (12). -/
def gcdLayer (rows cols : Finset ℕ) (w : ℕ → ℝ) (a : ℕ → ℂ) (δ : ℕ) : ℂ :=
  ∑ m ∈ rows,(w m:ℂ)*∑ n ∈ cols,∑ k ∈ cols,if n.gcd k = δ then
    (a n*(jacobiSym m n:ℂ))*conj (a k*(jacobiSym m k:ℂ)) else 0

private theorem square_sum_mul (s : Finset ℕ) (b : ℕ → ℂ) :
    ((‖∑ n ∈ s,b n‖^2:ℝ):ℂ) = ∑ n ∈ s,∑ k ∈ s,b n*conj (b k) := by
  push_cast
  rw [← Complex.mul_conj',map_sum,sum_mul]
  simp only [mul_sum]

private theorem restricted_square_sum (s : Finset ℕ) (b : ℕ → ℂ) (v : ℕ) :
    ((‖∑ n ∈ s.filter (v ∣ ·),b n‖^2:ℝ):ℂ) =
      ∑ n ∈ s, ∑ k ∈ s, if v ∣ n ∧ v ∣ k then b n*conj (b k) else 0 := by
  rw [square_sum_mul]
  simp only [sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases h : v ∣ n <;> simp [h]

/-- Exact Möbius formula for the Gram layer, keeping the two restrictions
δd|n on the same quadratic form rather than bounding its matrix entries. -/
theorem gcdLayer_mobius {H δ : ℕ} (hδ : 0 < δ) (rows cols : Finset ℕ)
    (w : ℕ → ℝ) (a : ℕ → ℂ) (hc : ∀ n ∈ cols, 0 < n ∧ n ≤ H) :
    gcdLayer rows cols w a δ = ∑ d ∈ Icc 1 H,
      (moebius d:ℂ)*(energy rows (cols.filter ((δ*d) ∣ ·)) w a:ℝ) := by
  let b (m n : ℕ) := a n*(jacobiSym m n:ℂ)
  have he (m n k : ℕ) (hn : n ∈ cols) :
      (if n.gcd k = δ then b m n*conj (b m k) else 0) =
      ∑ d ∈ Icc 1 H, (moebius d:ℂ)*(if δ*d ∣ n ∧ δ*d ∣ k then b m n*conj (b m k) else 0) := by
    have h := congrArg (fun z : ℂ => z*(b m n*conj (b m k)))
      (gcd_indicator (m:=k) hδ (hc n hn).1 (hc n hn).2)
    simpa only [sum_mul,ite_mul,mul_ite,zero_mul,one_mul,mul_zero] using h.symm
  dsimp only [energy]
  push_cast
  unfold gcdLayer
  change (∑ m ∈ rows,(w m:ℂ)*∑ n ∈ cols,∑ k ∈ cols,if n.gcd k = δ then b m n*conj (b m k) else 0) = _
  calc
    _ = ∑ m ∈ rows,∑ d ∈ Icc 1 H,(w m:ℂ)*(moebius d:ℂ)*
        ∑ n ∈ cols,∑ k ∈ cols,if δ*d∣n ∧ δ*d∣k then b m n*conj (b m k) else 0 := by
      apply sum_congr rfl
      intro m _
      simp only [mul_assoc]
      rw [←mul_sum]
      apply congrArg ((w m:ℂ)*·)
      calc
        _ = ∑ n ∈ cols,∑ k ∈ cols,∑ d ∈ Icc 1 H,
            (moebius d:ℂ)*(if δ*d∣n ∧ δ*d∣k then b m n*conj (b m k) else 0) :=
          sum_congr rfl (fun n hn => sum_congr rfl (fun k _ => he m n k hn))
        _ = _ := by
          simp only [mul_sum]
          conv_lhs => arg 2; ext n; rw [sum_comm]
          rw [sum_comm]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [mul_sum]
      apply sum_congr rfl
      intro m _
      have h := restricted_square_sum cols (b m) (δ*d)
      push_cast at h
      rw [←h]
      ring

/-- The layer is real even for complex coefficients, as the Möbius formula shows. -/
theorem gcdLayer_im_eq_zero {H δ : ℕ} (hδ : 0 < δ) (rows cols : Finset ℕ)
    (w : ℕ → ℝ) (a : ℕ → ℂ) (hc : ∀ n ∈ cols, 0 < n ∧ n ≤ H) :
    (gcdLayer rows cols w a δ).im = 0 := by
  rw [gcdLayer_mobius hδ rows cols w a hc, Complex.im_sum]
  simp [Complex.mul_im]

/-- Summing all gcd layers recovers the original weighted energy. -/
theorem energy_eq_sum_layers {H : ℕ} (rows cols : Finset ℕ) (w : ℕ → ℝ) (a : ℕ → ℂ)
    (hc : ∀ n ∈ cols, 0 < n ∧ n ≤ H) :
    (energy rows cols w a:ℂ) = ∑ δ ∈ Icc 1 H,gcdLayer rows cols w a δ := by
  unfold energy gcdLayer
  push_cast
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  rw [←mul_sum]
  apply congrArg ((w m:ℂ)*·)
  simp_rw [sum_comm (s:=Icc 1 H) (t:=cols)]
  have h := square_sum_mul cols (fun n => a n*(jacobiSym m n:ℂ))
  push_cast at h
  rw [h]
  apply sum_congr rfl
  intro n hn
  apply sum_congr rfl
  intro k _
  have hg : n.gcd k ∈ Icc 1 H := mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ (hc n hn).1,
    (Nat.le_of_dvd (hc n hn).1 (Nat.gcd_dvd_left n k)).trans (hc n hn).2⟩
  simp [hg]

private theorem energy_nonneg (rows cols : Finset ℕ) (w : ℕ → ℝ) (a : ℕ → ℂ)
    (hw : ∀ m ∈ rows,0 ≤ w m) : 0 ≤ energy rows cols w a :=
  sum_nonneg (fun m hm => mul_nonneg (hw m hm) (sq_nonneg _))

private theorem jacobi_norm_le (m n : ℕ) : ‖(jacobiSym m n:ℂ)‖ ≤ 1 := by
  rcases jacobiSym.trichotomy m n with h|h|h <;> rw [h] <;> norm_num

/-- Divide the columns divisible by e by this common factor. This is the
support inside the smaller window of scale N/e. -/
def quotientColumns (cols : Finset ℕ) (e : ℕ) :=
  (cols.filter (e ∣ ·)).image (fun n => n/e)

theorem quotient_energy_le (rows cols : Finset ℕ) (w : ℕ → ℝ) (a : ℕ → ℂ)
    {e : ℕ} (hw : ∀ m ∈ rows,0 ≤ w m) (hc : ∀ n ∈ cols,0<n) :
    energy rows (cols.filter (e ∣ ·)) w a ≤
      energy rows (quotientColumns cols e) w (fun n => a (e*n)) := by
  let s := cols.filter (e ∣ ·)
  have he (n : ℕ) (hn : n∈s) : e*(n/e) = n := Nat.mul_div_cancel' (mem_filter.mp hn).2
  have hinj : Set.InjOn (fun n => n/e) (↑s) := by
    intro n hn k hk h
    exact (he n hn).symm.trans ((congrArg (e*·) h).trans (he k hk))
  unfold energy quotientColumns
  apply sum_le_sum
  intro m hm
  apply mul_le_mul_of_nonneg_left _ (hw m hm)
  rw [sum_image hinj]
  have hid : (∑ n ∈ s, a n*(jacobiSym m n:ℂ)) =
      (jacobiSym m e:ℂ) * ∑ n ∈ s,a (e*(n/e))*(jacobiSym m (n/e):ℂ) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    have hz := (hc n (mem_filter.mp hn).1).ne'
    have hq : n/e ≠ 0 := fun h => hz (by simpa [h] using (he n hn).symm)
    have hnz : e ≠ 0 := fun h => hz (by simpa [h] using (he n hn).symm)
    have hsym := jacobiSym.mul_right' (m:ℤ) hnz hq
    rw [he n hn] at hsym ⊢
    rw [hsym,Int.cast_mul]
    ring
  change ‖∑ n ∈ s,_‖^2 ≤ _
  rw [hid,norm_mul]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (norm_nonneg _) (jacobi_norm_le m e)) 2

theorem quotient_mass (cols : Finset ℕ) (a : ℕ → ℂ) (e : ℕ) :
    ∑ n ∈ quotientColumns cols e,‖a (e*n)‖^2 = ∑ n ∈ cols.filter (e ∣ ·),‖a n‖^2 := by
  let s := cols.filter (e ∣ ·)
  have he (n : ℕ) (hn : n∈s) : e*(n/e) = n := Nat.mul_div_cancel' (mem_filter.mp hn).2
  rw [quotientColumns,sum_image]
  · exact sum_congr rfl (fun n hn => by rw [he n hn])
  · intro n hn k hk h
    exact (he n hn).symm.trans ((congrArg (e*·) h).trans (he k hk))

private theorem divisor_mass_bound (s t cols : Finset ℕ) (a : ℕ → ℂ) (hc : ∀ n ∈ cols,0<n) :
    ∑ δ ∈ s, ∑ d ∈ t,∑ n ∈ cols.filter ((δ*d) ∣ ·),‖a n‖^2 ≤
      ∑ n ∈ cols, (n.divisors.card:ℝ)^2*‖a n‖^2 := by
  simp only [sum_filter]
  rw [←sum_product']
  rw [sum_comm]
  apply sum_le_sum
  intro n hn
  let z := (s ×ˢ t).filter (fun i : ℕ×ℕ => i.1*i.2 ∣ n)
  have hsub : z ⊆ n.divisors ×ˢ n.divisors := by
    intro i hi
    have h := (mem_filter.mp hi).2
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right i.1 i.2).trans h,(hc n hn).ne'⟩,
      Nat.mem_divisors.mpr ⟨(dvd_mul_left i.2 i.1).trans h,(hc n hn).ne'⟩⟩
  have hcard := card_le_card hsub
  rw [card_product] at hcard
  change (∑ i ∈ s ×ˢ t, if i.1*i.2 ∣ n then ‖a n‖^2 else 0) ≤ _
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast (by simpa only [sq] using hcard : z.card ≤ n.divisors.card^2)

private theorem elementary_bound (rows cols : Finset ℕ) (w : ℕ → ℝ) (a : ℕ → ℂ) :
    energy rows cols w a ≤ ((∑ m ∈ rows,|w m|)*cols.card) * ∑ n ∈ cols, ‖a n‖^2 := by
  unfold energy
  rw [mul_assoc,sum_mul]
  apply sum_le_sum
  intro m _
  have he : ‖∑ n ∈ cols,a n*(jacobiSym m n:ℂ)‖ ≤ ∑ n ∈ cols,‖a n‖ := (norm_sum_le cols (fun n => a n*(jacobiSym m n:ℂ))).trans
    (sum_le_sum (fun n _ => by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (jacobi_norm_le m n)))
  have hsq := (pow_le_pow_left₀ (norm_nonneg _) he 2).trans
    (sq_sum_le_card_mul_sum_sq (s:=cols) (f:=fun n => ‖a n‖))
  exact mul_le_mul (le_abs_self _) hsq (sq_nonneg _) (abs_nonneg _)

/-- The ratio convention at a zero coefficient vector is harmless because
both forms vanish there. -/
def energyRatio (rows cols : Finset ℕ) (w : ℕ → ℝ) (a : ℕ → ℂ) : ℝ :=
  energy rows cols w a / ∑ n ∈ cols,‖a n‖^2

/-- The least uniform quadratic-form bound for these row weights and columns. -/
def weightedJacobiNorm (rows cols : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  sSup (Set.range (energyRatio rows cols w))

private theorem ratios_bdd (rows cols : Finset ℕ) (w : ℕ → ℝ) :
    BddAbove (Set.range (energyRatio rows cols w)) := by
  refine ⟨(∑ m ∈ rows,|w m|)*cols.card,?_⟩
  rintro _ ⟨a,rfl⟩
  have h := elementary_bound rows cols w a
  have hp : 0 ≤ ∑ n ∈ cols,‖a n‖^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  rcases hp.eq_or_lt with h0|hp
  · simp only [energyRatio,←h0,div_zero]
    exact mul_nonneg (sum_nonneg (fun _ _ => abs_nonneg _)) (Nat.cast_nonneg _)
  · exact (div_le_iff₀ hp).mpr h

private theorem weightedJacobiNorm_nonneg (rows cols : Finset ℕ) (w : ℕ → ℝ) :
    0 ≤ weightedJacobiNorm rows cols w := by
  have h := le_csSup (ratios_bdd rows cols w) (Set.mem_range_self (0 : ℕ → ℂ))
  simpa [energyRatio,weightedJacobiNorm] using h

private theorem energy_le_norm (rows cols : Finset ℕ) (w : ℕ → ℝ) (a : ℕ → ℂ) :
    energy rows cols w a ≤ weightedJacobiNorm rows cols w * ∑ n ∈ cols,‖a n‖^2 := by
  have hp : 0 ≤ ∑ n ∈ cols,‖a n‖^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  rcases hp.eq_or_lt with h0|hp
  · simpa only [←h0,mul_zero] using elementary_bound rows cols w a
  · exact (div_le_iff₀ hp).mp (le_csSup (ratios_bdd rows cols w)
      (show energyRatio rows cols w a ∈ Set.range (energyRatio rows cols w) from Set.mem_range_self _))

theorem square_mass_power {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H : ℕ) (cols : Finset ℕ) (a : ℕ → ℂ),
      (∀ n ∈ cols,n ≤ H) → ∑ n ∈ cols,(n.divisors.card:ℝ)^2*‖a n‖^2 ≤
        C*(H:ℝ)^ε*∑ n ∈ cols,‖a n‖^2 := by
  obtain ⟨A,hA,h⟩ := cardDivisors_le_rpow (half_pos hε)
  refine ⟨A^2,pow_pos hA _,fun H cols a hc => ?_⟩
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hh := (h n).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg n)
    (by exact_mod_cast hc n hn : (n:ℝ) ≤ H) (half_pos hε).le) hA.le)
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2).trans_eq
  rw [mul_pow,←Real.rpow_mul_natCast (Nat.cast_nonneg H)]
  congr 2
  ring

/-- Lemma 2 at the level of individual coefficient vectors. The only
large-gcd input consists of estimates on the actual shortened supports. -/
theorem gcd_reduction_coefficients {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H T : ℕ) (rows cols : Finset ℕ) (w : ℕ → ℝ) (a : ℕ → ℂ) (B : ℝ),
      (∀ n ∈ cols,0<n ∧ n≤H) → (∀ m ∈ rows,0≤w m) → 0 ≤ B →
      (∀ δ ∈ Icc 1 H, T < δ → ∀ d ∈ Icc 1 H,
        weightedJacobiNorm rows (quotientColumns cols (δ*d)) w ≤ B) →
      energy rows cols w a ≤
        (∑ δ ∈ (Icc 1 H).filter (·≤T),(gcdLayer rows cols w a δ).re) +
          C*(H:ℝ)^ε*B*∑ n ∈ cols,‖a n‖^2 := by
  obtain ⟨C,hC,hpow⟩ := square_mass_power hε
  refine ⟨C,hC,?_⟩
  intro H T rows cols w a B hc hw hB hsub
  let I := Icc 1 H
  let high := I.filter (fun δ => ¬δ≤T)
  have hdelta (δ : ℕ) (hd : δ ∈ high) : ‖gcdLayer rows cols w a δ‖ ≤
      ∑ d ∈ I, B*(∑ n ∈ cols.filter ((δ*d) ∣ ·),‖a n‖^2) := by
    obtain ⟨hδ,ht⟩ := mem_filter.mp hd
    rw [gcdLayer_mobius (mem_Icc.mp hδ).1 rows cols w a hc]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro d hd
    let e := δ*d
    let t := cols.filter (e ∣ ·)
    have h₀ := energy_nonneg rows t w a hw
    rw [norm_mul,Complex.norm_of_nonneg h₀]
    have hm : ‖(moebius d:ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one
    apply (mul_le_of_le_one_left h₀ hm).trans
    apply (quotient_energy_le rows cols w a hw (fun n hn => (hc n hn).1)).trans
    apply (energy_le_norm rows (quotientColumns cols e) w _).trans
    rw [quotient_mass]
    exact mul_le_mul_of_nonneg_right (hsub δ hδ (lt_of_not_ge ht) d hd)
      (sum_nonneg (fun _ _ => sq_nonneg _))
  have hlarge : (∑ δ ∈ high,‖gcdLayer rows cols w a δ‖) ≤
      C*(H:ℝ)^ε*B*∑ n ∈ cols,‖a n‖^2 := by
    apply (sum_le_sum hdelta).trans
    simp only [←mul_sum]
    have h := (divisor_mass_bound high I cols a (fun n hn => (hc n hn).1)).trans
      (hpow H cols a (fun n hn => (hc n hn).2))
    exact (mul_le_mul_of_nonneg_left h hB).trans_eq (by ring)
  have h := congrArg Complex.re (energy_eq_sum_layers rows cols w a hc)
  simp only [Complex.ofReal_re, Complex.re_sum] at h
  rw [←sum_filter_add_sum_filter_not I (·≤T)] at h
  rw [h]
  apply add_le_add le_rfl
  exact (sum_le_sum (fun δ (_ : δ ∈ high) => Complex.re_le_norm _)).trans hlarge

private theorem layer_elementary_bound (δ : ℕ) (rows cols : Finset ℕ) (w : ℕ → ℝ) (a : ℕ → ℂ) :
    ‖gcdLayer rows cols w a δ‖ ≤ ((∑ m ∈ rows,|w m|)*cols.card)*∑ n ∈ cols,‖a n‖^2 := by
  unfold gcdLayer
  apply (norm_sum_le _ _).trans
  rw [mul_assoc,sum_mul]
  apply sum_le_sum
  intro m _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    _ ≤ ∑ n ∈ cols,∑ k ∈ cols,‖a n‖*‖a k‖ := by
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro n _
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro k _
      split_ifs
      · simp only [norm_mul,Complex.norm_conj]
        exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) (jacobi_norm_le m n))
          (mul_le_of_le_one_right (norm_nonneg _) (jacobi_norm_le m k)) (by positivity) (norm_nonneg _)
      · simp only [norm_zero]; positivity
    _ = (∑ n ∈ cols,‖a n‖)^2 := by rw [sq,Finset.sum_mul]; simp only [mul_sum]
    _ ≤ _ := sq_sum_le_card_mul_sum_sq

/-- Heath–Brown's C is the supremum of the signed real part of Σ₂. -/
def layerNorm (δ : ℕ) (rows cols : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  sSup (Set.range (fun a : ℕ → ℂ => (gcdLayer rows cols w a δ).re/(∑ n ∈ cols,‖a n‖^2)))

private theorem layer_ratios_bdd (δ : ℕ) (rows cols : Finset ℕ) (w : ℕ → ℝ) :
    BddAbove (Set.range (fun a : ℕ → ℂ => (gcdLayer rows cols w a δ).re/(∑ n ∈ cols,‖a n‖^2))) := by
  refine ⟨(∑ m ∈ rows,|w m|)*cols.card,?_⟩
  rintro _ ⟨b,rfl⟩
  have hp : 0 ≤ ∑ n ∈ cols,‖b n‖^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  rcases hp.eq_or_lt with h0|hp'
  · simp only [←h0,div_zero]
    exact mul_nonneg (sum_nonneg (fun _ _ => abs_nonneg _)) (Nat.cast_nonneg _)
  · exact (div_le_iff₀ hp').mpr ((Complex.re_le_norm _).trans (layer_elementary_bound ..))

private theorem layer_le_norm (δ : ℕ) (rows cols : Finset ℕ) (w : ℕ → ℝ) (a : ℕ → ℂ) :
    (gcdLayer rows cols w a δ).re ≤ layerNorm δ rows cols w*(∑ n ∈ cols,‖a n‖^2) := by
  have hp : 0 ≤ ∑ n ∈ cols,‖a n‖^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  rcases hp.eq_or_lt with h0|hp'
  · simpa only [←h0,mul_zero] using ((Complex.re_le_norm _).trans (layer_elementary_bound δ rows cols w a))
  · exact (div_le_iff₀ hp').mp (le_csSup (layer_ratios_bdd δ rows cols w) (Set.mem_range_self a))

private theorem norm_le_of_energy_le {rows cols : Finset ℕ} {w : ℕ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ a : ℕ → ℂ, energy rows cols w a ≤ B*∑ n ∈ cols,‖a n‖^2) :
    weightedJacobiNorm rows cols w ≤ B := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨a,rfl⟩
  have hp : 0 ≤ ∑ n ∈ cols,‖a n‖^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  rcases hp.eq_or_lt with h0|hp
  · simpa only [energyRatio,←h0,div_zero] using hB
  · exact (div_le_iff₀ hp).mpr (h a)

private theorem norm_mono_columns {s t : Finset ℕ} (hst : s ⊆ t) (rows : Finset ℕ) (w : ℕ → ℝ) :
    weightedJacobiNorm rows s w ≤ weightedJacobiNorm rows t w := by
  classical
  apply norm_le_of_energy_le (weightedJacobiNorm_nonneg ..)
  intro a
  let b (n : ℕ) := if n ∈ s then a n else 0
  have hf : t.filter (·∈s) = s := by ext n; simp [and_iff_right_of_imp (fun h => hst h)]
  have he := energy_le_norm rows t w b
  simpa only [energy,b,ite_mul,zero_mul,apply_ite norm,norm_zero,ite_pow,zero_pow (by decide : 2≠0),
    ←sum_filter,hf] using he

/-- The odd squarefree column indices in Heath--Brown's open-left dyadic interval. -/
def dyadicColumns (N : ℝ) : Finset ℕ :=
  (Icc 1 ⌊2*N⌋₊).filter (fun n => Odd n ∧ Squarefree n ∧ N < (n:ℝ))

private theorem mem_dyadic {n : ℕ} {N : ℝ} (hN : 0 < N) :
    n ∈ dyadicColumns N ↔ Odd n ∧ Squarefree n ∧ N < (n:ℝ) ∧ (n:ℝ) ≤ 2*N := by
  simp only [dyadicColumns,mem_filter,mem_Icc,Nat.le_floor_iff (by linarith : 0≤2*N)]
  constructor
  · exact fun h => ⟨h.2.1,h.2.2.1,h.2.2.2,h.1.2⟩
  · intro h
    have hn : 0 < n := by exact_mod_cast hN.trans h.2.2.1
    exact ⟨⟨hn,h.2.2.2⟩,h.1,h.2.1,h.2.2.1⟩

private theorem quotient_subset_dyadic {N : ℝ} {e : ℕ} (hN : 0 < N) (he : 0 < e) :
    quotientColumns (dyadicColumns N) e ⊆ dyadicColumns (N/e) := by
  have he' : 0 < (e:ℝ) := by exact_mod_cast he
  intro r hr
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hr
  obtain ⟨hn,hdvd⟩ := mem_filter.mp hn
  have hn' := (mem_dyadic hN).mp hn
  have hprod := Nat.mul_div_cancel' hdvd
  have hcast : (e:ℝ)*(n/e:ℕ) = n := by exact_mod_cast hprod
  apply (mem_dyadic (div_pos hN he')).mpr
  refine ⟨(Nat.odd_mul.mp (hprod ▸ hn'.1)).2, hn'.2.1.squarefree_of_dvd ⟨e,by
    rw [mul_comm]; exact hprod.symm⟩, ?_,?_⟩
  · rw [div_lt_iff₀ he',mul_comm, hcast]
    exact hn'.2.2.1
  · rw [←mul_div_assoc,(le_div_iff₀ he'),mul_comm,hcast]
    exact hn'.2.2.2

/-- Heath--Brown (1995), Lemma 2. The smaller scale N₁ is independent of
the coefficients. The arbitrary nonnegative row weights include the smooth
weight times the squarefree-kernel cutoff in B(M,N,K). -/
theorem heathBrown_lemma_two {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (rows : Finset ℕ) (w : ℕ → ℝ) (N Δ₀ : ℝ),
      (∀ m ∈ rows,0 ≤ w m) → 1 ≤ Δ₀ → Δ₀ ≤ N →
      ∃ N₁ : ℝ, 0 < N₁ ∧ N₁ ≤ N/Δ₀ ∧
        weightedJacobiNorm rows (dyadicColumns N) w ≤
          (∑ δ ∈ Icc 1 ⌊Δ₀⌋₊,layerNorm δ rows (dyadicColumns N) w) +
          C*N^ε*weightedJacobiNorm rows (dyadicColumns N₁) w := by
  classical
  obtain ⟨C,hC,h⟩ := gcd_reduction_coefficients hε
  refine ⟨C*2^ε,by positivity,?_⟩
  intro rows w N Δ hw hΔ hN
  have hΔ' := zero_lt_one.trans_le hΔ
  have hN' := hΔ'.trans_le hN
  let H := ⌊2*N⌋₊
  let T := ⌊Δ⌋₊
  let I := Icc 1 H
  let V := insert (T+1) (((I.filter (T<·)) ×ˢ I).image (fun i : ℕ×ℕ => i.1*i.2))
  let B (e : ℕ) := weightedJacobiNorm rows (dyadicColumns (N/e)) w
  obtain ⟨e,he,hm⟩ := V.exists_max_image B (insert_nonempty ..)
  have hmin (v : ℕ) (hv : v ∈ V) : T<v := by
    rcases mem_insert.mp hv with rfl|h
    · omega
    · obtain ⟨⟨d,f⟩,hp,rfl⟩ := mem_image.mp h
      obtain ⟨hd,hf⟩ := mem_product.mp hp
      exact (mem_filter.mp hd).2.trans_le (Nat.le_mul_of_pos_right _ (mem_Icc.mp hf).1)
  have he' : Δ < (e:ℝ) := (Nat.floor_lt hΔ'.le).mp (hmin e he)
  have hN₁ := div_pos hN' (hΔ'.trans he')
  refine ⟨N/e,hN₁,div_le_div_of_nonneg_left hN'.le hΔ' he'.le,?_⟩
  have hcol (n : ℕ) (hn : n ∈ dyadicColumns N) : 0 < n ∧ n ≤ H := (mem_Icc.mp (mem_filter.mp hn).1)
  have hsub (δ : ℕ) (hδ : δ ∈ I) (hT : T<δ) (d : ℕ) (hd : d∈I) :
      weightedJacobiNorm rows (quotientColumns (dyadicColumns N) (δ*d)) w ≤ B e := by
    apply (norm_mono_columns (quotient_subset_dyadic hN' (Nat.mul_pos (mem_Icc.mp hδ).1 (mem_Icc.mp hd).1)) rows w).trans
    apply hm
    exact mem_insert_of_mem (mem_image.mpr ⟨(δ,d),mem_product.mpr ⟨mem_filter.mpr ⟨hδ,hT⟩,hd⟩,rfl⟩)
  have hTI : I.filter (·≤T) = Icc 1 T := by
    have hTH : T ≤ H := Nat.floor_mono (by linarith : Δ≤2*N)
    ext δ
    simp only [I,mem_filter,mem_Icc]
    omega
  have hB₀ : 0 ≤ B e := weightedJacobiNorm_nonneg ..
  have hL₀ (δ : ℕ) : 0 ≤ layerNorm δ rows (dyadicColumns N) w := by
    have h := le_csSup (layer_ratios_bdd δ rows (dyadicColumns N) w) (Set.mem_range_self (0 : ℕ → ℂ))
    simpa [layerNorm] using h
  have hP : C*(H:ℝ)^ε*B e ≤ (C*2^ε)*N^ε*B e := by
    have h' := Real.rpow_le_rpow (Nat.cast_nonneg H) (Nat.floor_le (by positivity : 0 ≤ 2*N)) hε.le
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hN'.le] at h'
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h' hC.le).trans_eq (mul_assoc ..).symm) hB₀
  apply norm_le_of_energy_le (add_nonneg (sum_nonneg (fun δ _ => hL₀ δ)) (by positivity))
  intro a
  have ha := h H T rows (dyadicColumns N) w a (B e) hcol hw hB₀ hsub
  change _ ≤ (∑ δ ∈ I.filter (·≤T),_) + _ at ha
  rw [hTI] at ha
  apply ha.trans
  rw [add_mul,sum_mul]
  apply add_le_add (sum_le_sum (fun δ _ => layer_le_norm δ rows (dyadicColumns N) w a))
  exact mul_le_mul_of_nonneg_right hP (sum_nonneg (fun _ _ => sq_nonneg _))

/-- The terminal dyadic scale in the repeated gcd reduction. -/
theorem weightedJacobiNorm_dyadic_elementary (rows : Finset ℕ) (w : ℕ → ℝ)
    {N : ℝ} (hN : 0≤N) :
    weightedJacobiNorm rows (dyadicColumns N) w ≤ (∑ m∈rows,|w m|)*(2*N) := by
  have hc : ((dyadicColumns N).card:ℝ)≤2*N := by
    apply (le_trans _ (Nat.floor_le (by positivity : 0≤2*N)))
    exact_mod_cast (card_filter_le ..).trans_eq (by simp : (Icc 1 ⌊2*N⌋₊).card = ⌊2*N⌋₊)
  apply norm_le_of_energy_le (by positivity)
  intro a
  apply (elementary_bound rows (dyadicColumns N) w a).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc
    (sum_nonneg fun _ _ => abs_nonneg _)) (sum_nonneg fun _ _ => sq_nonneg _)

end
end AbcLFunctions.HeathBrown
