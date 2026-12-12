import AbcLFunctions.JacobiUnbalancedSieve
import AbcLFunctions.FullCoefficientBound
import AbcLFunctions.SieveDecompositionWeight
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

namespace AbcLFunctions
open Finset
noncomputable section

/-- Quadratic large sieve for odd squarefree rows and columns. Both index
sets can be restricted, so the coprimality and sign restrictions of §4.2 apply. -/
def HeathBrownQuadraticLargeSieve : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ (D U : ℝ) (rows cols : Finset ℕ),
    1 ≤ D → 1 ≤ U →
    (∀ d ∈ rows, Odd d ∧ Squarefree d ∧ D ≤ d ∧ (d:ℝ) < 2*D) →
    (∀ r ∈ cols, Odd r ∧ Squarefree r ∧ (r:ℝ) ≤ U) →
    ∀ c : ℕ → ℂ, ∑ d ∈ rows, ‖∑ r ∈ cols, c r * (jacobiSym r d : ℂ)‖^2 ≤
      K * (D*U)^ε * (D+U) * ∑ r ∈ cols, ‖c r‖^2

/-- The same quadratic large sieve restricted to a set of parameter pairs. -/
def QuadraticLargeSieveOn (region : ℝ → ℝ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ (D U : ℝ) (rows cols : Finset ℕ),
    1 ≤ D → 1 ≤ U → region D U →
    (∀ d ∈ rows, Odd d ∧ Squarefree d ∧ D ≤ d ∧ (d:ℝ) < 2*D) →
    (∀ r ∈ cols, Odd r ∧ Squarefree r ∧ (r:ℝ) ≤ U) →
    ∀ c : ℕ → ℂ, ∑ d ∈ rows, ‖∑ r ∈ cols, c r * (jacobiSym r d : ℂ)‖^2 ≤
      K * (D*U)^ε * (D+U) * ∑ r ∈ cols, ‖c r‖^2

/-- The general quadratic large sieve requires only the middle range after
the ordinary primitive-character large sieve and quadratic reciprocity. -/
theorem heathBrown_iff_middle_range : HeathBrownQuadraticLargeSieve ↔
    QuadraticLargeSieveOn (fun D U => U < D^2 ∧ D < U^2) := by
  constructor
  · intro h ε hε
    obtain ⟨K,hK,h⟩ := h ε hε
    exact ⟨K,hK,fun D U rows cols hD hU _ => h D U rows cols hD hU⟩
  · intro h ε hε
    obtain ⟨A,hA,ha⟩ := h ε hε
    obtain ⟨B,_,hb⟩ := heathBrown_of_square_separation hε
    refine ⟨max A B,hA.trans_le (le_max_left _ _),?_⟩
    intro D U rows cols hD hU hr hc c
    have hprod : 0 ≤ D*U := mul_nonneg (by linarith) (by linarith)
    have hsum : 0 ≤ ∑ n ∈ cols, ‖c n‖^2 := sum_nonneg (fun _ _ => sq_nonneg _)
    have hmono (x y : ℝ) (hxy : x ≤ y) :
        x*(D*U)^ε*(D+U)*∑ n ∈ cols, ‖c n‖^2 ≤
          y*(D*U)^ε*(D+U)*∑ n ∈ cols, ‖c n‖^2 := by
      apply mul_le_mul_of_nonneg_right _ hsum
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      exact mul_le_mul_of_nonneg_right hxy (Real.rpow_nonneg hprod _)
    by_cases hmid : U < D^2 ∧ D < U^2
    · exact (ha D U rows cols hD hU hmid hr hc c).trans (hmono _ _ (le_max_left _ _))
    · have hsep : D^2 ≤ U ∨ U^2 ≤ D := by simpa only [not_and_or, not_lt] using hmid
      exact (hb D U rows cols hD hU hsep hr hc c).trans (hmono _ _ (le_max_right _ _))

theorem quadraticLargeSieveOn_univ (h : HeathBrownQuadraticLargeSieve) :
    QuadraticLargeSieveOn (fun _ _ => True) := by
  intro ε hε
  obtain ⟨K,hK,h⟩ := h ε hε
  exact ⟨K,hK,fun D U rows cols hD hU _ => h D U rows cols hD hU⟩

private theorem exists_sieve_indices (n : ℕ) (hn : n ≠ 0) :
    ∃ i : (ℕ × ℕ) × ℕ, Odd i.1.2 ∧ Odd i.2 ∧ Squarefree i.2 ∧
      n = (2^i.1.1 * i.1.2^2) * i.2 := by
  obtain ⟨j,m,hm,hnm⟩ := Nat.exists_eq_two_pow_mul_odd hn
  obtain ⟨a,r,he,hs⟩ := exists_sq_mul_squarefree m
  rw [← he] at hm hnm
  exact ⟨((j,a),r), (Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp (Nat.odd_mul.mp hm).1,
    (Nat.odd_mul.mp hm).2, hs, hnm.trans (mul_assoc ..).symm⟩

private def indices (n : ℕ) : (ℕ × ℕ) × ℕ :=
  if h : n ≠ 0 then (exists_sieve_indices n h).choose else ((0,0),0)

private theorem indices_spec {n : ℕ} (hn : n ≠ 0) :
    Odd (indices n).1.2 ∧ Odd (indices n).2 ∧ Squarefree (indices n).2 ∧
    n = (2^(indices n).1.1 * (indices n).1.2^2) * (indices n).2 := by
  simpa only [indices, dite_eq_left hn] using (exists_sieve_indices n hn).choose_spec

private def base (i : ℕ × ℕ) : ℕ := 2^i.1 * i.2^2
private def columns (s : Finset ℕ) (i : ℕ × ℕ) : Finset ℕ :=
  (s.filter (fun n => (indices n).1 = i)).image (fun n => (indices n).2)
private def weight (i : ℕ × ℕ) : ℝ := (2:ℝ)^(-(i.1:ℝ)/2) * (i.2:ℝ)⁻¹

private theorem pos_of_odd {n : ℕ} (hn : Odd n) : 0 < n := by
  obtain ⟨k,h⟩ := hn
  omega

private theorem inv_sqrt_base (i : ℕ × ℕ) : (Real.sqrt (base i))⁻¹ = weight i := by
  simp only [base, weight, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [Real.sqrt_mul (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) _), Real.sqrt_sq (Nat.cast_nonneg _), mul_inv]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2:ℝ), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  congr 2
  ring

private def slice (E : RationalCurve) (s : Finset ℕ) (i : ℕ × ℕ) (d : ℕ) : ℂ :=
  ∑ r ∈ columns s i, (rationalUnitaryCoeff E (base i*r) / (Real.sqrt r : ℝ)) * (jacobiSym r d : ℂ)

private theorem grouped_partial_sum (E : RationalCurve) (s : Finset ℕ)
    (hs : ∀ n ∈ s, n ≠ 0) (d : ℕ) :
    ∑ n ∈ s, (rationalUnitaryCoeff E n / (Real.sqrt n : ℝ)) * (jacobiSym n d : ℂ) =
      ∑ i ∈ s.image (fun n => (indices n).1),
        ((weight i:ℂ) * (jacobiSym (base i) d : ℂ)) * slice E s i d := by
  classical
  rw [← sum_fiberwise_of_maps_to (t := s.image (fun n => (indices n).1))
    (g := fun n => (indices n).1) (fun n hn => mem_image_of_mem _ hn)]
  apply sum_congr rfl
  intro i _
  simp only [slice, columns, mul_sum]
  rw [sum_image]
  · apply sum_congr rfl
    intro n hn
    obtain ⟨hns,hi⟩ := mem_filter.mp hn
    have he : n = base i * (indices n).2 := by simpa [base,hi] using (indices_spec (hs n hns)).2.2.2
    conv_lhs => rw [he]
    rw [Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _),Nat.cast_mul,jacobiSym.mul_left,
      Int.cast_mul, ← inv_sqrt_base]
    push_cast
    ring
  · intro n hn m hm heq
    obtain ⟨hn,hi⟩ := mem_filter.mp hn
    obtain ⟨hm,hj⟩ := mem_filter.mp hm
    have h1 := (indices_spec (hs n hn)).2.2.2
    have h2 := (indices_spec (hs m hm)).2.2.2
    rw [hi] at h1
    change (indices n).2 = (indices m).2 at heq
    rw [hj, ← heq] at h2
    exact h1.trans h2.symm

private theorem partial_from_slices (E : RationalCurve) (s rows : Finset ℕ)
    (hs : ∀ n ∈ s, n ≠ 0) {x B : ℝ} (hx : 1 ≤ x)
    (hsize : ∀ n ∈ s, (n:ℝ) ≤ x) (hB : 0 ≤ B)
    (h : ∀ i ∈ s.image (fun n => (indices n).1), ∑ d ∈ rows, ‖slice E s i d‖ ≤ B) :
    ∑ d ∈ rows, ‖∑ n ∈ s, rationalUnitaryCoeff E n / (Real.sqrt n : ℝ) * (jacobiSym n d : ℂ)‖ ≤
      ((1-(2 : ℝ)^(-(1:ℝ)/2))⁻¹ * (1+Real.log x)) * B := by
  let J := s.image (fun n => (indices n).1)
  have hw (i : ℕ × ℕ) : 0 ≤ weight i := by dsimp [weight]; positivity
  have hj (i : ℕ × ℕ) (hi : i ∈ J) : 1 ≤ i.2 ∧ (i.2:ℝ) ≤ x := by
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
    obtain ⟨ha,hr,_,he⟩ := indices_spec (hs n hn)
    have hdiv : (indices n).1.2 ∣ n := by
      conv_rhs => rw [he]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _) _
    exact ⟨pos_of_odd ha, (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (hs n hn)) hdiv : ((indices n).1.2:ℝ) ≤ n) |>.trans (hsize n hn)⟩
  calc
    _ ≤ ∑ d ∈ rows, ∑ i ∈ J, weight i * ‖slice E s i d‖ := by
      apply sum_le_sum
      intro d _
      rw [grouped_partial_sum E s hs]
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro i _
      have hsym : ‖(jacobiSym (base i) d : ℂ)‖ ≤ 1 := by
        rcases jacobiSym.trichotomy (base i) d with h | h | h <;> rw [h] <;> norm_num
      simp only [norm_mul, Complex.norm_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hw i) hsym) (norm_nonneg _)
    _ = ∑ i ∈ J, weight i * ∑ d ∈ rows, ‖slice E s i d‖ := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ i ∈ J, weight i * B := sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hw i))
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (sieve_decomposition_weight_bound x hx J hj) hB

private theorem row_card_bound {D : ℝ} (hD : 1 ≤ D) (rows : Finset ℕ)
    (hr : ∀ d ∈ rows, Odd d ∧ Squarefree d ∧ D ≤ d ∧ (d:ℝ) < 2*D) :
    (rows.card:ℝ) ≤ 2*D := by
  have hsub : rows ⊆ Icc 1 ⌊2*D⌋₊ := by
    intro d hd
    exact mem_Icc.mpr ⟨pos_of_odd (hr d hd).1, Nat.le_floor (hr d hd).2.2.2.le⟩
  have hc := card_le_card hsub
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at hc
  exact (by exact_mod_cast hc : (rows.card:ℝ) ≤ ⌊2*D⌋₊).trans (Nat.floor_le (by linarith))

/-- The finite partial-sum estimate before exponential smoothing in §4.2.
The input is restricted to the specified parameter region; the coefficients
here are those of the actual curve, and the subsets of positive indices are arbitrary. -/
theorem elliptic_jacobi_partial_sum_on {region : ℝ → ℝ → Prop} (HB : QuadraticLargeSieveOn region)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : RationalCurve) (D x : ℝ) (rows s : Finset ℕ),
      1 ≤ D → 1 ≤ x → region D x →
      (∀ d ∈ rows, Odd d ∧ Squarefree d ∧ D ≤ d ∧ (d:ℝ) < 2*D) →
      (∀ n ∈ s, 0 < n ∧ (n:ℝ) ≤ x) →
      ∑ d ∈ rows, ‖∑ n ∈ s, rationalUnitaryCoeff E n / (Real.sqrt n : ℝ) * (jacobiSym n d : ℂ)‖ ≤
        C * (D*x)^ε * Real.sqrt (D*(D+x)) := by
  let e := ε/2
  have he : 0 < e := by dsimp [e]; linarith
  obtain ⟨K,hK,hHB⟩ := HB e he
  obtain ⟨A,hA,hcoeff⟩ := rationalUnitaryCoeff_sieve_square_sum he
  let L := (1-(2:ℝ)^(-(1:ℝ)/2))⁻¹
  have hL : 0 < L := inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)))
  let k := Real.sqrt (2*K*A)
  have hk : 0 < k := Real.sqrt_pos.mpr (by positivity)
  refine ⟨L*(1+e⁻¹)*k,by positivity,?_⟩
  intro E D x rows s hD hx hregion hrows hs
  have hDp : 0 < D := zero_lt_one.trans_le hD
  have hxp : 0 < x := zero_lt_one.trans_le hx
  have hdx : x ≤ D*x := le_mul_of_one_le_left hxp.le hD
  let P := (D*x)^e
  have hP : 0 < P := Real.rpow_pos_of_pos (mul_pos hDp hxp) _
  have hxP : x^e ≤ P := Real.rpow_le_rpow hxp.le hdx he.le
  have hlog : 1+Real.log x ≤ (1+e⁻¹)*P := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxp e)
    rw [Real.log_rpow hxp] at h
    have hl : Real.log x ≤ e⁻¹*P := by
      rw [← div_eq_inv_mul, le_div_iff₀ he]
      linarith [mul_comm (Real.log x) e]
    have hone := (Real.one_le_rpow hx he.le).trans hxP
    linarith [mul_add P 1 e⁻¹, mul_comm (1+e⁻¹) P, mul_comm P e⁻¹]
  have hslice (i : ℕ × ℕ) (hi : i ∈ s.image (fun n => (indices n).1)) :
      ∑ d ∈ rows, ‖slice E s i d‖ ≤ k*P*Real.sqrt (D*(D+x)) := by
    obtain ⟨n0,hn0,hi0⟩ := mem_image.mp hi
    have hai : Odd i.2 := hi0 ▸ (indices_spec (hs n0 hn0).1.ne').1
    have hb : 0 < base i := Nat.mul_pos (by positivity) (pow_pos (pos_of_odd hai) _)
    have hcol (r : ℕ) (hr : r ∈ columns s i) :
        Odd r ∧ Squarefree r ∧ ((base i*r:ℕ):ℝ) ≤ x := by
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hr
      obtain ⟨hn,hi'⟩ := mem_filter.mp hn
      obtain ⟨_,hr,hsq,heq⟩ := indices_spec (hs n hn).1.ne'
      exact ⟨hr,hsq,(by simpa [base,hi'] using heq : n = base i*(indices n).2) ▸ (hs n hn).2⟩
    let c (r : ℕ) := rationalUnitaryCoeff E (base i*r) / (Real.sqrt r : ℝ)
    have hh := hHB D x rows (columns s i) hD hx hregion hrows (fun r hr => by
      obtain ⟨ho,hsq,hbnd⟩ := hcol r hr
      exact ⟨ho,hsq,(by exact_mod_cast Nat.le_mul_of_pos_left r hb : (r:ℝ) ≤ (base i*r:ℕ)).trans hbnd⟩) c
    have hh' := hcoeff E (base i) x (columns s i) hb hx (fun r hr =>
      ⟨pos_of_odd (hcol r hr).1,(hcol r hr).2.2⟩)
    have hsum : ∑ d ∈ rows, ‖slice E s i d‖^2 ≤ K*P*(D+x)*(A*P) := by
      exact hh.trans (mul_le_mul_of_nonneg_left (hh'.trans (mul_le_mul_of_nonneg_left hxP hA.le)) (by positivity))
    have hc := sq_sum_le_card_mul_sum_sq (s := rows) (f := fun d => ‖slice E s i d‖)
    have hsq := hc.trans (mul_le_mul (row_card_bound hD rows hrows) hsum (by positivity) (by positivity))
    have hk2 : k^2 = 2*K*A := Real.sq_sqrt (by positivity)
    have hr2 := Real.sq_sqrt (by positivity : 0 ≤ D*(D+x))
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ _ := hsq
      _ = _ := by rw [mul_pow, mul_pow,hk2,hr2]; ring
  have hgroup := partial_from_slices E s rows (fun n hn => (hs n hn).1.ne') hx
    (fun n hn => (hs n hn).2) (by positivity : 0 ≤ k*P*Real.sqrt (D*(D+x))) hslice
  calc
    _ ≤ _ := hgroup
    _ ≤ (L*((1+e⁻¹)*P))*(k*P*Real.sqrt (D*(D+x))) := by gcongr
    _ = _ := by
      have hpow : P*P = (D*x)^ε := by
        rw [show P*P = (D*x)^e * (D*x)^e from rfl, ← Real.rpow_add (mul_pos hDp hxp)]
        congr 1
        dsimp [e]
        ring
      rw [← hpow]
      ring

/-- The finite partial-sum estimate before exponential smoothing in §4.2.
Only Heath–Brown's character inequality is taken as input; the coefficients
here are those of the actual curve, and the subsets of positive indices are arbitrary. -/
theorem elliptic_jacobi_partial_sum_of_quadratic_large_sieve (HB : HeathBrownQuadraticLargeSieve)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : RationalCurve) (D x : ℝ) (rows s : Finset ℕ),
      1 ≤ D → 1 ≤ x →
      (∀ d ∈ rows, Odd d ∧ Squarefree d ∧ D ≤ d ∧ (d:ℝ) < 2*D) →
      (∀ n ∈ s, 0 < n ∧ (n:ℝ) ≤ x) →
      ∑ d ∈ rows, ‖∑ n ∈ s, rationalUnitaryCoeff E n / (Real.sqrt n : ℝ) * (jacobiSym n d : ℂ)‖ ≤
        C * (D*x)^ε * Real.sqrt (D*(D+x)) := by
  obtain ⟨K,hK,h⟩ := elliptic_jacobi_partial_sum_on (quadraticLargeSieveOn_univ HB) hε
  exact ⟨K,hK,fun E D x rows s hD hx => h E D x rows s hD hx trivial⟩
  
/-- Unconditional partial sums in both square-separated ranges. -/
theorem elliptic_jacobi_partial_sum_of_square_separation
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : RationalCurve) (D x : ℝ) (rows s : Finset ℕ),
      1 ≤ D → 1 ≤ x → (D^2 ≤ x ∨ x^2 ≤ D) →
      (∀ d ∈ rows, Odd d ∧ Squarefree d ∧ D ≤ d ∧ (d:ℝ) < 2*D) →
      (∀ n ∈ s, 0 < n ∧ (n:ℝ) ≤ x) →
      ∑ d ∈ rows, ‖∑ n ∈ s, rationalUnitaryCoeff E n / (Real.sqrt n : ℝ) * (jacobiSym n d : ℂ)‖ ≤
        C * (D*x)^ε * Real.sqrt (D*(D+x)) :=
  elliptic_jacobi_partial_sum_on (fun _ h => heathBrown_of_square_separation h) hε

end
end AbcLFunctions
