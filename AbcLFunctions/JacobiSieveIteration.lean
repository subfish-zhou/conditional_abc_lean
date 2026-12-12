import AbcLFunctions.QuadraticSieveMoment

namespace AbcLFunctions.HeathBrown
open Finset
noncomputable section

/-- A uniform bound for the Jacobi quadratic form in rectangles with longer row side. -/
def RectangleBound (weight : ℝ → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∀ (M N : ℝ), 1≤N → N≤M →
    ∀ (rows cols : Finset ℕ) (a : ℕ → ℂ),
    (∀ q ∈ rows, Odd q ∧ Squarefree q ∧ (q:ℝ)≤M) →
    (∀ n ∈ cols, Odd n ∧ Squarefree n ∧ (n:ℝ)≤N) →
    ∑ q ∈ rows, ‖∑ n ∈ cols,a n*(jacobiSym n q:ℂ)‖^2 ≤
      C*(M*N)^ε*weight M N*∑ n ∈ cols,‖a n‖^2

/-- Estimate (14) for arbitrary odd squarefree subfamilies of the box. -/
def AdmissibleExponent (ξ : ℝ) := RectangleBound (fun M N => M+N^ξ)

/-- The initial exponent in Heath–Brown's iteration follows from the ordinary
large sieve and quadratic reciprocity. -/
theorem admissibleExponent_two : AdmissibleExponent 2 := by
  intro ε hε
  let L := 1+1/ε
  have hL : 1≤L := le_add_of_nonneg_right (by positivity)
  refine ⟨4*L,by positivity,?_⟩
  intro M N hN hNM rows cols a hr hc
  have hM := hN.trans hNM
  have hN' := zero_lt_one.trans_le hN
  have hM' := zero_lt_one.trans_le hM
  have hP : 1 ≤ (M*N)^ε := Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hM hN) hε.le
  let Q := ⌊N⌋₊
  let R := ⌊M⌋₊+1
  have hR : (R:ℝ) ≤ 2*M := by dsimp only [R]; push_cast; linarith [Nat.floor_le hM'.le]
  have hQ : (Q:ℝ) ≤ N := Nat.floor_le hN'.le
  have hQ₁ : 1 ≤ Q := Nat.le_floor (by simpa using hN)
  have hQ' : 0<(Q:ℝ)^2 := by exact_mod_cast (pow_pos (by omega : 0<Q) 2)
  have hQN := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ 2
  have hQP : (Q:ℝ)^2 ≤ M*N := by nlinarith only [hQN,mul_le_mul_of_nonneg_right hNM hN'.le]
  have hlog := (Real.log_le_log hQ' hQP).trans (Real.log_le_rpow_div (by positivity) hε)
  have hhar : (harmonic (Q^2):ℝ) ≤ L*(M*N)^ε := by
    have hh := harmonic_le_one_add_log (Q^2)
    rw [Nat.cast_pow] at hh
    dsimp only [L]
    calc
      _ ≤ (M*N)^ε + (M*N)^ε / ε := hh.trans (add_le_add hP hlog)
      _ = _ := by ring
  have hlead : (R:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ) ≤ 2*L*(M*N)^ε*(M+N^(2:ℝ)) := by
    rw [Real.rpow_two]
    have hscale : 1 ≤ L*(M*N)^ε := one_le_mul_of_one_le_of_one_le hL hP
    have hl := le_mul_of_one_le_left (by positivity : 0≤2*M) hscale
    have hs := mul_le_mul_of_nonneg_left hhar (sq_nonneg (Q:ℝ))
    have hs' := mul_le_mul_of_nonneg_right hQN (by positivity : 0≤L*(M*N)^ε)
    nlinarith only [hR,hl,hs,hs',mul_nonneg (sq_nonneg N) (by positivity : 0≤L*(M*N)^ε)]
  have hb := jacobi_column_large_sieve Q R rows cols a
    (fun q hq => ⟨(hr q hq).1, Nat.lt_succ_of_le (Nat.le_floor (hr q hq).2.2)⟩)
    (fun n hn => ⟨(hc n hn).1,(hc n hn).2.1,Nat.le_floor (hc n hn).2.2⟩)
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  linarith only [hlead]

/-- Lemma 7 on upper-bound rectangles implies its improved exponent (Lemma 8).
Enlarging the row side preserves the actual row set and coefficients. -/
theorem admissibleExponent_of_lemma_seven {ξ : ℝ} (hξ : 1<ξ)
    (h : RectangleBound (fun M N => M+M^(1-ξ)*N^(2*ξ-1))) :
    AdmissibleExponent ((2*ξ-1)/ξ) := by
  let β := (2*ξ-1)/ξ
  have hξ' : 0<ξ := by linarith
  have hβ : 1 ≤ β := (le_div_iff₀ hξ').mpr (by linarith)
  have hβ' : β ≤ 2 := (div_le_iff₀ hξ').mpr (by linarith)
  intro ε hε
  obtain ⟨C,hC,H⟩ := h (ε/2) (half_pos hε)
  refine ⟨2*C,by positivity,?_⟩
  intro M N hN hNM rows cols a hr hc
  have hM := hN.trans hNM
  have hNp := zero_lt_one.trans_le hN
  have hMp := zero_lt_one.trans_le hM
  let R := max M (N^β)
  have hR := le_max_left M (N^β)
  have hRN : N^β ≤ R := le_max_right .. 
  have hprod : R ≤ M*N := by
    apply max_le (le_mul_of_one_le_right hMp.le hN)
    calc
      N^β ≤ N^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le hN hβ'
      _ ≤ M*N := by rw [Real.rpow_two]; nlinarith only [mul_le_mul_of_nonneg_right hNM hNp.le]
  have hscale : (R*N)^(ε/2) ≤ (M*N)^ε := by
    have h' : R*N ≤ (M*N)^2 := by
      rw [sq]; exact mul_le_mul hprod (le_mul_of_one_le_left hNp.le hM) hNp.le (by positivity)
    apply (Real.rpow_le_rpow (mul_nonneg (hMp.le.trans hR) hNp.le) h' (half_pos hε).le).trans_eq
    rw [←Real.rpow_natCast_mul (by positivity)]
    congr 1
    push_cast
    ring
  have hterm : R^(1-ξ)*N^(2*ξ-1) ≤ N^β := by
    apply (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hNp _) hRN
      (by linarith : 1-ξ≤0)) (Real.rpow_nonneg hNp.le _)).trans_eq
    rw [←Real.rpow_mul hNp.le,←Real.rpow_add hNp]
    congr 1
    dsimp [β]
    field_simp
    ring
  have hsum : R+R^(1-ξ)*N^(2*ξ-1) ≤ 2*(M+N^β) := by
    have hh : R ≤ M+N^β := max_le (le_add_of_nonneg_right (Real.rpow_nonneg hNp.le _))
      (le_add_of_nonneg_left hMp.le)
    linarith only [hh,hterm,hMp]
  have hh := H R N hN (hNM.trans hR) rows cols a
    (fun q hq => ⟨(hr q hq).1,(hr q hq).2.1,((hr q hq).2.2).trans hR⟩) hc
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  have hRp : 0 ≤ R := hMp.le.trans hR
  have hi := mul_le_mul (mul_le_mul_of_nonneg_left hscale hC.le) hsum
    (by positivity : 0≤R+R^(1-ξ)*N^(2*ξ-1)) (by positivity : 0≤C*(M*N)^ε)
  exact hi.trans_eq (by dsimp only [β]; ring)



/-- Applying Lemma 8 n times gives exactly 1+1/(n+1), starting from the
ordinary large sieve. The implied constants may depend on n. -/
theorem admissibleExponent_iterate
    (step : ∀ ξ : ℝ, 1<ξ → ξ≤2 → AdmissibleExponent ξ →
      RectangleBound (fun M N => M+M^(1-ξ)*N^(2*ξ-1))) (n : ℕ) :
    AdmissibleExponent (1+1/((n:ℝ)+1)) := by
  induction n with
  | zero => norm_num; exact admissibleExponent_two
  | succ n ih =>
    let ξ := 1+1/((n:ℝ)+1)
    have hξ : 1<ξ := by
      dsimp only [ξ]
      linarith only [show 0 < 1/((n:ℝ)+1) by positivity]
    have hξ' : ξ≤2 := by
      dsimp [ξ]
      have : 1/((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])
      linarith
    have hh := admissibleExponent_of_lemma_seven hξ (step ξ hξ hξ' ih)
    have he : (2*ξ-1)/ξ = 1+1/((n.succ:ℝ)+1) := by
      dsimp only [ξ]
      push_cast
      field_simp
      ring
    exact he ▸ hh

/-- In the quantifiers of Li–Liu–Zhai (4.4), the entire large sieve follows
from the mixed-power estimate of Heath–Brown's Lemma 7 on upper-bound rectangles. -/
theorem heathBrown_of_lemma_seven
    (step : ∀ ξ : ℝ, 1<ξ → ξ≤2 → AdmissibleExponent ξ →
      RectangleBound (fun M N => M+M^(1-ξ)*N^(2*ξ-1))) :
    HeathBrownQuadraticLargeSieve := by
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (2/ε)
  let θ := 1/((n:ℝ)+1)
  have hθ : θ ≤ ε/2 := by
    apply (div_le_iff₀ (by positivity : 0<(n:ℝ)+1)).mpr
    have h := (div_lt_iff₀ hε).mp hn
    nlinarith
  obtain ⟨C,hC,H⟩ := admissibleExponent_iterate step n (ε/4) (by positivity)
  refine ⟨4*C*2^ε,by positivity,?_⟩
  intro D U rows cols hD hU hr hc a
  let X := max (2*D) U
  have hX : 1≤X := hU.trans (le_max_right ..)
  have hXp := zero_lt_one.trans_le hX
  have hDp := zero_lt_one.trans_le hD
  have hUp := zero_lt_one.trans_le hU
  have hP := mul_pos hDp hUp
  have h := H X X hX le_rfl rows cols a
    (fun q hq => ⟨(hr q hq).1,(hr q hq).2.1,((hr q hq).2.2.2.le.trans (le_max_left ..))⟩)
    (fun n hn => ⟨(hc n hn).1,(hc n hn).2.1,((hc n hn).2.2.trans (le_max_right ..))⟩)
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  change C*(X*X)^(ε/4)*(X+X^(1+θ)) ≤ _
  have hxsum : X≤2*(D+U) := max_le (by linarith) (by linarith)
  have hxprod : X≤2*(D*U) := max_le (by nlinarith [le_mul_of_one_le_right hDp.le hU])
    (by nlinarith [le_mul_of_one_le_left hUp.le hD])
  have hh : X ≤ X^(1+θ) := by
    rw [Real.rpow_add hXp,Real.rpow_one]
    exact le_mul_of_one_le_right hXp.le (Real.one_le_rpow hX (by dsimp [θ]; positivity))
  have hxpow : (X*X)^(ε/4) * X^(1+θ) = X*X^(ε/2+θ) := by
    rw [←sq,←Real.rpow_natCast_mul hXp.le,←Real.rpow_add hXp]
    rw [show ((2:ℕ):ℝ)*(ε/4)+(1+θ) = 1+(ε/2+θ) by push_cast; ring, Real.rpow_add hXp,Real.rpow_one]
  have hsmall : X^(ε/2+θ) ≤ 2^ε*(D*U)^ε := by
    rw [←Real.mul_rpow (by norm_num : (0:ℝ)≤2) hP.le]
    exact (Real.rpow_le_rpow_of_exponent_le hX (by linarith)).trans (Real.rpow_le_rpow hXp.le hxprod hε.le)
  calc
    _ ≤ C*(X*X)^(ε/4)*(X^(1+θ)+X^(1+θ)) := by gcongr
    _ = 2*C*((X*X)^(ε/4)*X^(1+θ)) := by ring
    _ ≤ 2*C*((2*(D+U))*(2^ε*(D*U)^ε)) := by
      rw [hxpow]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hxsum hsmall (by positivity) (by positivity)) (by positivity)
    _ = _ := by ring

end
end AbcLFunctions.HeathBrown


