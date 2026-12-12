import AbcLFunctions.JacobiMainCancellation
import AbcLFunctions.JacobiCoprimePoisson
import AbcLFunctions.JacobiGcdReduction
import AbcLFunctions.DivisorMajorant

namespace AbcLFunctions.HeathBrown
open Finset ArithmeticFunction
open scoped ComplexConjugate
noncomputable section

/-- The Jacobi weight with the inverse-square-root normalization of both main terms. -/
def mainJacobiWeight (q n : ℕ) : ℂ := (jacobiSym (n:ℤ) q : ℂ)/(Real.sqrt n:ℂ)

private theorem mainJacobiWeight_mul (q m n : ℕ) :
    mainJacobiWeight q (m*n) = mainJacobiWeight q m*mainJacobiWeight q n := by
  simp only [mainJacobiWeight,Nat.cast_mul,jacobiSym.mul_left,Int.cast_mul,
    Real.sqrt_mul (Nat.cast_nonneg m),Complex.ofReal_mul]
  ring

private def jacobiWeightAF (q : ℕ) : ArithmeticFunction ℂ where
  toFun := mainJacobiWeight q
  map_zero' := by simp [mainJacobiWeight]

/-- The local product κ(Δ,q) is exactly the signed divisor sum occurring in M₃. -/
theorem main_kappa_divisor_sum (q : ℕ) {Δ : ℕ} (hd : Δ≠0) :
    (∏ p ∈ Δ.primeFactors,(1-mainJacobiWeight q p)) =
      ∑ e ∈ Δ.divisors, (moebius e : ℂ)*mainJacobiWeight q e := by
  have h : (jacobiWeightAF q).IsMultiplicative :=
    ⟨by simp [jacobiWeightAF,mainJacobiWeight,jacobiSym.one_left],
      fun {m n} _ => mainJacobiWeight_mul q m n⟩
  exact h.prodPrimeFactors_one_sub (jacobiWeightAF q) hd

/-- The local density in M₄ admits the same normalization with index u². -/
theorem main_totient_divisor_sum {q Δ : ℕ} (hd : 0<Δ) (hc : Δ.Coprime q) :
    (Δ.totient:ℂ)/Δ = ∑ u ∈ Δ.divisors,(moebius u:ℂ)*mainJacobiWeight q (u^2) := by
  rw [←coprime_poisson_density hd]
  apply sum_congr rfl
  intro u hu
  have huq := hc.coprime_dvd_left (Nat.dvd_of_mem_divisors hu)
  have hs := jacobiSym.sq_one' (by simpa only [Int.gcd_natCast_natCast] using huq : (u:ℤ).gcd q=1)
  simp [mainJacobiWeight,hs,Real.sqrt_sq (Nat.cast_nonneg u),div_eq_mul_inv]

private theorem collect_divisors {Δ K j T : ℕ} (hT : K*Δ^j≤T)
    (ok : ℕ → Prop) [DecidablePred ok] (F : ℕ → ℂ) :
    (∑ e ∈ Δ.divisors,∑ b ∈ (Icc 1 K).filter (fun b => Squarefree b ∧ ok b),
      (moebius e:ℂ)*F (e^j*b)) =
    ∑ w ∈ Icc 1 T, ((∑ e ∈ Δ.divisors,∑ b ∈ w.divisors.filter Squarefree,
        if b≤K ∧ ok b ∧ e^j*b=w then moebius e else 0 : ℤ):ℂ)*F w := by
  let B := (Icc 1 K).filter (fun b => Squarefree b ∧ ok b)
  let S := Icc 1 T
  have hloc (e : ℕ) (he : e ∈ Δ.divisors) (b : ℕ) (hb : b∈B) : e^j*b ∈ S := by
    obtain ⟨hm,_,_⟩ := mem_filter.mp hb
    obtain ⟨hl,hu⟩ := mem_Icc.mp hm
    apply mem_Icc.mpr
    have hed := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp he).2) (Nat.dvd_of_mem_divisors he)
    exact ⟨Nat.mul_pos (pow_pos (Nat.pos_of_mem_divisors he) _) hl,
      ((Nat.mul_le_mul (Nat.pow_le_pow_left hed _) hu).trans_eq (mul_comm ..)).trans hT⟩
  have hrewrite (e w : ℕ) (hw : w∈S) :
      (∑ b ∈ w.divisors.filter Squarefree, if b≤K ∧ ok b ∧ e^j*b=w then moebius e else 0) =
      ∑ b ∈ B, if e^j*b=w then moebius e else 0 := by
    rw [←sum_filter,←sum_filter]
    congr 1
    ext b
    simp only [B,mem_filter,mem_Icc,Nat.mem_divisors]
    constructor
    · rintro ⟨⟨⟨_,_⟩,hs⟩,hk,ho,he⟩
      exact ⟨⟨⟨Nat.one_le_iff_ne_zero.mpr hs.ne_zero,hk⟩,hs,ho⟩,he⟩
    · rintro ⟨⟨⟨_,hk⟩,hs,ho⟩,he⟩
      exact ⟨⟨⟨he ▸ dvd_mul_left b _,(Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hw).1)⟩,hs⟩,hk,ho,he⟩
  change (∑ e ∈ Δ.divisors,∑ b ∈ B,_) = ∑ w ∈ S,_
  calc
    _ = ∑ e ∈ Δ.divisors,∑ b ∈ B,∑ w ∈ S,if e^j*b=w then (moebius e:ℂ)*F w else 0 := by
      apply sum_congr rfl
      intro e he
      apply sum_congr rfl
      intro b hb
      simp [hloc e he b hb]
    _ = ∑ w ∈ S,∑ e ∈ Δ.divisors,∑ b ∈ B,if e^j*b=w then (moebius e:ℂ)*F w else 0 := by
      conv_lhs => arg 2; ext e; rw [sum_comm]
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro w hw
      simp_rw [fun e => hrewrite e w hw]
      push_cast
      rw [sum_mul]
      apply sum_congr rfl
      intro e _
      rw [sum_mul]
      apply sum_congr rfl
      intro b _
      split_ifs <;> simp_all


/-- Reindex the odd squarefree sum by the product w=e^j b. -/
private theorem collect_main_weight (q : ℕ) {Δ K j T : ℕ} (hΔ : Odd Δ) (hT : K*Δ^j≤T)
    (ok : ℕ → Prop) [DecidablePred ok] :
    (∑ e ∈ Δ.divisors,(moebius e:ℂ)*mainJacobiWeight q (e^j)) *
      (∑ b ∈ (Icc 1 K).filter (fun b => Squarefree b ∧ ok b ∧ Odd b),mainJacobiWeight q b) =
    ∑ w ∈ (Icc 1 T).filter Odd, ((∑ e ∈ Δ.divisors,∑ b ∈ w.divisors.filter Squarefree,
        if b≤K ∧ ok b ∧ e^j*b=w then moebius e else 0 : ℤ):ℂ)*mainJacobiWeight q w := by
  let F (w : ℕ) := if Odd w then mainJacobiWeight q w else 0
  have h := collect_divisors hT ok F
  apply Eq.trans _ (h.trans ?_)
  · rw [sum_mul]
    apply sum_congr rfl
    intro e he
    have hoe : Odd e := hΔ.of_dvd_nat (Nat.dvd_of_mem_divisors he)
    simp only [mul_sum,sum_filter]
    apply sum_congr rfl
    intro b _
    by_cases h₁ : Squarefree b ∧ ok b
    · by_cases h₂ : Odd b
      · have h₃ : Odd (e^j*b) := hoe.pow.mul h₂
        simp [h₁.1,h₁.2,h₂,h₃,F,mainJacobiWeight_mul,mul_assoc]
      · have h₃ : ¬Odd (e^j*b) := fun ho => h₂ (Nat.odd_mul.mp ho).2
        simp [h₁.1,h₁.2,h₂,h₃,F]
    · by_cases hs : Squarefree b <;> simp_all [F]
  · rw [sum_filter]
    apply sum_congr rfl
    intro w _
    by_cases ho : Odd w <;> simp [F,ho]

/-- For each odd Δ coprime to q, the actual κ- and totient-weighted main terms
differ by the explicit γ-weighted tail of Section 7 of Heath–Brown (1995).
The common factor φ(q)/(2q) times the test-function integral is omitted on both sides. -/
theorem main_terms_difference (q K : ℕ) {Δ : ℕ} (hd : Squarefree Δ) (ho : Odd Δ) (hc : Δ.Coprime q) :
    (∏ p ∈ Δ.primeFactors, (1-mainJacobiWeight q p)) *
      (∑ b ∈ (Icc 1 K).filter (fun b => Squarefree b ∧ Odd b),mainJacobiWeight q b) -
    ((Δ.totient:ℂ)/Δ) *
      (∑ v ∈ (Icc 1 K).filter (fun v => Squarefree v ∧ v.Coprime Δ ∧ Odd v),mainJacobiWeight q v) =
    ∑ w ∈ (Ioc K (K*Δ^2)).filter Odd,
      ((sigmaThreeCoefficient Δ K w - sigmaFourCoefficient Δ K w:ℤ):ℂ)*mainJacobiWeight q w := by
  have h₁ : K*Δ^1 ≤ K*Δ^2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hd.ne_zero) (by decide))
  have h₃ := collect_main_weight q ho h₁ (fun _ => True)
  simp only [true_and,pow_one] at h₃
  have h₄ := collect_main_weight (Δ:=Δ) (K:=K) (j:=2) q ho le_rfl (fun b => b.Coprime Δ)
  rw [main_kappa_divisor_sum q hd.ne_zero,main_totient_divisor_sum (Nat.pos_of_ne_zero hd.ne_zero) hc,h₃,h₄]
  rw [←sum_sub_distrib]
  let F (w : ℕ) := ((sigmaThreeCoefficient Δ K w - sigmaFourCoefficient Δ K w : ℤ):ℂ)*mainJacobiWeight q w
  change (∑ w ∈ (Icc 1 (K*Δ^2)).filter Odd,_) = ∑ w ∈ (Ioc K (K*Δ^2)).filter Odd,F w
  calc
    _ = ∑ w ∈ (Icc 1 (K*Δ^2)).filter Odd, F w := by
      apply sum_congr rfl
      intro w _
      simp only [F,Int.cast_sub,sub_mul,sigmaThreeCoefficient,sigmaFourCoefficient]
    _ = _ := by
      symm
      apply sum_subset
      · intro w hw
        obtain ⟨hw,hoe⟩ := mem_filter.mp hw
        obtain ⟨hl,hu⟩ := mem_Ioc.mp hw
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hu⟩,hoe⟩
      · intro w hw hn
        obtain ⟨hi,hoe⟩ := mem_filter.mp hw
        have hle : w≤K := by
          by_contra! h
          exact hn (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h,(mem_Icc.mp hi).2⟩,hoe⟩)
        simp [F,main_coefficients_eq_of_le hd hle]


/-- The coprime bilinear form at one row of the quadratic-symbol matrix. -/
def coprimeRow (cols : Finset ℕ) (a : ℕ → ℂ) (r : ℕ) : ℂ :=
  ∑ m ∈ cols,∑ n ∈ cols,if m.Coprime n then
    (a m*(jacobiSym (r:ℤ) m:ℂ))*conj (a n*(jacobiSym (r:ℤ) n:ℂ)) else 0

/-- The specialization of Heath–Brown's Lemma 10 needed in Section 7.
The large-sieve norm enters only through the same row and column box.
The cost for the coprimality restriction is one divisor weight. -/
theorem sum_norm_coprimeRow_le {H : ℕ} (rows cols : Finset ℕ) (a : ℕ → ℂ)
    (hc : ∀ n ∈ cols,0<n ∧ n≤H) {L : ℝ} (hL : 0≤L)
    (bound : ∀ b : ℕ → ℂ,energy rows cols (fun _ => 1) b ≤ L*∑ n ∈ cols,‖b n‖^2) :
    ∑ r ∈ rows,‖coprimeRow cols a r‖ ≤ L*∑ n ∈ cols,(n.divisors.card:ℝ)*‖a n‖^2 := by
  let D := Icc 1 H
  let f (d r : ℕ) := ‖∑ n ∈ cols.filter (d ∣ ·), a n*(jacobiSym (r:ℤ) n:ℂ)‖^2
  have hr (r : ℕ) : ‖coprimeRow cols a r‖ ≤ ∑ d ∈ D,f d r := by
    have h := gcdLayer_mobius (H:=H) (δ:=1) zero_lt_one {r} cols (fun _ => 1) a hc
    simp only [gcdLayer,energy,sum_singleton,Complex.ofReal_one,one_mul] at h
    change coprimeRow cols a r = _ at h
    rw [h]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro d _
    have hm : ‖(moebius d:ℂ)‖ ≤ 1 := by rw [Complex.norm_intCast]; exact_mod_cast (abs_moebius_le_one (n:=d))
    rw [norm_mul,Complex.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left (sq_nonneg _) hm
  have hd (d : ℕ) : ∑ r ∈ rows,f d r ≤ L*∑ n ∈ cols.filter (d ∣ ·),‖a n‖^2 := by
    have h := bound (fun n => if d∣n then a n else 0)
    simpa only [f,energy,one_mul,ite_mul,zero_mul,apply_ite norm,norm_zero,ite_pow,
      zero_pow (by decide : 2≠0),←sum_filter] using h
  calc
    _ ≤ ∑ r ∈ rows,∑ d ∈ D,f d r := sum_le_sum (fun r _ => hr r)
    _ = _ := sum_comm
    _ ≤ ∑ d ∈ D,L*∑ n ∈ cols.filter (d ∣ ·),‖a n‖^2 := sum_le_sum (fun d _ => hd d)
    _ ≤ _ := by
      rw [←mul_sum]
      apply mul_le_mul_of_nonneg_left _ hL
      simp only [sum_filter]
      rw [sum_comm]
      apply sum_le_sum
      intro n hn
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast card_le_card (show D.filter (·∣n) ⊆ n.divisors from
        fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,(hc n hn).1.ne'⟩)

/-- The sieve is applied to the shortened columns m=n/Δ, omitting those
sharing a prime with s. The totient densities are absorbed into the columns. -/
def mainBilinearCoefficients (a : ℕ → ℂ) (s m : ℕ) : ℂ :=
  if s.Coprime m then (m.totient:ℂ)/m*a m else 0

private theorem jacobi_mul_square_left {q : ℕ} (hq : q ≠ 0) (r s : ℕ) :
    (jacobiSym (r*s^2:ℕ) q :ℂ) = if s.Coprime q then (jacobiSym (r:ℤ) q:ℂ) else 0 := by
  let _ : NeZero q := ⟨hq⟩
  push_cast
  rw [jacobiSym.mul_left,Int.cast_mul]
  by_cases h : s.Coprime q
  · rw [ite_eq_left h,jacobiSym.sq_one' (by simpa only [Int.gcd_natCast_natCast] using h)]
    simp
  · have hz : jacobiSym ((s:ℤ)^2) q = 0 := by
      rw [jacobiSym.pow_left]
      have hh : jacobiSym (s:ℤ) q = 0 := jacobiSym.eq_zero_iff_not_coprime.mpr (by simpa using h)
      simp [hh]
    simp [h,hz]

private theorem norm_mainBilinearCoefficients_le (a : ℕ → ℂ) (s m : ℕ) :
    ‖mainBilinearCoefficients a s m‖ ≤ ‖a m‖ := by
  by_cases h : s.Coprime m
  · rw [mainBilinearCoefficients,ite_eq_left h,norm_mul,norm_div,Complex.norm_natCast,Complex.norm_natCast]
    by_cases hm : m=0
    · simp [hm]
    · exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (by positivity)).mpr (by exact_mod_cast Nat.totient_le m))
  · simp [mainBilinearCoefficients,h]

/-- The exact bilinear identity after writing w=r s² in M₃−M₄. The
numerators are still the original complex coefficient products. -/
theorem mainBilinearRow_eq (cols : Finset ℕ) (hc : ∀ m∈cols,0<m) (a : ℕ → ℂ) (r s : ℕ) :
    (∑ m ∈ cols, ∑ n ∈ cols, if m.Coprime n then
      a m*conj (a n)*(((m*n).totient:ℂ)/(m*n))*(jacobiSym (r*s^2:ℕ) (m*n):ℂ) else 0) =
      coprimeRow cols (mainBilinearCoefficients a s) r := by
  unfold coprimeRow
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  by_cases h : m.Coprime n
  · have hsym := jacobiSym.mul_right' (r:ℤ) (hc m hm).ne' (hc n hn).ne'
    rw [ite_eq_left h,ite_eq_left h,Nat.totient_mul h,jacobi_mul_square_left (mul_ne_zero (hc m hm).ne' (hc n hn).ne'),hsym,Int.cast_mul]
    simp only [Nat.coprime_mul_iff_right,mainBilinearCoefficients]
    split_ifs <;> simp_all
    ring
  · simp [h]


/-- The arithmetic Gram form at w before removing its square part. -/
def mainWeightedRow (cols : Finset ℕ) (a : ℕ → ℂ) (w : ℕ) : ℂ :=
  ∑ m ∈ cols, ∑ n ∈ cols, if m.Coprime n then
    a m*conj (a n)*(((m*n).totient:ℂ)/(m*n))*(jacobiSym (w:ℤ) (m*n):ℂ) else 0

/-- The Section 7 bound for the full γ-weighted remainder on a cumulative row
box T=KΔ². The previously estimated K^{-1/2} is retained; the three divisor
losses are kept separately so their ε exponents can be adjusted. -/
theorem main_weighted_tail_bound {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (Δ K H : ℕ), Squarefree Δ → 0<K →
      ∀ (cols : Finset ℕ) (a : ℕ → ℂ), (∀ m∈cols,0<m ∧ m≤H) →
      let T := K*Δ^2
      let rows := (Icc 1 T).filter (fun r => Odd r ∧ Squarefree r)
      ∀ L : ℝ, 0≤L →
        (∀ b : ℕ → ℂ, energy rows cols (fun _ => 1) b ≤ L*∑ n ∈ cols,‖b n‖^2) →
      (∑ w ∈ (Ioc K T).filter Odd,
        (|(sigmaThreeCoefficient Δ K w-sigmaFourCoefficient Δ K w : ℤ)|:ℝ) /
          Real.sqrt w * ‖mainWeightedRow cols a w‖) ≤
        C*(T:ℝ)^ε*(H:ℝ)^ε*(Δ.divisors.card:ℝ)/Real.sqrt K * L*∑ n ∈ cols,‖a n‖^2 := by
  obtain ⟨B,hB,hdiv⟩ := cardDivisors_le_rpow hε
  refine ⟨2*B^2,by positivity,?_⟩
  intro Δ K H hΔ hK cols a hc T rows L hL hbox
  let S := (Ioc K T).filter Odd
  let Y := 2*B*(T:ℝ)^ε/Real.sqrt K
  have hY : 0≤Y := by dsimp [Y]; positivity
  let γ (w : ℕ) := sigmaThreeCoefficient Δ K w-sigmaFourCoefficient Δ K w
  let g (s r : ℕ) := ‖coprimeRow cols (mainBilinearCoefficients a s) r‖
  have hwrow (w : ℕ) (hw : w∈S) :
      (|γ w|:ℝ)/Real.sqrt w * ‖mainWeightedRow cols a w‖ ≤
        Y * ∑ s ∈ Δ.divisors,∑ r ∈ rows,if r*s^2=w then g s r else 0 := by
    have hnon (s r : ℕ) : 0≤(if r*s^2=w then g s r else 0) := by split <;> simp [g]
    have hright := mul_nonneg hY (sum_nonneg (fun s (_:s∈Δ.divisors) => sum_nonneg (fun r (_:r∈rows) => hnon s r)))
    by_cases hz : γ w=0
    · simpa only [hz,abs_zero,Int.cast_zero,zero_div,zero_mul] using hright
    have hw' := mem_Ioc.mp (mem_filter.mp hw).1
    obtain ⟨r,s,hr,hs,he⟩ := main_coefficient_square_support hΔ hz
    have hsd : s∈Δ.divisors := Nat.mem_divisors.mpr ⟨hs,hΔ.ne_zero⟩
    have hrw : r∣w := he ▸ dvd_mul_right r (s^2)
    have hrr : r∈rows := mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hr.ne_zero,
      (Nat.le_of_dvd (hK.trans hw'.1) hrw).trans hw'.2⟩,
      (mem_filter.mp hw).2.of_dvd_nat hrw,hr⟩
    have hsingle := single_le_sum (fun r _ => hnon s r) hrr
    rw [ite_eq_left he.symm] at hsingle
    have houter := single_le_sum (fun s (_ : s∈Δ.divisors) => sum_nonneg (fun r (_:r∈rows) => hnon s r)) hsd
    have hnorm : ‖mainWeightedRow cols a w‖ = g s r := by
      rw [he]; exact congrArg norm (mainBilinearRow_eq cols (fun n hn => (hc n hn).1) a r s)
    rw [hnorm]
    have hnum : (|γ w|:ℝ) ≤ 2*(w.divisors.card:ℝ) := by exact_mod_cast main_coefficient_abs_bound Δ K w
    have hnum' : (|γ w|:ℝ) ≤ 2*B*(T:ℝ)^ε := by
      have h := (hdiv w).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hw'.2 : (w:ℝ)≤T) hε.le) hB.le)
      linarith only [h,hnum]
    have hfactor := div_le_div₀ (by positivity : 0≤2*B*(T:ℝ)^ε) hnum' (Real.sqrt_pos.mpr (by exact_mod_cast hK))
      (Real.sqrt_le_sqrt (by exact_mod_cast hw'.1.le : (K:ℝ) ≤ w))
    exact mul_le_mul hfactor (hsingle.trans houter) (norm_nonneg _) hY
  have hrow (s : ℕ) : ∑ r ∈ rows,g s r ≤ L*(B*(H:ℝ)^ε)*∑ n ∈ cols,‖a n‖^2 := by
    apply (sum_norm_coprimeRow_le rows cols _ hc hL hbox).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hL
    rw [mul_sum]
    apply sum_le_sum
    intro n hn
    have ha := norm_mainBilinearCoefficients_le a s n
    have hsize := (hdiv n).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast (hc n hn).2 : (n:ℝ)≤H) hε.le) hB.le)
    exact mul_le_mul hsize (pow_le_pow_left₀ (norm_nonneg _) ha 2) (sq_nonneg _) (by positivity)
  have hadd : (∑ w ∈ S, ∑ s ∈ Δ.divisors,∑ r ∈ rows,if r*s^2=w then g s r else 0) ≤
      ∑ s ∈ Δ.divisors,∑ r ∈ rows,g s r := by
    rw [sum_comm]
    apply sum_le_sum
    intro s _
    rw [sum_comm]
    apply sum_le_sum
    intro r _
    simp only [sum_ite_eq]
    split <;> simp [g]
  apply (sum_le_sum hwrow).trans
  rw [←mul_sum]
  apply (mul_le_mul_of_nonneg_left hadd hY).trans
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (fun s (_:s∈Δ.divisors) => hrow s)) hY).trans_eq
  rw [sum_const,nsmul_eq_mul]
  dsimp only [Y]
  ring

end
end AbcLFunctions.HeathBrown

