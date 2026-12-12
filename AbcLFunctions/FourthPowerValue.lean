import AbcLFunctions.IncompleteFourthMoment
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Transfer a real-axis logarithmic derivative estimate for the full fourth
power to the incomplete Euler product in Lemma 3.3. -/

namespace AbcLFunctions
open Complex Set Filter
open scoped Topology
noncomputable section

private theorem hasDerivAt_log_norm_real {G : ℂ → ℂ} {x : ℝ}
    (hd : DifferentiableAt ℂ G (x:ℂ)) (hn : G x ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.log ‖G t‖) (logDeriv G (x:ℂ)).re x := by
  have hslit : G x / G x ∈ slitPlane := by simp [hn]
  have h := (((hd.hasDerivAt.div_const (G x)).clog hslit).real_of_complex).add_const (Real.log ‖G x‖)
  simp only [div_self hn, div_one, log_re, norm_div] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [(hd.continuousAt.comp (continuous_ofReal.continuousAt (x := x))).eventually_ne hn]
    with y hy
  change G (y:ℂ) ≠ 0 at hy
  change Real.log ‖G (y:ℂ)‖ = Real.log (‖G (y:ℂ)‖ / ‖G (x:ℂ)‖) + Real.log ‖G (x:ℂ)‖
  rw [Real.log_div (norm_ne_zero_iff.mpr hy) (norm_ne_zero_iff.mpr hn)]; ring

/-- A one-sided logarithmic derivative bound propagates a norm estimate from
the right end of a real segment, without making a choice of logarithm on it. -/
theorem norm_le_right_of_logDeriv {G : ℂ → ℂ} {a b M : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, DifferentiableAt ℂ G (x:ℂ))
    (hn : ∀ x ∈ Icc a b, G x ≠ 0)
    (hlog : ∀ x ∈ Icc a b, -(logDeriv G (x:ℂ)).re ≤ M) :
    ‖G a‖ ≤ Real.exp (M*(b-a)) * ‖G b‖ := by
  have H (x : ℝ) (hx : x ∈ Icc a b) := hasDerivAt_log_norm_real (hd x hx) (hn x hx)
  have h := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv
    (f := fun t : ℝ => Real.log ‖G t‖) (C := -M)
    (fun x hx => (H x hx).continuousAt.continuousWithinAt)
    (fun x hx => (H x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(H x (interior_subset hx)).deriv]; linarith [hlog x (interior_subset hx)])
    a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab) hab
  have h' : Real.log ‖G a‖ ≤ M*(b-a) + Real.log ‖G b‖ := by linarith
  simpa only [Real.exp_add, Real.exp_log (norm_pos_iff.mpr (hn a (left_mem_Icc.mpr hab))),
    Real.exp_log (norm_pos_iff.mpr (hn b (right_mem_Icc.mpr hab)))] using Real.exp_le_exp.mpr h'

/-- The full degree-five product on the absolute-convergence half-plane is
bounded by zeta to the sixth power, by splitting the already verified Euler
product into two products of degree at most three. -/
private theorem fourth_norm_le_zeta {R : ℕ → List ℂ}
    (hd : ∀ p, p.Prime → (R p).length ≤ 5)
    (hn : ∀ p, p.Prime → ∀ a ∈ R p, ‖a‖ ≤ 1)
    {s v : ℂ} (hs : 1 < s.re)
    (hp : HasProd (fun p : Nat.Primes => symmetricSquareEulerFactor R p s) v) :
    ‖v‖ ≤ ‖riemannZeta (s.re:ℂ)‖ ^ 6 := by
  let A (p : ℕ) := (R p).take 3
  let B (p : ℕ) := (R p).drop 3
  have da (p : ℕ) (_ : p.Prime) : (A p).length ≤ 3 := by simp [A]
  have db (p : ℕ) (h : p.Prime) : (B p).length ≤ 3 := by
    simp only [B,List.length_drop]; have := hd p h; omega
  have na (p : ℕ) (h : p.Prime) (z : ℂ) (hz : z ∈ A p) := hn p h z (List.mem_of_mem_take hz)
  have nb (p : ℕ) (h : p.Prime) (z : ℂ) (hz : z ∈ B p) := hn p h z (List.mem_of_mem_drop hz)
  have pa := (multipliable_symmetricSquareEulerFactor A da na hs).hasProd
  have pb := (multipliable_symmetricSquareEulerFactor B db nb hs).hasProd
  have hsplit (p : Nat.Primes) : symmetricSquareEulerFactor A p s * symmetricSquareEulerFactor B p s =
      symmetricSquareEulerFactor R p s := by
    simp only [symmetricSquareEulerFactor,A,B,← List.prod_append,← List.map_append,List.take_append_drop]
  rw [← (hp.unique ((pa.mul pb).congr_fun fun p => (hsplit p).symm)).symm, norm_mul]
  exact (mul_le_mul (adjoint_norm_le_of_eulerProduct A da na hs pa)
    (adjoint_norm_le_of_eulerProduct B db nb hs pb) (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- Uniform right-half-plane majorant for the actual incomplete Euler product. -/
theorem TateLevelFrickeForms.incompleteFourthPower_norm_le_zeta (F : TateLevelFrickeForms)
    (E : RationalCurve) {s : ℂ} (hs : 1 < s.re) :
    ‖F.incompleteFourthPower E s‖ ≤ ‖riemannZeta (s.re : ℂ)‖ ^ 6 :=
  fourth_norm_le_zeta (fun p hp => (F.incompleteFourthPower_root_bounds E p hp).1)
    (fun p hp => (F.incompleteFourthPower_root_bounds E p hp).2) hs
    (F.incompleteFourthPower_hasProd E hs)

/-- At every real 1+h with h positive, the full fourth power is bounded by a fixed
power of log N if its negative logarithmic derivative is O(log N) on (1,2]. -/
theorem fourth_value_of_logDeriv {R : ℕ → List ℂ} {G : ℂ → ℂ} {N K : ℝ}
    (hN : 1 ≤ N) (hK : 0 ≤ K)
    (hd : ∀ p, p.Prime → (R p).length ≤ 5)
    (hn : ∀ p, p.Prime → ∀ a ∈ R p, ‖a‖ ≤ 1)
    (hp : ∀ s : ℂ, 1 < s.re → HasProd (fun p : Nat.Primes => symmetricSquareEulerFactor R p s) (G s))
    (hlog : ∀ x ∈ Ioc (1:ℝ) 2, -(logDeriv G (x:ℂ)).re ≤ K + 2*Real.log N)
    {h : ℝ} (hh : 0 < h) :
    ‖G ((1+h:ℝ):ℂ)‖ ≤ Real.exp (K+2) * (5+Real.log N)^6 := by
  let T := 4 + Real.log N
  let r := T⁻¹
  have ht : 4 ≤ T := by dsimp [T]; linarith [Real.log_nonneg hN]
  have ht₀ : 0 < T := by linarith
  have hr : 0 < r := inv_pos.mpr ht₀
  have hr₁ : r ≤ 1 := inv_le_one_of_one_le₀ (by linarith : 1 ≤ T)
  have H (t : ℝ) (hpos : 0 < t) (hle : r ≤ t) :
      ‖G ((1+t:ℝ):ℂ)‖ ≤ (5+Real.log N)^6 := by
    have hthin : 1 < (((1+t:ℝ):ℂ)).re := by simpa using hpos
    have he := fourth_norm_le_zeta hd hn hthin (hp _ hthin)
    have hi : t⁻¹ ≤ T := (inv_anti₀ hr hle).trans_eq (inv_inv T)
    have hi' : 1 + t⁻¹ ≤ 5+Real.log N := by dsimp [T] at hi; linarith
    exact he.trans (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_real_zeta_add_one_le hpos).trans hi') 6)
  have hex : 1 ≤ Real.exp (K+2) := Real.one_le_exp (by linarith)
  by_cases hle : r ≤ h
  · exact (H h hh hle).trans (le_mul_of_one_le_left (by positivity) hex)
  have hab : 1+h ≤ 1+r := by linarith [lt_of_not_ge hle]
  have hright (x : ℝ) (hx : x ∈ Icc (1+h) (1+r)) : 1 < (x:ℂ).re := by
    change 1 < x; linarith [hx.1]
  have ha := (fifthDegreeEulerProduct hd hn).2
  have hdiff (x : ℝ) (hx : x ∈ Icc (1+h) (1+r)) : DifferentiableAt ℂ G (x:ℂ) := by
    apply (ha (x:ℂ) (hright x hx)).differentiableAt.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt (continuous_const (y := (1:ℝ))) continuous_re).mem_nhds (hright x hx)] with z hz
    exact (hp z hz).tprod_eq.symm
  have hstep := norm_le_right_of_logDeriv hab hdiff
    (fun x hx => eulerProduct_ne_zero_of_bounded_degree R 5 hd hn (hright x hx) (hp _ (hright x hx)))
    (fun x hx => hlog x ⟨hright x hx, by linarith [hx.2]⟩)
  have hcoef : 0 ≤ K + 2*Real.log N := by linarith [Real.log_nonneg hN]
  have hscale : (K + 2*Real.log N) * r ≤ K+2 := by
    dsimp only [r]; rw [← div_eq_mul_inv, div_le_iff₀ ht₀]
    have hkt := le_mul_of_one_le_right hK (by linarith : 1 ≤ T)
    dsimp [T] at hkt ⊢
    linarith
  apply hstep.trans
  exact mul_le_mul (Real.exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_left (by linarith : 1+r-(1+h) ≤ r) hcoef).trans hscale))
    (H r hr le_rfl) (norm_nonneg _) (Real.exp_pos _).le

private theorem fourth_deletion_bound {R : ℕ → List ℂ}
    (hd : ∀ p, p.Prime → (R p).length ≤ 5)
    (hn : ∀ p, p.Prime → ∀ a ∈ R p, ‖a‖ ≤ 1)
    {p : ℕ} (hp : p.Prime) {z : ℂ} (hz : 1 < z.re) :
    ‖adjointEulerDeletion R p z‖ ≤ 32 := by
  have hu : ‖(p:ℂ)^(-z)‖ ≤ 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_le) (by linarith)
  have hb (a : ℂ) (ha : a ∈ R p) : ‖1-a*(p:ℂ)^(-z)‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_one,norm_mul]
    linarith [(mul_le_of_le_one_left (norm_nonneg ((p:ℂ)^(-z))) (hn p hp a ha)).trans hu]
  rw [show ‖adjointEulerDeletion R p z‖ =
    ((R p).map fun a => ‖1-a*(p:ℂ)^(-z)‖).prod by simp [adjointEulerDeletion]]
  calc
    _ ≤ ((R p).map fun _ => (2:ℝ)).prod :=
      List.prod_map_le_prod_map₀ _ _ (fun _ _ => norm_nonneg _) hb
    _ = 2^(R p).length := by simp
    _ ≤ 2^5 := pow_le_pow_right₀ (by norm_num) (hd p hp)
    _ = 32 := by norm_num

namespace TateLevelFrickeForms

/-- Data on the open right half-plane only. The good local products must
agree with the actual elliptic Satake parameters. The constant K is shared
by every curve to which the family theorem is applied. -/
def FourthPowerLogDerivative (F : TateLevelFrickeForms) (E : RationalCurve) (K : ℝ) : Prop :=
  ∃ (R : ℕ → List ℂ) (G : ℂ → ℂ),
    (∀ p, p.Prime → (R p).length ≤ 5) ∧
    (∀ p, p.Prime → ∀ a ∈ R p, ‖a‖ ≤ 1) ∧
    (∀ p : Nat.Primes, (p:ℕ).Coprime (2*curveAlgorithmicConductor E) → ∀ z : ℂ,
      symmetricSquareEulerFactor R p z = symmetricSquareEulerFactor
        (actualFourthPowerRoots F.bsdInvariants E (fun _ => [])) p z) ∧
    (∀ s : ℂ, 1 < s.re → HasProd (fun p : Nat.Primes => symmetricSquareEulerFactor R p s) (G s)) ∧
    ∀ x ∈ Ioc (1:ℝ) 2, -(logDeriv G (x:ℂ)).re ≤ K + 2*Real.log (curveAlgorithmicConductor E)

/-- Deleting the primes over 2N in the fourth power costs at most
32 for each distinct prime divisor of 2N. -/
theorem incompleteFourthPower_bound_of_logDeriv (F : TateLevelFrickeForms)
    (E : RationalCurve) {K : ℝ} (hK : 0 ≤ K) (hfour : F.FourthPowerLogDerivative E K)
    {h : ℝ} (hh : 0 < h) :
    ‖F.incompleteFourthPower E ((1+h:ℝ):ℂ)‖ ≤
      Real.exp (K+2)*(5+Real.log (curveAlgorithmicConductor E))^6 *
        32^(2*curveAlgorithmicConductor E).primeFactors.card := by
  obtain ⟨R,G,hd,hn,hmatch,hprod,hlog⟩ := hfour
  let N := curveAlgorithmicConductor E
  let z : ℂ := ((1+h:ℝ):ℂ)
  have hz : 1 < z.re := by change 1 < 1+h; linarith
  have hN : 0 < N := Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero E)
  have he := adjoint_delete_finite_eulerFactors R hn hN hz (hprod z hz)
  have eq : G z * (∏ p ∈ (2*N).primeFactors, adjointEulerDeletion R p z) =
      F.incompleteFourthPower E z := by
    apply he.trans
    apply tprod_congr
    intro p
    by_cases hc : (p:ℕ).Coprime (2*N)
    · simpa only [ite_eq_left hc] using hmatch p hc z
    · rw [ite_eq_right hc]
      have hc' : ¬(p:ℕ).Coprime (2*F.bsdInvariants.conductor E) := hc
      simp [symmetricSquareEulerFactor,actualFourthPowerRoots,hc']
  rw [← eq,norm_mul,norm_prod]
  apply mul_le_mul (fourth_value_of_logDeriv (Nat.one_le_cast.mpr hN) hK hd hn hprod hlog hh) _
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  simpa only [Finset.prod_const] using Finset.prod_le_prod₀
    (s := (2*N).primeFactors) (fun p _ => norm_nonneg (adjointEulerDeletion R p z))
    (fun p hp => fourth_deletion_bound hd hn (Nat.prime_of_mem_primeFactors hp) hz)

/-- On any family carrying this uniform full fourth-power explicit formula
bound, the actual central residue satisfies all exponents of Lemma 3.3. -/
theorem residue_lower_of_fourth_logDeriv (F : TateLevelFrickeForms) (S : Set RationalCurve)
    {K : ℝ} (hK : 0 ≤ K) (hf : ∀ E ∈ S, F.FourthPowerLogDerivative E K)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ E ∈ S,
      c*(curveAlgorithmicConductor E:ℝ)^(-δ) ≤ F.incompleteAdjointResidue E := by
  apply F.residue_lower_of_incompleteFourth_at_one_add S _ hδ
  intro η hη
  let e := η/24
  let b := η/4
  have he : 0 < e := by dsimp [e]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨c,hc,H⟩ := primeFactorProduct_lower (b := 32) hb (by norm_num)
  refine ⟨Real.exp (K+2)*(5+e⁻¹)^6*(c⁻¹*2^b), by positivity, fun E hE => ?_⟩
  let n := curveAlgorithmicConductor E
  let N : ℝ := n
  have hn : 0 < n := Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero E)
  have hN : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hm : 0 < 2*n := Nat.mul_pos (by decide) hn
  have hM : (0:ℝ) < 2*n := by positivity
  have hS := H (2*n) hm _ (fun _ h => h) (fun _ => (32:ℝ)⁻¹) (by simp)
  rw [Finset.prod_const,Nat.cast_mul,Nat.cast_ofNat] at hS
  have hbad := inv_anti₀ (mul_pos hc (Real.rpow_pos_of_pos hM _)) hS
  rw [inv_pow,inv_inv,mul_inv_rev,Real.rpow_neg hM.le,inv_inv,
    Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)] at hbad
  have hu : 1 ≤ N^e := Real.one_le_rpow hN he.le
  have hl := Real.log_le_rpow_div hN₀.le he
  rw [div_eq_inv_mul] at hl
  have hl' : 5+Real.log N ≤ (5+e⁻¹)*N^e := by nlinarith only [hu,hl]
  have hpow : (5+Real.log N)^6 ≤ (5+e⁻¹)^6*N^b := by
    have hw := pow_le_pow_left₀ (by linarith [Real.log_nonneg hN] : 0 ≤ 5+Real.log N) hl' 6
    rw [mul_pow, ← Real.rpow_mul_natCast hN₀.le,show e*(6:ℕ)=b by dsimp [e,b]; ring] at hw
    exact hw
  have hz := F.incompleteFourthPower_bound_of_logDeriv E hK (hf E hE) (Real.rpow_pos_of_pos hN₀ (-η))
  apply hz.trans
  calc
    _ ≤ Real.exp (K+2)*((5+e⁻¹)^6*N^b)*(2^b*N^b*c⁻¹) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le) hbad (by positivity) (by positivity)
    _ = _ := by
      change _ = _ * N^(η/2)
      rw [show η/2 = b+b by dsimp [b]; ring, Real.rpow_add hN₀]; ring

end TateLevelFrickeForms
end
end AbcLFunctions
