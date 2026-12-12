import AbcLFunctions.IncompleteAdjointAtOne
import AbcLFunctions.WatkinsActualFourthRoots

/-! A right-of-one criterion for the residue in Lemma 3.3. All Euler factors at
primes dividing twice the elliptic conductor are removed from both symmetric powers. -/

namespace AbcLFunctions.TateLevelFrickeForms
open Complex Set
open scoped ComplexConjugate
noncomputable section

private abbrev fourthRoots (F : TateLevelFrickeForms) (E : RationalCurve) :=
  actualFourthPowerRoots F.bsdInvariants E (fun _ => [])

/-- The Euler product for the incomplete unitary fourth power in its
half-plane of absolute convergence. -/
def incompleteFourthPower (F : TateLevelFrickeForms) (E : RationalCurve) (s : ℂ) : ℂ :=
  ∏' p : Nat.Primes, symmetricSquareEulerFactor (fourthRoots F E) p s

set_option maxHeartbeats 600000 in
private theorem fourth_rows (F : TateLevelFrickeForms) (E : RationalCurve)
    (p : ℕ) (hp : p.Prime) :
    let R := actualAdjointRoots (I := F.bsdInvariants) E (fun _ => [])
    let U := fourthRoots F E
    (U p).length ≤ 5 ∧ (∀ a ∈ U p, ‖a‖ ≤ 1) ∧
      ∀ n : ℕ, 0 ≤ ((watkinsAuxiliaryRoots (R p) (U p)).map fun r => r^n).sum.re := by
  let P := F.bsdInvariants.dirichletInputs
  by_cases hc : p.Coprime (2*F.bsdInvariants.conductor E)
  · let α := P.alpha E p
    let β := P.beta E p
    have hab : α*β = 1 := P.satake_product E p hp hc
    have ha : ‖α‖ = 1 := (P.satake_norm E p hp hc).1
    have hα₀ : α ≠ 0 := fun h => by simp [h] at hab
    have he : conj α = β := mul_left_cancel₀ hα₀
      ((show α*conj α=1 by rw [Complex.mul_conj',ha]; norm_num).trans hab.symm)
    simp only [fourthRoots,actualFourthPowerRoots,actualAdjointRoots,ite_eq_left hc]
    change [1,α^2,β^2,(α^2)^2,(β^2)^2].length ≤ 5 ∧
      (∀ a ∈ [1,α^2,β^2,(α^2)^2,(β^2)^2], ‖a‖ ≤ 1) ∧
      ∀ n : ℕ, 0 ≤ ((watkinsAuxiliaryRoots [1,α^2,β^2] [1,α^2,β^2,(α^2)^2,(β^2)^2]).map
        fun r => r^n).sum.re
    refine ⟨by simp,?_,fun n => ?_⟩
    · have hb : ‖β‖ = 1 := (P.satake_norm E p hp hc).2
      intro a h
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [norm_pow,ha,hb]
    · have he₂ : conj (α^2) = β^2 := by rw [map_pow,he]
      rw [← he₂]
      exact watkinsAuxiliaryRoots_good (α^2) (by rw [norm_pow,ha,one_pow]) n
  · simp [fourthRoots,actualAdjointRoots,actualFourthPowerRoots,hc,watkinsAuxiliaryRoots]

theorem incompleteFourthPower_hasProd (F : TateLevelFrickeForms) (E : RationalCurve)
    {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => symmetricSquareEulerFactor
      (actualFourthPowerRoots F.bsdInvariants E (fun _ => [])) p s) (F.incompleteFourthPower E s) :=
  ((fifthDegreeEulerProduct (fun p hp => (fourth_rows F E p hp).1)
    (fun p hp => (fourth_rows F E p hp).2.1)).1 s hs).hasProd

theorem incompleteFourthPower_root_bounds (F : TateLevelFrickeForms) (E : RationalCurve)
    (p : ℕ) (hp : p.Prime) :
    let R := actualFourthPowerRoots F.bsdInvariants E (fun _ => [])
    (R p).length ≤ 5 ∧ ∀ a ∈ R p, ‖a‖ ≤ 1 :=
  ⟨(fourth_rows F E p hp).1, (fourth_rows F E p hp).2.1⟩

/-- The real auxiliary product has norm at least one, also when its symmetric
powers have nontrivial behaviour at the boundary of convergence. -/
theorem one_le_incomplete_fourth_product (F : TateLevelFrickeForms) (E : RationalCurve)
    {x : ℝ} (hx : 1 < x) :
    1 ≤ ‖riemannZeta (x:ℂ)‖^2 * ‖F.incompleteAdjoint E (x:ℂ)‖^3 * ‖F.incompleteFourthPower E (x:ℂ)‖ := by
  let R := actualAdjointRoots (I := F.bsdInvariants) E (fun _ => [])
  let U := fourthRoots F E
  let V := fun p => watkinsAuxiliaryRoots (R p) (U p)
  let ram : AdjointRamifiedFactors F.bsdInvariants E := ⟨fun _ => [],fun _ _ _ => Or.inl rfl⟩
  have hp (p : Nat.Primes) : 1 ≤ ‖symmetricSquareEulerFactor V p (x:ℂ)‖ := by
    apply one_le_eulerFactor_norm_of_prime_traces V p _ (fourth_rows F E p p.property).2.2 hx
    intro a ha
    simp only [V,watkinsAuxiliaryRoots,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with ((((h|h)|h)|h)|h)|h
    · simp [h]
    · simp [h]
    · exact ram.root_norm p p.property a h
    · exact ram.root_norm p p.property a h
    · exact ram.root_norm p p.property a h
    · exact (fourth_rows F E p p.property).2.1 a h
  have hζ := riemannZeta_eulerProduct_hasProd (s := (x:ℂ)) hx
  have h₂ := F.incompleteAdjoint_hasProd E (s := (x:ℂ)) hx
  have h₄ := F.incompleteFourthPower_hasProd E (s := (x:ℂ)) hx
  have hprod : HasProd (fun p : Nat.Primes => symmetricSquareEulerFactor V p (x:ℂ))
      (riemannZeta (x:ℂ)^2 * F.incompleteAdjoint E (x:ℂ)^3 * F.incompleteFourthPower E (x:ℂ)) := by
    convert ((((hζ.mul hζ).mul h₂).mul h₂).mul h₂).mul h₄ using 1
    · funext p
      simp [symmetricSquareEulerFactor,V,U,R,fourthRoots,watkinsAuxiliaryRoots,mul_assoc]
    · ring
  have h : 1 ≤ ‖riemannZeta (x:ℂ)^2 * F.incompleteAdjoint E (x:ℂ)^3 * F.incompleteFourthPower E (x:ℂ)‖ :=
    ge_of_tendsto hprod.norm (.of_forall fun S => Finset.one_le_prod₀ fun p _ => hp p)
  simpa only [norm_mul,norm_pow] using h

/-- At a single positive displacement h the actual fourth power controls how
small the value of the adjoint at one can be. -/
theorem incompleteAdjoint_lower_from_fourth_at_point (F : TateLevelFrickeForms) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (E : RationalCurve) {h : ℝ},
      let T := 4+Real.log (curveAlgorithmicConductor E)
      0 < h → h ≤ (2*T)⁻¹ →
      32*(C*T^4)^3*h*‖F.incompleteFourthPower E ((1+h:ℝ):ℂ)‖ < 1 →
      C*T^4*h ≤ (F.incompleteAdjoint E 1).re := by
  obtain ⟨A,hA,hvar⟩ := F.incompleteAdjoint_one_variation
  let C := 1+A
  refine ⟨C,by dsimp [C]; linarith,fun E h hh hr H => ?_⟩
  let T := 4+Real.log (curveAlgorithmicConductor E)
  let s : ℂ := ((1+h:ℝ):ℂ)
  have hN : (1:ℝ) ≤ curveAlgorithmicConductor E :=
    Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (curveAlgorithmicConductor_ne_zero E))
  have hT : 4 ≤ T := by dsimp [T]; linarith [Real.log_nonneg hN]
  have hT₀ : 0 < T := by linarith
  have hh₁ : h ≤ 1 := hr.trans (inv_le_one_of_one_le₀ (by change 1 ≤ 2*T; linarith))
  have hsn : ‖s-1‖ = h := by simp [s,Complex.norm_real,abs_of_pos hh]
  have hval : ‖F.incompleteAdjoint E 1‖ = (F.incompleteAdjoint E 1).re := by
    have he : F.incompleteAdjoint E 1 = ((F.incompleteAdjoint E 1).re:ℂ) :=
      Complex.ext rfl (F.incompleteAdjoint_real_at_one E)
    nth_rw 1 [he]
    exact Complex.norm_of_nonneg (F.incompleteAdjoint_nonneg_at_one E)
  by_contra! hsmall
  have hc : A ≤ C := by dsimp [C]; linarith
  have hstep := hvar E s (hsn.le.trans hr)
  rw [hsn] at hstep
  have hup : ‖F.incompleteAdjoint E s‖ ≤ 2*(C*T^4)*h := by
    have htriangle := norm_le_norm_add_norm_sub' (F.incompleteAdjoint E s) (F.incompleteAdjoint E 1)
    rw [hval] at htriangle
    change (F.incompleteAdjoint E 1).re < C*T^4*h at hsmall
    have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (pow_nonneg hT₀.le 4)) hh.le
    linarith
  have hζ : ‖riemannZeta s‖ ≤ 2/h := (norm_real_zeta_add_one_le hh).trans (by
    rw [le_div_iff₀ hh,add_mul,one_mul,inv_mul_cancel₀ hh.ne']; linarith)
  have H₁ := F.one_le_incomplete_fourth_product E (x := 1+h) (by linarith)
  have H₂ : ‖riemannZeta s‖^2 * ‖F.incompleteAdjoint E s‖^3 * ‖F.incompleteFourthPower E s‖ ≤
      (2/h)^2*(2*(C*T^4)*h)^3*‖F.incompleteFourthPower E s‖ := by gcongr
  have hid : (2/h)^2*(2*(C*T^4)*h)^3 = 32*(C*T^4)^3*h := by field_simp; ring
  rw [hid] at H₂
  exact H.not_ge (H₁.trans H₂)

private theorem log_conductor_power {a : ℝ} (ha : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℝ, 1 ≤ N → (4+Real.log N)^12 ≤ B*N^a := by
  let e := a/12
  have he : 0 < e := by dsimp [e]; positivity
  refine ⟨(4+e⁻¹)^12,by positivity,fun N hN => ?_⟩
  have hP := Real.one_le_rpow hN he.le
  have h := Real.log_le_rpow_div (zero_le_one.trans hN) he
  have hbase : 4+Real.log N ≤ (4+e⁻¹)*N^e := by
    rw [div_eq_inv_mul] at h
    nlinarith only [h,hP]
  calc
    _ ≤ ((4+e⁻¹)*N^e)^12 := pow_le_pow_left₀ (by linarith [Real.log_nonneg hN]) hbase _
    _ = _ := by rw [mul_pow,← Real.rpow_mul_natCast (zero_le_one.trans hN)]; norm_num [e]

/-- Only one positive real evaluation of the incomplete fourth power per
curve and exponent is needed. A bound by N^(η/2) at 1+N^(-η) leaves room for
the polylogarithmic variation of the adjoint. The family is explicit because
the fourth power can have a pole for CM curves. -/
theorem residue_lower_of_incompleteFourth_at_one_add (F : TateLevelFrickeForms) (S : Set RationalCurve)
    (hfourth : ∀ η : ℝ, 0 < η → ∃ D : ℝ, 0 < D ∧ ∀ E ∈ S,
      let N : ℝ := curveAlgorithmicConductor E
      ‖F.incompleteFourthPower E ((1+N^(-η):ℝ):ℂ)‖ ≤ D*N^(η/2))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ E ∈ S,
      c*(curveAlgorithmicConductor E:ℝ)^(-δ) ≤ F.incompleteAdjointResidue E := by
  let η := δ/2
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨C,hC,H⟩ := F.incompleteAdjoint_lower_from_fourth_at_point
  obtain ⟨D,hD,h₄⟩ := hfourth η hη
  obtain ⟨B,hB,hlog⟩ := log_conductor_power (a := η/4) (by positivity)
  have hlim := (tendsto_rpow_atTop (show 0 < η/4 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨n₀,hn₀⟩ := Filter.eventually_atTop.mp (hlim.eventually_gt_atTop (2*B+32*C^3*B*D))
  obtain ⟨c₀,hc₀,hsmall⟩ := F.residue_lower_bounded_by_sturm n₀
  obtain ⟨c₁,hc₁,hdel⟩ := primeFactorProduct_lower (b := 2) hη (by norm_num)
  let c := min c₀ (c₁*(2:ℝ)^(-η))
  have hc : 0 < c := lt_min hc₀ (by positivity)
  refine ⟨c,hc,fun E hES => ?_⟩
  let n := curveAlgorithmicConductor E
  let N : ℝ := n
  have hn : 0 < n := Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero E)
  have hN : 1 ≤ N := Nat.one_le_cast.mpr hn
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  by_cases hcut : n ≤ n₀
  · exact (mul_le_of_le_one_right hc.le (Real.rpow_le_one_of_one_le_of_nonpos hN (by linarith : -δ ≤ 0))).trans
      ((min_le_left _ _).trans (hsmall E hcut))
  let T := 4+Real.log N
  let P := N^(η/4)
  have hP : 1 ≤ P := Real.one_le_rpow hN (by positivity)
  have hP₀ : 0 < P := zero_lt_one.trans_le hP
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hT : 1 ≤ T := by dsimp [T]; linarith [Real.log_nonneg hN]
  have hp₀ : 2*B+32*C^3*B*D < P := hn₀ n (Nat.le_of_not_ge hcut)
  have hBL : T^12 ≤ B*P := hlog N hN
  have he₄ : P^4 = N^η := by rw [← Real.rpow_mul_natCast hN₀.le]; congr 1; ring
  have he₂ : P^2 = N^(η/2) := by rw [← Real.rpow_mul_natCast hN₀.le]; congr 1; ring
  let h := N^(-η)
  have hh : 0 < h := Real.rpow_pos_of_pos hN₀ _
  have hrepr : h = (P^4)⁻¹ := by rw [he₄]; exact Real.rpow_neg hN₀.le η
  have hr : h ≤ (2*T)⁻¹ := by
    rw [hrepr]
    apply inv_anti₀ (by positivity)
    have hTpow : T ≤ T^12 := by simpa only [pow_one] using pow_le_pow_right₀ hT (show 1 ≤ 12 by decide)
    have hBP : 2*B ≤ P := by linarith [show 0 ≤ 32*C^3*B*D by positivity]
    calc
      2*T ≤ 2*(B*P) := by linarith
      _ ≤ P^2 := by nlinarith only [mul_le_mul_of_nonneg_right hBP hP₀.le]
      _ ≤ _ := pow_le_pow_right₀ hP (by decide : 2 ≤ 4)
  have hsmall₄ : 32*(C*T^4)^3*h*‖F.incompleteFourthPower E ((1+h:ℝ):ℂ)‖ < 1 := by
    have hv : ‖F.incompleteFourthPower E ((1+h:ℝ):ℂ)‖ ≤ D*P^2 :=
      (h₄ E hES).trans_eq (by rw [he₂])
    calc
      _ ≤ 32*(C*T^4)^3*h*(D*P^2) := by gcongr
      _ = 32*C^3*D*T^12/(P^2) := by rw [hrepr]; field_simp
      _ ≤ 32*C^3*D*(B*P)/(P^2) := by gcongr
      _ < 1 := by
        rw [div_lt_one (sq_pos_of_pos hP₀)]
        nlinarith only [mul_lt_mul_of_pos_right
          (show 32*C^3*B*D < P by linarith) hP₀]
  have hval : h ≤ (F.incompleteAdjoint E 1).re :=
    (le_mul_of_one_le_left hh.le (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hT))).trans
      (H E hh hr hsmall₄)
  have hd := hdel (2*n) (Nat.mul_pos (by decide) hn) (2*n).primeFactors (fun _ h => h)
    (fun p => 1-(p:ℝ)⁻¹) (fun p hp => by
      have h₂ : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      linarith [inv_anti₀ (by norm_num : (0:ℝ)<2) h₂])
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)] at hd
  have hresult := mul_le_mul hval hd (by positivity) (F.incompleteAdjoint_nonneg_at_one E)
  change c*N^(-δ) ≤ (F.incompleteAdjoint E 1).re * ∏ p ∈ (2*n).primeFactors, (1-(p:ℝ)⁻¹)
  apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hN₀.le (-δ))).trans
  apply le_trans (le_of_eq _) hresult
  rw [show -δ = -η + -η by dsimp [η]; ring,Real.rpow_add hN₀]
  change _ = N^(-η)*(c₁*((2:ℝ)^(-η)*N^(-η)))
  ring

end
end AbcLFunctions.TateLevelFrickeForms
