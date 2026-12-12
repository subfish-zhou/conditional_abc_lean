import AbcLFunctions.WatkinsRamifiedInterval
import AbcLFunctions.ActualAdjointGrowth
import AbcLFunctions.WatkinsZeroFree

namespace AbcLFunctions
open Complex Set
noncomputable section

/-- The auxiliary completion depends on the conductors only through the
product Q³Q₄. This calculation permits a larger analytic scale X in
Watkins's zero test without changing either L-function. -/
private def WatkinsCompletionData.atScale {Q : ℝ} {L : ℂ → ℂ}
    (H : WatkinsCompletionData Q L) (X : ℝ) (hQ : 0<Q) (hX : Q ≤ X) : WatkinsCompletionData X L := by
  let c := (Q/X)^3*H.conductor
  have hX' := hQ.trans_le hX
  have hc : 0<c := by dsimp only [c]; exact mul_pos (pow_pos (div_pos hQ hX') _) H.conductor_pos
  have he : watkinsConductorLog X c = watkinsConductorLog Q H.conductor := by
    rw [watkinsConductorLog,watkinsConductorLog,show c = _ from rfl,Real.log_mul (pow_pos (div_pos hQ hX') 3).ne' H.conductor_pos.ne',
      Real.log_pow,Real.log_div hQ.ne' hX'.ne']
    push_cast
    ring
  refine ⟨c,hc,?_,H.fourth,H.analytic_fourth,H.completed,H.entire,?_,H.reflection,H.nonzero_right,H.growth⟩
  · have hle : (Q/X)^3 ≤ 1 := pow_le_one₀ (div_nonneg hQ.le hX'.le) ((div_le_one hX').mpr hX)
    exact (mul_le_of_le_one_left H.conductor_pos.le hle).trans (H.conductor_le.trans (pow_le_pow_left₀ hQ.le hX 2))
  · intro z hz hz'
    simpa only [watkinsCompletionFactor,he] using H.completion_eq z hz hz'

/-- Uniform in the attached L-functions, the zero-free window can use a larger
height X provided the omitted modulus is at most KX and Q ≤ X. -/
theorem watkins_interval_at_scale (K : ℝ) (hK : 0<K) :
    ∃ B : ℝ, ∀ {X Q V : ℝ}, B ≤ X → 0<Q → Q≤X → ∀ (D : AdjointLData Q V)
      (H : WatkinsCompletionData Q D.L) (m : ℕ), m ≠ 0 → (m:ℝ) ≤ K*X →
      ∀ R : ℕ → List ℂ, (∀ p, p.Prime → (R p).length ≤ 5) →
      (∀ p, p.Prime → ∀ r ∈ R p, ‖r‖ ≤ 1) →
      (∀ x : ℝ, 1<x → HasProd (fun p : Nat.Primes => symmetricSquareEulerFactor R p (x:ℂ)) (H.fourth (x:ℂ))) →
      (∀ p, p.Prime → p ∉ m.primeFactors → ∀ k : ℕ, 0 ≤ ((watkinsAuxiliaryRoots (D.root p) (R p)).map fun r => r^k).sum.re) →
      ∀ β ∈ Ico (watkinsPoint X) 1, D.L (β:ℂ) ≠ 0 := by
  obtain ⟨B,hB⟩ := good_prime_traces_eventual_logDeriv_bound 16 K (1/100) hK (by norm_num)
  refine ⟨max B 142,fun hX hQ hscale D H m hm hmod R hd hn he ht β hb => ?_⟩
  have h142 := (le_max_right B 142).trans hX
  apply (H.atScale _ hQ hscale).nonzero_on_interval_of_euler_loss D.entire h142 _ hb
  rw [div_eq_inv_mul,← one_div (100:ℝ)]
  apply hB _ ((le_max_left B 142).trans hX) m hm hmod (fun p => watkinsAuxiliaryRoots (D.root p) (R p))
    _ _ ht (watkinsAuxiliaryProduct D.L H.fourth) _ _ (watkinsSigma_bounds h142).1
  · intro p hp r hr
    simp only [watkinsAuxiliaryRoots,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with ((((h|h)|h)|h)|h)|h
    · simp [h]
    · simp [h]
    · exact D.local_root_norm p hp r h
    · exact D.local_root_norm p hp r h
    · exact D.local_root_norm p hp r h
    · exact hn p hp r h
  · intro p hp
    have h := D.local_degree p (Nat.prime_of_mem_primeFactors hp)
    have h' := hd p (Nat.prime_of_mem_primeFactors hp)
    simp only [watkinsAuxiliaryRoots,List.length_append,List.length_cons,List.length_nil]
    omega
  · intro x hx
    have hz := riemannZeta_eulerProduct_hasProd (s := (x:ℂ)) hx
    have h₂ := D.eulerProduct (x:ℂ) hx
    convert ((((hz.mul hz).mul h₂).mul h₂).mul h₂).mul (he x hx) using 1
    · funext p
      simp [symmetricSquareEulerFactor,watkinsAuxiliaryRoots,mul_assoc]
    · change riemannZeta (x:ℂ)^2 * D.L (x:ℂ)^3 * H.fourth (x:ℂ) = _
      ring

/-- The uniform smoothing inequality allows the same enlarged scale as the
zero-free window. Growth constants away from the critical line may depend on
the individual L-function. -/
theorem adjoint_log_lower_at_scale :
    ∃ c : ℝ, 0<c ∧ ∀ {X Q v : ℝ}, 142≤X → 1≤Q → Q≤X → 0<v →
      ∀ D : AdjointLData Q v, (∀ x ∈ Ico (watkinsPoint X) 1, D.L (x:ℂ) ≠ 0) →
      (∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ z : ℂ, z.re ∈ Icc (1/2:ℝ) 5 → 1 ≤ |z.im| →
        ‖D.L z‖ ≤ C*(1+|z.im|)^k) → c / Real.log X ≤ v := by
  obtain ⟨C,hC,k,hcritical⟩ := zeta_mul_adjoint_criticalLine_polynomial_of_functionalEquation
  obtain ⟨c,hc,hlower⟩ := watkins_lower_of_polynomial_critical (k := k) (κ := 1) hC zero_le_one
  refine ⟨c,hc,fun hX hQ hscale hv D hzero hD => ?_⟩
  let F := fun s : ℂ => riemannZeta s * D.L s
  let J := fun s : ℂ => riemannZeta₁ s * D.L s
  let a := zetaSymmetricSquareCoefficient D.root
  have hJ : Differentiable ℂ J := differentiable_riemannZeta₁.mul D.entire
  have hreg (s : ℂ) (hs : s ≠ 1) : J s = (s-1)*F s := by
    dsimp only [J,F]
    rw [riemannZeta_eq_inv_sub_mul hs]
    field_simp [sub_ne_zero.mpr hs]
  apply hlower (B := 5) hX hv (by norm_num) a (zetaSymmetricSquareCoefficient_nonneg D.root D.local_root_cases)
    (zetaSymmetricSquareCoefficient_one D.root) F J (fun s _ => hJ.analyticAt s)
    (by simp [J,D.centralValue]) (fun s _ hs => hreg s hs)
    ((summable_nat_add_iff 1).mpr (summable_zetaSymmetricSquareCoefficient D.root D.local_degree D.local_root_norm le_rfl))
    (fun t => zeta_mul_symmetricSquare_eq_series D.root D.local_degree D.local_root_norm D.real_local_coefficient
      (s := ⟨5,t⟩) le_rfl (D.eulerProduct _ (by norm_num)))
  · obtain ⟨T,hT,n,h⟩ := hD
    obtain ⟨Z,hZ,hζ⟩ := norm_riemannZeta₁_le_right_halfplane (δ := 1/2) (by norm_num)
    refine ⟨49*Z*(T*2^n),by positivity,2+n,fun s hs ht => ?_⟩
    have hne : s ≠ 1 := fun he => by norm_num [he] at ht
    have hsize : 1+‖s‖ ≤ 7*|s.im| := by
      have hr : |s.re| ≤ 5 := abs_le.mpr ⟨by linarith [hs.1],hs.2⟩
      linarith [norm_le_abs_re_add_abs_im s]
    have hz : ‖riemannZeta s‖ ≤ Z * (7*|s.im|)^2 := by
      rw [riemannZeta_eq_inv_sub_mul hne,norm_mul,norm_inv]
      apply (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (ht.trans (by simpa using abs_im_le_norm (s-1))))).trans
      exact (hζ s hs.1).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsize 2) hZ)
    have hl : ‖D.L s‖ ≤ T*(2*|s.im|)^n :=
      (h s hs ht).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hT)
    change ‖riemannZeta s * D.L s‖ ≤ _
    rw [norm_mul]
    exact (mul_le_mul hz hl (norm_nonneg _) (by positivity)).trans_eq (by rw [mul_pow,mul_pow,pow_add]; ring)
  · intro x hx he
    exact (mul_ne_zero (riemannZeta_ne_zero_on_watkins_interval hX hx) (hzero _ hx))
      (Complex.ext he (D.real_zeta_mul x hx.2.ne))
  · intro t
    have hr (z : ℂ) (hz : z.re = 3/2) : ‖D.L z‖ ≤ ‖riemannZeta (3/2:ℂ)‖^3 := by
      have hp : 1 < z.re := by linarith
      exact (adjoint_norm_le_of_eulerProduct D.root D.local_degree D.local_root_norm hp (D.eulerProduct z hp)).trans_eq
        (by rw [hz]; norm_num)
    have he := hcritical hQ D.L D.entire D.functionalEquation hr (D.strip_exponential (3/2)) t
    rw [Real.rpow_one]
    exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale hC) (by positivity))

end
end AbcLFunctions

