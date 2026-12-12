import AbcLFunctions.FrickeTwistForm
import AbcLFunctions.FrickeTwistFormOrder
import AbcLFunctions.FrickeWeightTwoSign

/-! The coprime quadratic twist formula for the Fricke root number of the
attached curve, by comparison of the orders of the full L-functions at one. -/
namespace AbcLFunctions
open UpperHalfPlane DirichletSide
noncomputable section

theorem TateLevelFrickeForms.coprimeNormalizedFrickeTwist (F : TateLevelFrickeForms) :
    CoprimeNormalizedFrickeTwist F := by
  intro E D hD hsq hcop
  let N := curveAlgorithmicConductor E
  let q := D.natAbs
  let χ := squarefreeJacobiChar q
  let W := twistAt E D
  let : NeZero N := ⟨curveAlgorithmicConductor_ne_zero E⟩
  let : NeZero q := ⟨hsq.ne_zero⟩
  let : NeZero (curveAlgorithmicConductor W) := ⟨curveAlgorithmicConductor_ne_zero W⟩
  have hq : Odd q := Nat.coprime_two_right.mp (Nat.coprime_mul_iff_right.mp hcop).1
  have hNq : N.Coprime q := (Nat.coprime_mul_iff_right.mp hcop).2.symm
  obtain ⟨Γ,hΓ,dΓ,hw,g,hg,hgW⟩ := exists_quadraticTwist_frickeForm hNq χ
    (squarefreeJacobiChar_isPrimitive hsq hq) (squarefreeJacobiChar_quadratic q)
    (F.form E) (F.eigenvalue E) (F.fricke_eq E)
  let := hΓ
  let := dΓ
  have hord := frickeTwistForm_center_order F E hD hsq hw g hg
  have hfin := ellipticL_order_finite F.bsdInvariants W
  have h₁ := weightTwo_fricke_sign_eq_order g (N*q^2) _ hgW (hord.trans_ne hfin)
  have h₂ := weightTwo_fricke_sign_eq_order (F.form W) (curveAlgorithmicConductor W)
    (F.eigenvalue W) (F.fricke_eq W) hfin
  change -F.eigenvalue W = (-1)^((analyticOrderAt (F.bsdInvariants.lFunction W) 1).toNat) at h₂
  rw [analyticOrderNatAt, hord] at h₁
  change -F.eigenvalue W = (-F.eigenvalue E) * _ * _
  rw [h₂, ← h₁]
  dsimp only [χ, q, N]
  rw [signedJacobi_neg_level hD hsq (curveAlgorithmicConductor_ne_zero E)]
  exact (neg_mul (F.eigenvalue E) _).symm.trans
    (mul_assoc (-F.eigenvalue E) _ _).symm

end
end AbcLFunctions
