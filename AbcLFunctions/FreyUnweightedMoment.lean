import AbcLFunctions.GeometricMain
import AbcLFunctions.MomentMass

/-! The alternative first-moment hypothesis at the beginning of §3.4. -/
namespace AbcLFunctions
noncomputable section
open Finset

/-- Both signs are counted, including squarefree twists ramified at primes dividing 2N. -/
def signedSquarefreeTwists (X : ℝ) : Finset ℤ := by
  classical
  exact (Icc (-(⌊X⌋₊ : ℤ)) (⌊X⌋₊ : ℤ)).filter SquarefreeTwist

theorem mem_signedSquarefreeTwists {d : ℤ} {X : ℝ} (hX : 0 ≤ X) :
    d ∈ signedSquarefreeTwists X ↔ SquarefreeTwist d ∧ (d.natAbs : ℝ) ≤ X := by
  classical
  rw [signedSquarefreeTwists, mem_filter, mem_Icc, ← abs_le, ← Int.natCast_natAbs]
  have he : (d.natAbs : ℤ) ≤ (⌊X⌋₊ : ℤ) ↔ d.natAbs ≤ ⌊X⌋₊ := by exact_mod_cast Iff.rfl
  rw [he, Nat.le_floor_iff hX, and_comm]

/-- A signed first moment of positive size selects a twist at least half
the lower bound per unit length. No sign restriction on individual values is needed. -/
theorem exists_squarefree_twist_of_unweighted_moment {X b : ℝ} (hX : 0 < X) (hb : 0 < b)
    (L : ℤ → ℝ) (hm : b * X ≤ ∑ d ∈ signedSquarefreeTwists X, L d) :
    ∃ d, SquarefreeTwist d ∧ (d.natAbs : ℝ) ≤ X ∧ b/2 ≤ L d := by
  let s := signedSquarefreeTwists X
  have hmass : ∑ _d ∈ s, (1 : ℝ) ≤ 2*X := by
    simpa using card_signedParameters_le s hX.le (fun d hd => by
      obtain ⟨hs,hl⟩ := (mem_signedSquarefreeTwists hX.le).mp hd
      exact ⟨hs.1,hl⟩)
  obtain ⟨d,hd,_,hL⟩ := exists_pos_weight_of_moment_ge s (fun _ => (1:ℝ)) L
    (fun _ _ => zero_le_one) hmass (by positivity : 0 < b/2) (by positivity)
    (by simpa only [one_mul, show 2*X*(b/2) = b*X by ring] using hm)
  obtain ⟨hs,hl⟩ := (mem_signedSquarefreeTwists hX.le).mp hd
  exact ⟨d,hs,hl,hL⟩

/-- The §3.4 first-moment assumption on all signed squarefree twists,
with both constants uniform in the Frey triple. -/
def FreyUnweightedMoment (I : CurveInvariants) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ A m : ℝ, 1 ≤ A ∧ 0 < m ∧ ∀ t : AbcTriple,
    let E := freyCurve t
    let N : ℝ := I.conductor E
    let X := A*N^η
    m*X*N^(-η) ≤ ∑ d ∈ signedSquarefreeTwists X, I.centralValue (twistAt E d)

/-- The unweighted moment suffices for (4.1) under Hypothesis 1.1. -/
theorem abc_of_frey_unweighted_moment (F : TateLevelFrickeForms)
    (hBSD : F.Hypothesis11) (hm : FreyUnweightedMoment F.bsdInvariants) : AbcConjecture := by
  let I := F.bsdInvariants
  have h := F.bsdInvariants_hypothesis11 hBSD
  apply theorem4_1 (F.freyEstimates _ _ _)
  intro η hη
  obtain ⟨A,m,hA,hm₀,hs⟩ := hm η hη
  obtain ⟨S,hS,hsha⟩ := h.goldfeldSzpiro η hη
  refine ⟨A,m/2,S,zero_lt_one.trans_le hA,by positivity,hS,fun t => ?_⟩
  let E := freyCurve t
  let N : ℝ := I.conductor E
  have hN : 0 < N := Nat.cast_pos.mpr (I.conductor_pos E)
  have hp := Real.rpow_pos_of_pos hN (-η)
  have hX := mul_pos (zero_lt_one.trans_le hA) (Real.rpow_pos_of_pos hN η)
  obtain ⟨d,hd,hsize,hL⟩ := exists_squarefree_twist_of_unweighted_moment hX (mul_pos hm₀ hp)
    (fun d => I.centralValue (twistAt E d)) (by
      simpa only [show m*N^(-η)*(A*N^η) = m*(A*N^η)*N^(-η) by ring] using hs t)
  have hn := ((div_pos (mul_pos hm₀ hp) (by norm_num : (0:ℝ)<2)).trans_le hL).ne'
  refine ⟨d,hd,?_,?_,hsha _ hn,h.bsd _ hn⟩
  · change (d.natAbs : ℝ) ≤ A*N^(2*0+η)
    simpa only [mul_zero,zero_add] using hsize
  · change m/2*N^(-η) ≤ I.centralValue (twistAt E d)
    rw [show m/2*N^(-η) = m*N^(-η)/2 by ring]
    exact hL

end
end AbcLFunctions
