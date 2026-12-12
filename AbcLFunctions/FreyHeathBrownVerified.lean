import OAI.NumberTheory.Ostmann.QuadraticSieveHeathBrown
import AbcLFunctions.FreyHeathBrownBoundary
import AbcLFunctions.MartinWatkinsEuler

namespace AbcLFunctions
open Finset OAI.Ostmann.QuadraticSieve

/-- Heath–Brown's theorem with the real dyadic endpoints and the restricted row
and column sets used in (4.4). The source and target use the symbol (r/d). -/
theorem heathBrownQuadraticLargeSieve : HeathBrownQuadraticLargeSieve := by
  intro ε hε
  obtain ⟨C, hC, H⟩ := heathBrown_quadratic_large_sieve ε hε
  refine ⟨2*C*2^ε, by positivity, ?_⟩
  intro D U rows cols hD hU hr hc a
  let M := ⌊2*D⌋₊
  let N := ⌊U⌋₊
  have hM : 0 < M := Nat.le_floor (by change (1:ℝ) ≤ 2*D; linarith)
  have hN : 0 < N := Nat.le_floor (by simpa using hU)
  have hr' : rows ⊆ oddSquarefreeUpTo M := by
    intro d hd
    obtain ⟨_, hs, _, hmax⟩ := hr d hd
    exact mem_oddSquarefreeUpTo.mpr
      ⟨Nat.pos_of_ne_zero hs.ne_zero, Nat.le_floor hmax.le, (hr d hd).1, hs⟩
  have hc' : cols ⊆ oddSquarefreeUpTo N := by
    intro r h
    obtain ⟨ho, hs, hu⟩ := hc r h
    exact mem_oddSquarefreeUpTo.mpr ⟨Nat.pos_of_ne_zero hs.ne_zero, Nat.le_floor hu, ho, hs⟩
  have hd : (M:ℝ) ≤ 2*D := Nat.floor_le (by linarith)
  have hu : (N:ℝ) ≤ U := Nat.floor_le (by linarith)
  have hprod : (M:ℝ)*N ≤ 2*(D*U) := (mul_le_mul hd hu (Nat.cast_nonneg _) (by linarith)).trans_eq (by ring)
  have hsum : (M:ℝ)+N ≤ 2*(D+U) := by linarith
  change jacobiEnergy rows cols a ≤ _ * coefficientEnergy cols a
  calc
    _ ≤ jacobiEnergy (oddSquarefreeUpTo M) cols a :=
      sum_le_sum_of_subset_of_nonneg hr' (fun i _ _ => sq_nonneg _)
    _ ≤ _ := H M N hM hN cols a hc'
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (coefficientEnergy_nonneg _ _)
      calc
        _ ≤ C * (2*(D*U))^ε * (2*(D+U)) := by
          gcongr
        _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)]; ring

/-- The exponent 7/8 in §4.2 for the Frey double Dirichlet series. -/
theorem TateLevelFrickeForms.paper_frey_seven_eighths (F : TateLevelFrickeForms) :
    FreyLindelofBound F.paperDoubleDirichlet (7/8) :=
  F.paper_frey_seven_eighths_of_large_sieve heathBrownQuadraticLargeSieve

/-- The non-GRH height bound (4.3) with Hypothesis 1.1 and the large-conductor
symmetric-square estimate of Lemma 3.3. -/
theorem TateLevelFrickeForms.paper_eleven_fourths_of_watkins (F : TateLevelFrickeForms)
    (hBSD : F.Hypothesis11) (hW : WatkinsLowerAboveThree F) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ t : AbcTriple,
      (t.c : ℝ) ≤ C * (t.rad : ℝ) ^ (11/4+ε) := by
  apply F.paper_eleven_fourths_of_large_sieve heathBrownQuadraticLargeSieve hBSD
  intro δ hδ
  obtain ⟨b, hb, h⟩ := F.residue_lower_of_watkins_above_three hW hδ
  exact ⟨b, hb, fun t => h (freyCurve t)⟩

end AbcLFunctions

