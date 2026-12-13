import OMAReductions.R_wp_kaplan_yorke_conjecture_R1

/-!
Splits `wp-kaplan-yorke-conjecture.R1.H2` (`3 ≤ n`) into the three-dimensional regime (`n = 3`,
where the Lyapunov index `j` is forced to be `1` or `2`) and higher dimensions (`4 ≤ n`).
-/

open MeasureTheory Filter Topology OMA.S_wp_kaplan_yorke_conjecture

namespace OMA.R_wp_kaplan_yorke_conjecture_R1_H2_R1

/-- Three-dimensional Kaplan-Yorke lower bound (`n = 3`, where `j = 1 ∨ j = 2`). -/
def H1 : Prop :=
  IsPrevalent fun F : C2Map 3 =>
    ∀ μ : Measure (E 3), IsAttractorNaturalMeasure F.toFun μ →
      ∀ lam : ℕ → ℝ, HasLyapunovSpectrum F.toFun μ lam →
        ∀ j : ℕ, (j = 1 ∨ j = 2) →
          0 ≤ ∑ i ∈ Finset.range j, lam i → ∑ i ∈ Finset.range (j + 1), lam i < 0 →
            ∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
              j + (∑ i ∈ Finset.range j, lam i) / |lam j| - δ ≤ gridEntropy μ ε / Real.log (1 / ε)

/-- Higher-dimensional Kaplan-Yorke lower bound (`4 ≤ n`). -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → IsPrevalent fun F : C2Map n =>
    ∀ μ : Measure (E n), IsAttractorNaturalMeasure F.toFun μ →
      ∀ lam : ℕ → ℝ, HasLyapunovSpectrum F.toFun μ lam →
        ∀ j : ℕ, 1 ≤ j → j < n →
          0 ≤ ∑ i ∈ Finset.range j, lam i → ∑ i ∈ Finset.range (j + 1), lam i < 0 →
            ∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
              j + (∑ i ∈ Finset.range j, lam i) / |lam j| - δ ≤ gridEntropy μ ε / Real.log (1 / ε)

theorem main : H1 → H2 → OMA.R_wp_kaplan_yorke_conjecture_R1.H2 := by
  intro h1 h2 n hn
  by_cases hn3 : n = 3
  · subst hn3
    rcases h1 with ⟨ν, hν, hK, hpre⟩
    refine ⟨ν, hν, hK, fun f => (hpre f).mono fun h hh μ hμ lam hlam j hj1 hj3 hsum0 hsum1 δ hδ =>
      hh μ hμ lam hlam j (by omega) hsum0 hsum1 δ hδ⟩
  · exact h2 n (by omega)

end OMA.R_wp_kaplan_yorke_conjecture_R1_H2_R1
