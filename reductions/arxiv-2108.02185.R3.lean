import OMAStatements.S_arxiv_2108_02185

/-!
# Reduction for arXiv:2108.02185

We decouple convergence `equalityProbability n (min 1 (c / n)) → 1` into its two one-sided
asymptotic bounds:
* `H1`: eventual upper bound `< 1 + ε`,
* `H2`: eventual lower bound `> 1 - ε`.
-/

namespace OMA.R_arxiv_2108_02185_R3

open Filter

def H1 : Prop :=
  ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    OMA.S_arxiv_2108_02185.equalityProbability n (min 1 (c / (n : ℝ))) < 1 + ε

def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    1 - ε < OMA.S_arxiv_2108_02185.equalityProbability n (min 1 (c / (n : ℝ)))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2108_02185.main := by
  intro h1 h2 c hc
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev : ∀ᶠ n : ℕ in atTop,
      OMA.S_arxiv_2108_02185.equalityProbability n (min 1 (c / (n : ℝ))) < 1 + ε ∧
      1 - ε < OMA.S_arxiv_2108_02185.equalityProbability n (min 1 (c / (n : ℝ))) := by
    filter_upwards [h1 c hc ε hε, h2 c hc ε hε] with n hu hl
    exact ⟨hu, hl⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hu, hl⟩ := hN n hn
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end OMA.R_arxiv_2108_02185_R3
