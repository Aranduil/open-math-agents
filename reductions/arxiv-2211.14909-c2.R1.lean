import OMAStatements.S_arxiv_2211_14909_c2

/-!
# Reduction of the polyomino asymptotic conjecture

Separates the monomino count P(1) = 1 and the positivity lower bound
1 <= P(n) for all n >= 1 from the asymptotic conjecture.
-/

namespace OMA.R_arxiv_2211_14909_c2_R1

open OMA.S_arxiv_2211_14909_c2 Filter Topology

def H1 : Prop := P 1 = 1

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → 1 ≤ P n

def H3 : Prop :=
  P 1 = 1 → (∀ n : ℕ, 1 ≤ n → 1 ≤ P n) →
    ∃ lam C θ : ℝ, 0 < C ∧ 0 < θ ∧
      Tendsto (fun n : ℕ => (P n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 lam) ∧
      Tendsto (fun n : ℕ => (P n : ℝ) / (C * (n : ℝ) ^ (-θ) * lam ^ n)) atTop (𝓝 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2211_14909_c2.main := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_arxiv_2211_14909_c2_R1
