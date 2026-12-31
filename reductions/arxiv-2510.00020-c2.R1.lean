import OMAStatements.S_arxiv_2510_00020_c2

/-!
# Reduction of irreducibility of x^n + (1 - x)^n + a^n

Proves the n = 2 base case and the degree lower bound 2 <= natDegree for
all n >= 2, reducing the question to n >= 3 with this degree bound.
-/

namespace OMA.R_arxiv_2510_00020_c2_R1

open OMA.S_arxiv_2510_00020_c2

def H1 : Prop :=
  ∀ a : ℚ, a ≠ 0 → a ≠ 1 → a ≠ -1 →
    Irreducible ((Polynomial.X : Polynomial ℚ) ^ 2 + (1 - Polynomial.X) ^ 2 +
      Polynomial.C (a ^ 2))

def H2 : Prop :=
  ∀ (a : ℚ) (n : ℕ), 2 ≤ n →
    2 ≤ ((Polynomial.X : Polynomial ℚ) ^ n + (1 - Polynomial.X) ^ n +
      Polynomial.C (a ^ n)).natDegree

def H3 : Prop :=
  ∀ a : ℚ, a ≠ 0 → a ≠ 1 → a ≠ -1 → ∀ n : ℕ, 3 ≤ n →
    2 ≤ ((Polynomial.X : Polynomial ℚ) ^ n + (1 - Polynomial.X) ^ n +
      Polynomial.C (a ^ n)).natDegree →
    Irreducible ((Polynomial.X : Polynomial ℚ) ^ n + (1 - Polynomial.X) ^ n +
      Polynomial.C (a ^ n))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2510_00020_c2.main := by
  intro h1 h2 h3 a h0 h1' hm1 n hn
  by_cases h2n : n = 2
  · subst h2n
    exact h1 a h0 h1' hm1
  · exact h3 a h0 h1' hm1 n (by omega) (h2 a n hn)

end OMA.R_arxiv_2510_00020_c2_R1
