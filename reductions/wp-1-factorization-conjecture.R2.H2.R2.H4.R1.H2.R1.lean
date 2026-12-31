import OMAReductions.R_wp_1_factorization_conjecture_R2_H2_R2_H4_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_wp_1_factorization_conjecture_R2_H2_R2_H4_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → Even n → 4 ≤ n → 2 * n < 2 ^ 94 →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj],
      G.IsRegularOfDegree (n - 1) → Nonempty (G.lineGraph.Coloring (Fin (n - 1)))

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → Even n → 4 ≤ n → 2 * n < 2 ^ 94 →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj],
      G.IsRegularOfDegree (n - 1) → Nonempty (G.lineGraph.Coloring (Fin (n - 1)))

theorem main : H1 → H2 → OMA.R_wp_1_factorization_conjecture_R2_H2_R2_H4_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_wp_1_factorization_conjecture_R2_H2_R2_H4_R1_H2_R1
