import OMAReductions.R_wp_1_factorization_conjecture_R2_H2_R2_H4_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_wp_1_factorization_conjecture_R2_H2_R2_H4_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → Even n → 4 ≤ n → 2 * n < 2 ^ 94 →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj],
      G.IsRegularOfDegree (n - 1) → Nonempty (G.lineGraph.Coloring (Fin (n - 1)))

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → Even n → 4 ≤ n → 2 * n < 2 ^ 94 →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj],
      G.IsRegularOfDegree (n - 1) → Nonempty (G.lineGraph.Coloring (Fin (n - 1)))

theorem main : H1 → H2 → OMA.R_wp_1_factorization_conjecture_R2_H2_R2_H4_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_wp_1_factorization_conjecture_R2_H2_R2_H4_R1_H1_R1
