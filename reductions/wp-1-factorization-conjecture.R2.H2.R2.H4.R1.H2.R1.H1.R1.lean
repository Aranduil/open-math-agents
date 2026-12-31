import OMAReductions.R_wp_1_factorization_conjecture_R2_H2_R2_H4_R1_H2_R1

/-!
Bisect H1 band (300, 600] at n = 450.
-/

namespace OMA.R_wp_1_factorization_conjecture_R2_H2_R2_H4_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 → Even n → 4 ≤ n → 2 * n < 2 ^ 94 →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj],
      G.IsRegularOfDegree (n - 1) → Nonempty (G.lineGraph.Coloring (Fin (n - 1)))

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → n ≤ 600 → Even n → 4 ≤ n → 2 * n < 2 ^ 94 →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj],
      G.IsRegularOfDegree (n - 1) → Nonempty (G.lineGraph.Coloring (Fin (n - 1)))

theorem main : H1 → H2 → OMA.R_wp_1_factorization_conjecture_R2_H2_R2_H4_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 450
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_wp_1_factorization_conjecture_R2_H2_R2_H4_R1_H2_R1_H1_R1
