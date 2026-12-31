import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R2_H2_R1

/-!
Bisect H1 at r = 150.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∀ r : ℕ, r ≤ 150 → ∃ a d : ℕ, 0 < d ∧
    ∀ j : ℕ, j < r * d → ∀ p : ℕ, p.Prime →
      (a + j + 1).factorization p ≤ (d * (a + j + 1).centralBinom).factorization p

def H2 : Prop :=
  ∀ r : ℕ, 150 < r → r ≤ 300 → ∃ a d : ℕ, 0 < d ∧
    ∀ j : ℕ, j < r * d → ∀ p : ℕ, p.Prime →
      (a + j + 1).factorization p ≤ (d * (a + j + 1).centralBinom).factorization p

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R2_H2_R1.H1 := by
  intro h1 h2 r hhi
  by_cases h : r ≤ 150
  · exact h1 r h
  · exact h2 r (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R2_H2_R1_H1_R1
