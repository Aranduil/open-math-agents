import OMAReductions.R_oeis_a055032_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1208.
-/

namespace OMA.R_oeis_a055032_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 604 < n → n ≤ 1208 → Squarefree n →
    (∀ p : ℕ, p.Prime → p ∣ n → (p - 1 ∣ n - 1 ∧ p ∣ n / p - 1)) → n.Prime

def H2 : Prop :=
  ∀ n : ℕ, 1208 < n → Squarefree n →
    (∀ p : ℕ, p.Prime → p ∣ n → (p - 1 ∣ n - 1 ∧ p ∣ n / p - 1)) → n.Prime

theorem main : H1 → H2 → OMA.R_oeis_a055032_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1208
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a055032_R1_H2_R1_H2_R1_H2_R1_H2_R1
