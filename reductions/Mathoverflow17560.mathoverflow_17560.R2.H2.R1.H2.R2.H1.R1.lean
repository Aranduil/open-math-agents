import OMAReductions.R_Mathoverflow17560_mathoverflow_17560_R2_H2_R1_H2_R2

/-!
Refine H1 at n = 1458.
-/

namespace OMA.R_Mathoverflow17560_mathoverflow_17560_R2_H2_R1_H2_R2_H1_R1

open Real

def H1 : Prop :=
  ∀ n m : ℕ, 729 < n → n ≤ 1458 → ¬ 3 ∣ n → 64 < m →
    ∃ B : ℕ, ∀ q : ℕ, B < q → ∀ p : ℕ,
      3^(p*q) < n^(q*q) → n^(q*q) < 3^(p*q+1) →
      2^(p*q) < m^(q*q) → m^(q*q) < 2^(p*q+1) → False

def H2 : Prop :=
  ∀ n m : ℕ, 1458 < n → ¬ 3 ∣ n → 64 < m →
    ∃ B : ℕ, ∀ q : ℕ, B < q → ∀ p : ℕ,
      3^(p*q) < n^(q*q) → n^(q*q) < 3^(p*q+1) →
      2^(p*q) < m^(q*q) → m^(q*q) < 2^(p*q+1) → False

theorem main : H1 → H2 → OMA.R_Mathoverflow17560_mathoverflow_17560_R2_H2_R1_H2_R2.H1 := by
  intro h1 h2 n m hlo
  by_cases h : n ≤ 1458
  · exact h1 n m hlo h
  · exact h2 n m (Nat.lt_of_not_ge h)

end OMA.R_Mathoverflow17560_mathoverflow_17560_R2_H2_R1_H2_R2_H1_R1
