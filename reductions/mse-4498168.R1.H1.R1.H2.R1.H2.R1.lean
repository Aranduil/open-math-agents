import OMAReductions.R_mse_4498168_R1_H1_R1_H2_R1

/-!
Refine H2 at A = 1200.
-/

namespace OMA.R_mse_4498168_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ A B C D : ℕ, 600 < A → A ≤ 1200 → 0 < A → A < C → C ≤ D → D < B → 15 < B →
    Nat.gcd (Nat.gcd A B) (Nat.gcd C D) = 1 →
    Odd A → Odd B → Odd C → Odd D →
    A ^ 8 + B ^ 8 ≠ C ^ 8 + D ^ 8

def H2 : Prop :=
  ∀ A B C D : ℕ, 1200 < A → 0 < A → A < C → C ≤ D → D < B → 15 < B →
    Nat.gcd (Nat.gcd A B) (Nat.gcd C D) = 1 →
    Odd A → Odd B → Odd C → Odd D →
    A ^ 8 + B ^ 8 ≠ C ^ 8 + D ^ 8

theorem main : H1 → H2 → OMA.R_mse_4498168_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 A B C D hlo
  by_cases h : A ≤ 1200
  · exact h1 A B C D hlo h
  · exact h2 A B C D (Nat.lt_of_not_ge h)

end OMA.R_mse_4498168_R1_H1_R1_H2_R1_H2_R1
