import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R2

/-!
Split H1 at A = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R2_H1_R1

def H1 : Prop :=
  ∀ {A B p k : ℕ}, A ≤ 300 → 0 < A → 0 < B → 5 ≤ k → Even A → Odd B → 6 ≤ A →
    Nat.Coprime A B → Nat.Coprime A p → Nat.Coprime B p →
    p.Prime → Odd k → ¬ 3 ∣ k → p % 16 = 1 → 17 ≤ p →
    A ^ 4 + B ^ 4 ≠ p ^ k

def H2 : Prop :=
  ∀ {A B p k : ℕ}, 300 < A → 0 < A → 0 < B → 5 ≤ k → Even A → Odd B → 6 ≤ A →
    Nat.Coprime A B → Nat.Coprime A p → Nat.Coprime B p →
    p.Prime → Odd k → ¬ 3 ∣ k → p % 16 = 1 → 17 ≤ p →
    A ^ 4 + B ^ 4 ≠ p ^ k

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R2.H1 := by
  intro h1 h2 A B p k
  by_cases h : A ≤ 300
  · exact h1 h
  · exact h2 (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R2_H1_R1
