import OMAReductions.R_oeis_a231635_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 1400.
-/

namespace OMA.R_oeis_a231635_R1_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 700 < n → n ≤ 1400 → (∀ d : ℕ, d ∣ n → d < n → ¬ Nat.Prime (2 * (n - d) - 1)) →
    ∃ m : ℕ, m ∣ n ∧ ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ m ∧ k.Coprime m ∧
      Nat.Prime (2 * (n / m * k * (m - k)) - 1)

def H2 : Prop :=
  ∀ n : ℕ, 1400 < n → (∀ d : ℕ, d ∣ n → d < n → ¬ Nat.Prime (2 * (n - d) - 1)) →
    ∃ m : ℕ, m ∣ n ∧ ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ m ∧ k.Coprime m ∧
      Nat.Prime (2 * (n / m * k * (m - k)) - 1)

theorem main : H1 → H2 → OMA.R_oeis_a231635_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1400
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a231635_R1_H2_R1_H1_R1_H2_R1_H2_R1
