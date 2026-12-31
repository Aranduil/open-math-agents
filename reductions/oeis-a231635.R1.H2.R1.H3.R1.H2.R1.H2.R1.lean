import OMAReductions.R_oeis_a231635_R1_H2_R1_H3_R1_H2_R1

/-!
Refine H2 at n = 1600.
-/

namespace OMA.R_oeis_a231635_R1_H2_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 800 < n → n ≤ 1600 → n % 2 = 1 → ¬ n.Prime →
    (∀ d : ℕ, d ∣ n → d < n → ¬ Nat.Prime ((n - d) - 1)) →
    ∃ m : ℕ, m ∣ n ∧ ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ m ∧ k.Coprime m ∧
      Nat.Prime (n / m * k * (m - k) - 1)

def H2 : Prop :=
  ∀ n : ℕ, 1600 < n → n % 2 = 1 → ¬ n.Prime →
    (∀ d : ℕ, d ∣ n → d < n → ¬ Nat.Prime ((n - d) - 1)) →
    ∃ m : ℕ, m ∣ n ∧ ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ m ∧ k.Coprime m ∧
      Nat.Prime (n / m * k * (m - k) - 1)

theorem main : H1 → H2 → OMA.R_oeis_a231635_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a231635_R1_H2_R1_H3_R1_H2_R1_H2_R1
