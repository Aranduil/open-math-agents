import OMAReductions.R_Erdos542_erdos_542_variants_only_two_R2_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_Erdos542_erdos_542_variants_only_two_R2_H1_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n p : ℕ, n ≤ 150 → ∀ (B : Finset ℕ), p.Prime → 7 ≤ p → p * p ≤ n → ¬ p ∣ n →
    B.Nonempty → Erdos542.IsLcmFree n B →
    (∀ b ∈ B, n < p * b ∧ 3 * b ≤ n ∧ ¬ p ∣ b ∧ ¬ b ∣ n) →
    1 / (p : ℝ) + (∑ b ∈ B, (1 : ℝ) / b) +
      (∑ m ∈ (Finset.Icc 1 n).filter
        (fun m => n < 3 * m ∧ ¬ p ∣ m ∧ (2 ∣ m → 3 * (m / 2) ≤ n) ∧
          ∀ b ∈ B, ¬ b ∣ m), (1 : ℝ) / m) ≤ 1

def H2 : Prop :=
  ∀ n p : ℕ, 150 < n → n ≤ 300 → ∀ (B : Finset ℕ), p.Prime → 7 ≤ p → p * p ≤ n → ¬ p ∣ n →
    B.Nonempty → Erdos542.IsLcmFree n B →
    (∀ b ∈ B, n < p * b ∧ 3 * b ≤ n ∧ ¬ p ∣ b ∧ ¬ b ∣ n) →
    1 / (p : ℝ) + (∑ b ∈ B, (1 : ℝ) / b) +
      (∑ m ∈ (Finset.Icc 1 n).filter
        (fun m => n < 3 * m ∧ ¬ p ∣ m ∧ (2 ∣ m → 3 * (m / 2) ≤ n) ∧
          ∀ b ∈ B, ¬ b ∣ m), (1 : ℝ) / m) ≤ 1

theorem main : H1 → H2 → OMA.R_Erdos542_erdos_542_variants_only_two_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n p hhi
  by_cases h : n ≤ 150
  · exact h1 n p h
  · exact h2 n p (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos542_erdos_542_variants_only_two_R2_H1_R1_H2_R1_H2_R1_H1_R1
