import OMAReductions.R_Grimm_grimm_conjecture_weak_R1_H1_R1_H1_R2_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R1_H1_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 150 → n ≤ k * 3 ^ (2 ^ ((2 ^ ((2 ^ 192000 : ℕ) ^ 50) : ℕ) ^ 3) : ℕ) →
    2 ^ 38 ≤ k → k ^ 12 < n → k ^ 2 ≤ (Nat.log 2 n) ^ 5 →
    ¬ ∃ p₁ p₂ e₁ e₂ B₁ B₂ : ℕ,
      p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ p₁ ≤ k ∧ p₂ ≤ k ∧
      1 ≤ e₁ ∧ 1 ≤ e₂ ∧ 1 ≤ B₁ ∧ 1 ≤ B₂ ∧ ¬ p₁ ∣ B₁ ∧ ¬ p₂ ∣ B₂ ∧
      B₁ ^ (Nat.primeCounting k / 2) ≤ Nat.factorial (k - 1) ∧
      B₂ ^ (Nat.primeCounting k / 2) ≤ Nat.factorial (k - 1) ∧
      (B₁ * B₂) ^ 4 < n ∧
      n ≤ p₁ ^ e₁ * B₁ ∧ p₁ ^ e₁ * B₁ < n + k ∧
      n ≤ p₂ ^ e₂ * B₂ ∧ p₂ ^ e₂ * B₂ < n + k ∧
      p₁ ^ e₁ * B₁ ≠ p₂ ^ e₂ * B₂

def H2 : Prop :=
  ∀ n k : ℕ, 150 < n → n ≤ 300 → n ≤ k * 3 ^ (2 ^ ((2 ^ ((2 ^ 192000 : ℕ) ^ 50) : ℕ) ^ 3) : ℕ) →
    2 ^ 38 ≤ k → k ^ 12 < n → k ^ 2 ≤ (Nat.log 2 n) ^ 5 →
    ¬ ∃ p₁ p₂ e₁ e₂ B₁ B₂ : ℕ,
      p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ p₁ ≤ k ∧ p₂ ≤ k ∧
      1 ≤ e₁ ∧ 1 ≤ e₂ ∧ 1 ≤ B₁ ∧ 1 ≤ B₂ ∧ ¬ p₁ ∣ B₁ ∧ ¬ p₂ ∣ B₂ ∧
      B₁ ^ (Nat.primeCounting k / 2) ≤ Nat.factorial (k - 1) ∧
      B₂ ^ (Nat.primeCounting k / 2) ≤ Nat.factorial (k - 1) ∧
      (B₁ * B₂) ^ 4 < n ∧
      n ≤ p₁ ^ e₁ * B₁ ∧ p₁ ^ e₁ * B₁ < n + k ∧
      n ≤ p₂ ^ e₂ * B₂ ∧ p₂ ^ e₂ * B₂ < n + k ∧
      p₁ ^ e₁ * B₁ ≠ p₂ ^ e₂ * B₂

theorem main : H1 → H2 → OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R1_H1_R2_H2_R1.H1 := by
  intro h1 h2 n k hhi
  by_cases h : n ≤ 150
  · exact h1 n k h
  · exact h2 n k (Nat.lt_of_not_ge h) hhi

end OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R1_H1_R2_H2_R1_H1_R1
