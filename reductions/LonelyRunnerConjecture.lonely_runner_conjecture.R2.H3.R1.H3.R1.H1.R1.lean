import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H3_R1

-- Reduction LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H3.R1.H1.R1 of step LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H3.R1.H1
-- Credit: @adavidzh


namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H3_R1_H1_R1

open OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H3_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (w : Fin 11 → ℕ), Function.Injective w → (∀ i : Fin 11, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    (∀ i₀ : Fin 11, (Finset.univ.erase i₀).gcd w = 1) →
    (∀ j : ℕ, 2 ≤ j → j ≤ 12 → ∃ i : Fin 11, j ∣ w i) →
    (∀ p : ℕ, Nat.Prime p → 3 ≤ p → p ≤ 12 →
      ∃ j : ℕ, (∃ i_hi : Fin 11, p ^ (j + 1) ∣ w i_hi) ∧
        (p - 1) / 2 < (Finset.univ.filter (fun i : Fin 11 => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card) →
    (∀ p : ℕ, Nat.Prime p → 12 < p → p ≤ 23 → (∃ i : Fin 11, p ∣ w i) →
      (∃ m : ℕ, 1 ≤ m ∧ (∀ i : Fin 11, ¬ (p ^ (m + 1) ∣ w i)) ∧
        (p - 3) / 2 < (Finset.univ.filter (fun i : Fin 11 => p ^ m ∣ w i)).card) ∨
      (∃ j : ℕ, (∃ i_hi : Fin 11, p ^ (j + 1) ∣ w i_hi) ∧
        (p - 1) / 4 < (Finset.univ.filter (fun i : Fin 11 => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card)) →
    (∃ i j : Fin 11, i.val + 1 = j.val ∧ j.val + 1 < 11 ∧ 10 * w j < 22 * w i) →
    (∑ S ∈ (Finset.univ : Finset (Fin 11)).powerset.erase ∅, S.gcd w) ≤ (Nat.choose 12 2) ^ 10 →
    (∃ c : Fin 11 → ℤ, (∀ i, -1 ≤ c i ∧ c i ≤ 1) ∧ ∑ i, c i * (w i : ℤ) = 0 ∧ Odd (∑ i, c i)) →
    ((∀ a b c : Fin 11, w a + w b ≠ w c) → ∃ c : Fin 3 → Fin 11 → ℤ,
      (∀ r i, -1 ≤ c r i ∧ c r i ≤ 1) ∧ (∀ r, ∑ i, c r i * (w i : ℤ) = 0 ∧ Odd (∑ i, c r i)) ∧
      ∀ a : Fin 3 → ℤ, (∀ i, ∑ r, a r * c r i = 0) → ∀ r, a r = 0) →
    (∀ q : ℕ, 2 ≤ q → (∀ i, w i ≠ q) → 12 < 5 * (Finset.univ.filter (fun i => 12 ≤ w i)).card * q) →
    ∃ t : ℝ, t ≥ 0 ∧ ∀ i : Fin 11, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((12 : ℕ) : ℝ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (w : Fin 11 → ℕ), ¬ Function.Injective w → (∀ i : Fin 11, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    (∀ i₀ : Fin 11, (Finset.univ.erase i₀).gcd w = 1) →
    (∀ j : ℕ, 2 ≤ j → j ≤ 12 → ∃ i : Fin 11, j ∣ w i) →
    (∀ p : ℕ, Nat.Prime p → 3 ≤ p → p ≤ 12 →
      ∃ j : ℕ, (∃ i_hi : Fin 11, p ^ (j + 1) ∣ w i_hi) ∧
        (p - 1) / 2 < (Finset.univ.filter (fun i : Fin 11 => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card) →
    (∀ p : ℕ, Nat.Prime p → 12 < p → p ≤ 23 → (∃ i : Fin 11, p ∣ w i) →
      (∃ m : ℕ, 1 ≤ m ∧ (∀ i : Fin 11, ¬ (p ^ (m + 1) ∣ w i)) ∧
        (p - 3) / 2 < (Finset.univ.filter (fun i : Fin 11 => p ^ m ∣ w i)).card) ∨
      (∃ j : ℕ, (∃ i_hi : Fin 11, p ^ (j + 1) ∣ w i_hi) ∧
        (p - 1) / 4 < (Finset.univ.filter (fun i : Fin 11 => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card)) →
    (∃ i j : Fin 11, i.val + 1 = j.val ∧ j.val + 1 < 11 ∧ 10 * w j < 22 * w i) →
    (∑ S ∈ (Finset.univ : Finset (Fin 11)).powerset.erase ∅, S.gcd w) ≤ (Nat.choose 12 2) ^ 10 →
    (∃ c : Fin 11 → ℤ, (∀ i, -1 ≤ c i ∧ c i ≤ 1) ∧ ∑ i, c i * (w i : ℤ) = 0 ∧ Odd (∑ i, c i)) →
    ((∀ a b c : Fin 11, w a + w b ≠ w c) → ∃ c : Fin 3 → Fin 11 → ℤ,
      (∀ r i, -1 ≤ c r i ∧ c r i ≤ 1) ∧ (∀ r, ∑ i, c r i * (w i : ℤ) = 0 ∧ Odd (∑ i, c r i)) ∧
      ∀ a : Fin 3 → ℤ, (∀ i, ∑ r, a r * c r i = 0) → ∀ r, a r = 0) →
    (∀ q : ℕ, 2 ≤ q → (∀ i, w i ≠ q) → 12 < 5 * (Finset.univ.filter (fun i => 12 ≤ w i)).card * q) →
    ∃ t : ℝ, t ≥ 0 ∧ ∀ i : Fin 11, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((12 : ℕ) : ℝ)

theorem main : H1 → H2 →
    OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H3_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro w
  by_cases hc : Function.Injective w
  · exact @h1 w hc
  · exact @h2 w hc

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H3_R1_H1_R1
