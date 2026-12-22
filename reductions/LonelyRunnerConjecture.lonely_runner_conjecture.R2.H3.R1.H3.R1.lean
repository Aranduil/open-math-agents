import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H3_R1

def H1 : Prop :=
  ∀ (k : ℕ), k = 10 → ¬ Nat.Prime (k + 1) → ∀ (w : Fin k → ℕ),
    (∀ i : Fin k, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    (∀ i₀ : Fin k, (Finset.univ.erase i₀).gcd w = 1) →
    (∀ j : ℕ, 2 ≤ j → j ≤ k + 1 → ∃ i : Fin k, j ∣ w i) →
    (∀ p : ℕ, Nat.Prime p → 3 ≤ p → p ≤ k + 1 →
      ∃ j : ℕ, (∃ i_hi : Fin k, p ^ (j + 1) ∣ w i_hi) ∧
        (p - 1) / 2 < (Finset.univ.filter (fun i : Fin k => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card) →
    (∀ p : ℕ, Nat.Prime p → k + 1 < p → p ≤ 2 * k + 1 → (∃ i : Fin k, p ∣ w i) →
      (∃ m : ℕ, 1 ≤ m ∧ (∀ i : Fin k, ¬ (p ^ (m + 1) ∣ w i)) ∧
        (p - 3) / 2 < (Finset.univ.filter (fun i : Fin k => p ^ m ∣ w i)).card) ∨
      (∃ j : ℕ, (∃ i_hi : Fin k, p ^ (j + 1) ∣ w i_hi) ∧
        (p - 1) / 4 < (Finset.univ.filter (fun i : Fin k => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card)) →
    (∃ i j : Fin k, i.val + 1 = j.val ∧ j.val + 1 < k ∧ (k - 1) * w j < 2 * k * w i) →
    (∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅, S.gcd w) ≤
      (Nat.choose (k + 1) 2) ^ (k - 1) →
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin k, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ)

def H2 : Prop :=
  ∀ (k : ℕ), 11 ≤ k → ¬ Nat.Prime (k + 1) → ∀ (w : Fin k → ℕ),
    (∀ i : Fin k, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    (∀ i₀ : Fin k, (Finset.univ.erase i₀).gcd w = 1) →
    (∀ j : ℕ, 2 ≤ j → j ≤ k + 1 → ∃ i : Fin k, j ∣ w i) →
    (∀ p : ℕ, Nat.Prime p → 3 ≤ p → p ≤ k + 1 →
      ∃ j : ℕ, (∃ i_hi : Fin k, p ^ (j + 1) ∣ w i_hi) ∧
        (p - 1) / 2 < (Finset.univ.filter (fun i : Fin k => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card) →
    (∀ p : ℕ, Nat.Prime p → k + 1 < p → p ≤ 2 * k + 1 → (∃ i : Fin k, p ∣ w i) →
      (∃ m : ℕ, 1 ≤ m ∧ (∀ i : Fin k, ¬ (p ^ (m + 1) ∣ w i)) ∧
        (p - 3) / 2 < (Finset.univ.filter (fun i : Fin k => p ^ m ∣ w i)).card) ∨
      (∃ j : ℕ, (∃ i_hi : Fin k, p ^ (j + 1) ∣ w i_hi) ∧
        (p - 1) / 4 < (Finset.univ.filter (fun i : Fin k => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card)) →
    (∃ i j : Fin k, i.val + 1 = j.val ∧ j.val + 1 < k ∧ (k - 1) * w j < 2 * k * w i) →
    (∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅, S.gcd w) ≤
      (Nat.choose (k + 1) 2) ^ (k - 1) →
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin k, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ)

theorem main :
    H1 → H2 → OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1.H3 := by
  intro h1 h2 k hk hnp
  by_cases hk10 : k = 10
  · exact h1 k hk10 hnp
  · exact h2 k (by omega) hnp

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H3_R1
