import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H1_R1

-- Reduction LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H1.R1.H1.R1.H3.R1 of step LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H1.R1.H1.R1.H3
-- Credit: @adavidzh


namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H1_R1_H3_R1

open Finset
open OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H1_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (w : Fin 16 → ℕ), Function.Injective w → (∀ i, 0 < w i) → StrictMono w → Finset.univ.gcd w = 1 →
    (∀ i₀ : Fin 16, (Finset.univ.erase i₀).gcd w = 1) →
    (∀ j : ℕ, 2 ≤ j → j ≤ 17 → ∃ i, j ∣ w i) →
    (Finset.univ.filter (fun i => 17 ∣ w i)).card ≤ 7 →
    (Finset.univ.filter (fun i => 2 ∣ w i)).card ≤ 14 →
    17 ≤ w 15 →
    (∑ i : Fin 16, w i) + 65519 ≤ 136 ^ 15 →
    (∀ p : ℕ, Nat.Prime p → 3 ≤ p → p ≤ 17 →
      ∃ j : ℕ, (∃ i, p ^ (j + 1) ∣ w i) ∧
        (p - 1) / 2 < (Finset.univ.filter (fun i => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card) →
    ((∃ i, 31 ∣ w i) → ∃ j : ℕ, (∃ i, 31 ^ (j + 1) ∣ w i) ∧
      7 < (Finset.univ.filter (fun i => 31 ^ j ∣ w i ∧ ¬ (31 ^ (j + 1) ∣ w i))).card) →
    (∃ i j : Fin 16, i.val + 1 = j.val ∧ j.val + 1 < 16 ∧ 15 * w j < 32 * w i) →
    (∑ S ∈ (Finset.univ : Finset (Fin 16)).powerset.erase ∅, S.gcd w) ≤ 136 ^ 15 →
    ((∃ i, w i % 23 = 0) ∨ ∀ b : Fin 23, 0 < b.val → b.val ≤ 11 →
      ∃ i, min (w i % 23) (23 - w i % 23) = b.val) →
    ∃ (i : Fin 16) (a : Fin (w i)), ∀ j,
      let d := 17 * w i; let r := ((17 * a.val + 1) * w j) % d; d ≤ 17 * r ∧ 17 * r ≤ 16 * d

/-- Second half. -/
def H2 : Prop :=
  ∀ (w : Fin 16 → ℕ), ¬ Function.Injective w → (∀ i, 0 < w i) → StrictMono w → Finset.univ.gcd w = 1 →
    (∀ i₀ : Fin 16, (Finset.univ.erase i₀).gcd w = 1) →
    (∀ j : ℕ, 2 ≤ j → j ≤ 17 → ∃ i, j ∣ w i) →
    (Finset.univ.filter (fun i => 17 ∣ w i)).card ≤ 7 →
    (Finset.univ.filter (fun i => 2 ∣ w i)).card ≤ 14 →
    17 ≤ w 15 →
    (∑ i : Fin 16, w i) + 65519 ≤ 136 ^ 15 →
    (∀ p : ℕ, Nat.Prime p → 3 ≤ p → p ≤ 17 →
      ∃ j : ℕ, (∃ i, p ^ (j + 1) ∣ w i) ∧
        (p - 1) / 2 < (Finset.univ.filter (fun i => p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))).card) →
    ((∃ i, 31 ∣ w i) → ∃ j : ℕ, (∃ i, 31 ^ (j + 1) ∣ w i) ∧
      7 < (Finset.univ.filter (fun i => 31 ^ j ∣ w i ∧ ¬ (31 ^ (j + 1) ∣ w i))).card) →
    (∃ i j : Fin 16, i.val + 1 = j.val ∧ j.val + 1 < 16 ∧ 15 * w j < 32 * w i) →
    (∑ S ∈ (Finset.univ : Finset (Fin 16)).powerset.erase ∅, S.gcd w) ≤ 136 ^ 15 →
    ((∃ i, w i % 23 = 0) ∨ ∀ b : Fin 23, 0 < b.val → b.val ≤ 11 →
      ∃ i, min (w i % 23) (23 - w i % 23) = b.val) →
    ∃ (i : Fin 16) (a : Fin (w i)), ∀ j,
      let d := 17 * w i; let r := ((17 * a.val + 1) * w j) % d; d ≤ 17 * r ∧ 17 * r ≤ 16 * d

theorem main : H1 → H2 →
    OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro w
  by_cases hc : Function.Injective w
  · exact @h1 w hc
  · exact @h2 w hc

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H1_R1_H3_R1
