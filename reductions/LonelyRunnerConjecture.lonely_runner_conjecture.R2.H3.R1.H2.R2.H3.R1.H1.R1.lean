import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H2_R2_H3_R1

-- Reduction LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H2.R2.H3.R1.H1.R1 of step LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H2.R2.H3.R1.H1
-- Credit: @adavidzh


namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H2_R2_H3_R1_H1_R1

open Finset
open scoped Classical
open scoped Classical in

/-- First half. -/
def H1 : Prop :=
  ∀ (k m : ℕ), k % 2 = 0 → k ≤ 300 → 52 ≤ k → Nat.Prime (k + 1) → k / 2 + 2 ≤ m → m ≤ k - 2 → ∀ (u : Fin m → ℕ),
    (∀ a : Fin m, 0 < u a) →
    StrictMono u →
    k / 2 + 1 ≤ (Finset.univ.filter (fun a : Fin m => ¬ ((k + 1) ∣ u a))).card →
    (∃ a_hi : Fin m, (k + 1) ∣ u a_hi) →
    (∀ d : ℕ, 2 ≤ d → d ≤ k + 1 → ∃ a : Fin m, d ∣ u a) →
    (∀ q : ℕ, Nat.Prime q → 2 * q < k + 1 →
      ∃ r : ℕ, (∃ a_hi : Fin m, q ^ (r + 1) ∣ u a_hi) ∧
        q ≤ (Finset.univ.filter (fun a : Fin m => q ^ r ∣ u a ∧ ¬ (q ^ (r + 1) ∣ u a))).card) →
    (∀ θ : ℝ, 0 ≤ θ →
      (∀ a : Fin m, (k + 1) ∣ u a →
        dist ((θ * ((u a / (k + 1) : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ)) →
      k - (Finset.univ.filter (fun a : Fin m => ¬ ((k + 1) ∣ u a))).card ≤
        (Finset.univ.filter (fun a : Fin m => ¬ ((k + 1) ∣ u a) ∧ (1 : ℝ) ≤ θ * (u a : ℝ))).card) →
    (∀ q c : ℕ, 2 ≤ q → ¬ ((k + 1) ∣ q) →
      (∀ a : Fin m, (k + 1) ∣ u a →
        dist (((c : ℝ) / (q : ℝ) * ((u a / (k + 1) : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ)) →
      k / 2 ≤ (Finset.univ.filter (fun a : Fin m => ¬ ((k + 1) ∣ u a) ∧ ¬ (q ∣ c * u a))).card) →
    (∃ r : ℕ, (k + 1) ^ 2 < 11 * (m + r * 4 ^ r) ∧
      ∃ c : Fin r → Fin m → ℤ, (∀ b i, -1 ≤ c b i ∧ c b i ≤ 1) ∧
        (∀ b, ∑ i, c b i * (u i : ℤ) = 0 ∧ Odd (∑ i, c b i)) ∧
        ∀ x : Fin r → ℤ, (∀ i, ∑ b, x b * c b i = 0) → ∀ b, x b = 0) →
    ∃ t : ℝ, t ≥ 0 ∧ ∀ a : Fin m, dist ((t * (u a : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (k m : ℕ), k % 2 ≠ 0 → k ≤ 300 → 52 ≤ k → Nat.Prime (k + 1) → k / 2 + 2 ≤ m → m ≤ k - 2 → ∀ (u : Fin m → ℕ),
    (∀ a : Fin m, 0 < u a) →
    StrictMono u →
    k / 2 + 1 ≤ (Finset.univ.filter (fun a : Fin m => ¬ ((k + 1) ∣ u a))).card →
    (∃ a_hi : Fin m, (k + 1) ∣ u a_hi) →
    (∀ d : ℕ, 2 ≤ d → d ≤ k + 1 → ∃ a : Fin m, d ∣ u a) →
    (∀ q : ℕ, Nat.Prime q → 2 * q < k + 1 →
      ∃ r : ℕ, (∃ a_hi : Fin m, q ^ (r + 1) ∣ u a_hi) ∧
        q ≤ (Finset.univ.filter (fun a : Fin m => q ^ r ∣ u a ∧ ¬ (q ^ (r + 1) ∣ u a))).card) →
    (∀ θ : ℝ, 0 ≤ θ →
      (∀ a : Fin m, (k + 1) ∣ u a →
        dist ((θ * ((u a / (k + 1) : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ)) →
      k - (Finset.univ.filter (fun a : Fin m => ¬ ((k + 1) ∣ u a))).card ≤
        (Finset.univ.filter (fun a : Fin m => ¬ ((k + 1) ∣ u a) ∧ (1 : ℝ) ≤ θ * (u a : ℝ))).card) →
    (∀ q c : ℕ, 2 ≤ q → ¬ ((k + 1) ∣ q) →
      (∀ a : Fin m, (k + 1) ∣ u a →
        dist (((c : ℝ) / (q : ℝ) * ((u a / (k + 1) : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ)) →
      k / 2 ≤ (Finset.univ.filter (fun a : Fin m => ¬ ((k + 1) ∣ u a) ∧ ¬ (q ∣ c * u a))).card) →
    (∃ r : ℕ, (k + 1) ^ 2 < 11 * (m + r * 4 ^ r) ∧
      ∃ c : Fin r → Fin m → ℤ, (∀ b i, -1 ≤ c b i ∧ c b i ≤ 1) ∧
        (∀ b, ∑ i, c b i * (u i : ℤ) = 0 ∧ Odd (∑ i, c b i)) ∧
        ∀ x : Fin r → ℤ, (∀ i, ∑ b, x b * c b i = 0) → ∀ b, x b = 0) →
    ∃ t : ℝ, t ≥ 0 ∧ ∀ a : Fin m, dist ((t * (u a : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ)

theorem main : H1 → H2 →
    OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H2_R2_H3_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k m
  by_cases hc : k % 2 = 0
  · exact @h1 k m hc
  · exact @h2 k m hc

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H2_R2_H3_R1_H1_R1
