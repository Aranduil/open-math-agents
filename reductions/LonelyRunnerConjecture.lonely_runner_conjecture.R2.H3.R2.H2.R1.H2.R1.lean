import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R2_H2_R1

-- Reduction LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R2.H2.R1.H2.R1 of step LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R2.H2.R1.H2
-- Credit: @adavidzh

open MeasureTheory Finset

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R2_H2_R1_H2_R1

open OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → k % 2 ≠ 0 → 10 ≤ k → ∀ w : Fin k → ℕ,
    (∀ i, 0 < w i) → StrictMono w →
    univ.gcd w = 1 → (∀ i : Fin k, (univ.erase i).gcd w = 1) →
    (∃ i, (k+1) ∣ w i) →
    (∃ i j : Fin k, i.val + 1 = j.val ∧ j.val + 1 < k ∧ (k-1) * w j < 2*k*w i) →
    (∑ S ∈ (univ : Finset (Fin k)).powerset.erase ∅, S.gcd w) ≤
      (Nat.choose (k + 1) 2) ^ (k - 1) →
    (¬ ∃ i j l : Fin k, i < j ∧ j < l ∧ w i + w j = w l) →
    (∀ (b a : Fin k → ℕ) (D : ℕ), D ≤ (k+1)^(2*k) →
      (∀ i, 1 ≤ b i) → (∑ i, a i) < D →
      (∀ i, 10 * (b i)^2 * (D+a i) ≤ a i * (k+1)^2) →
      (∑ e : Fin k → Fin 3, if (∑ i, (((e i).val : ℤ) - 1) * ((b i * w i : ℕ) : ℤ)) = 0
        then ((D : ℤ) - ∑ i, (a i : ℤ) * (if (e i).val = 1 then 1 else -1)) *
          (∏ i, if (e i).val = 1 then (2 : ℤ) else -1) else 0) ≤ 0 ∧
      (∀ M r : ℕ, M < D → (∀ i, a i ≤ M) → 1 ≤ r → r ≤ k+1 →
        (∀ e : Fin k → Fin 3, (∑ i, (((e i).val : ℤ) - 1) * ((b i * w i : ℕ) : ℤ)) = 0 →
          Odd (univ.filter (fun i => (e i).val ≠ 1)).card → r ≤ (univ.filter (fun i => (e i).val ≠ 1)).card) →
        (D - ∑ i, a i) * 2^r ≤ (univ.filter (fun e : Fin k → Fin 3 =>
          (∑ i, (((e i).val : ℤ) - 1) * ((b i * w i : ℕ) : ℤ)) = 0 ∧
          Odd (univ.filter (fun i => (e i).val ≠ 1)).card)).card *
          ((D - ∑ i, a i) + 2*M*r))) →
    ∃ i : Fin k, ∃ p : ℕ, p < w i ∧ ∀ j : Fin k, ∃ z : ℕ, z < w j ∧
      ((k+1)*z+1) * w i ≤ ((k+1)*p+1) * w j ∧
      ((k+1)*p+1) * w j + w i ≤ ((k+1)*(z+1)) * w i

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → k % 2 ≠ 0 → 10 ≤ k → ∀ w : Fin k → ℕ,
    (∀ i, 0 < w i) → StrictMono w →
    univ.gcd w = 1 → (∀ i : Fin k, (univ.erase i).gcd w = 1) →
    (∃ i, (k+1) ∣ w i) →
    (∃ i j : Fin k, i.val + 1 = j.val ∧ j.val + 1 < k ∧ (k-1) * w j < 2*k*w i) →
    (∑ S ∈ (univ : Finset (Fin k)).powerset.erase ∅, S.gcd w) ≤
      (Nat.choose (k + 1) 2) ^ (k - 1) →
    (¬ ∃ i j l : Fin k, i < j ∧ j < l ∧ w i + w j = w l) →
    (∀ (b a : Fin k → ℕ) (D : ℕ), D ≤ (k+1)^(2*k) →
      (∀ i, 1 ≤ b i) → (∑ i, a i) < D →
      (∀ i, 10 * (b i)^2 * (D+a i) ≤ a i * (k+1)^2) →
      (∑ e : Fin k → Fin 3, if (∑ i, (((e i).val : ℤ) - 1) * ((b i * w i : ℕ) : ℤ)) = 0
        then ((D : ℤ) - ∑ i, (a i : ℤ) * (if (e i).val = 1 then 1 else -1)) *
          (∏ i, if (e i).val = 1 then (2 : ℤ) else -1) else 0) ≤ 0 ∧
      (∀ M r : ℕ, M < D → (∀ i, a i ≤ M) → 1 ≤ r → r ≤ k+1 →
        (∀ e : Fin k → Fin 3, (∑ i, (((e i).val : ℤ) - 1) * ((b i * w i : ℕ) : ℤ)) = 0 →
          Odd (univ.filter (fun i => (e i).val ≠ 1)).card → r ≤ (univ.filter (fun i => (e i).val ≠ 1)).card) →
        (D - ∑ i, a i) * 2^r ≤ (univ.filter (fun e : Fin k → Fin 3 =>
          (∑ i, (((e i).val : ℤ) - 1) * ((b i * w i : ℕ) : ℤ)) = 0 ∧
          Odd (univ.filter (fun i => (e i).val ≠ 1)).card)).card *
          ((D - ∑ i, a i) + 2*M*r))) →
    ∃ i : Fin k, ∃ p : ℕ, p < w i ∧ ∀ j : Fin k, ∃ z : ℕ, z < w j ∧
      ((k+1)*z+1) * w i ≤ ((k+1)*p+1) * w j ∧
      ((k+1)*p+1) * w j + w i ≤ ((k+1)*(z+1)) * w i

theorem main : H1 → H2 →
    OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R2_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R2_H2_R1_H2_R1
