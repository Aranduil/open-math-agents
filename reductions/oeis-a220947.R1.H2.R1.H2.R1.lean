import OMAReductions.R_oeis_a220947_R1_H2_R1

/-!
Split tail 100 < n at n = 400.
-/

namespace OMA.R_oeis_a220947_R1_H2_R1_H2_R1

open Polynomial Finset OMA.S_oeis_a220947 OMA.R_oeis_a220947_R1
open Polynomial
open Real

def H1 : Prop :=
  ∀ n : ℕ, 100 < n → n ≤ 400 → ¬ (Nat.Prime (Nat.fib (n + 1)) ∨
      5 * n ^ 2 * Nat.fib (n + 1) ≤
        (∏ p ∈ (Nat.fib (n + 2)).primeFactors.filter
          (fun p => 5 < p ∧ (n + 2) ∣ (p + 1) ∧ (p % 5 = 2 ∨ p % 5 = 3)), p) ^ 2) →
    (∀ G : ℤ[X], G.Monic → 0 < G.natDegree →
      G ∣ (∑ k ∈ Finset.range (n + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (n - k)) →
      3 ≤ G.natDegree ∧
      (n : ℝ) + 2 < 64 * (G.natDegree : ℝ) * ((1 + Real.sqrt 5) / 2) ^ G.natDegree ∧
      (7 ≤ G.natDegree →
        (n : ℝ) + 2 < 4 * (G.natDegree : ℝ) * ((1 + Real.sqrt 5) / 2) ^ G.natDegree)) →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ^ 2 + 12 ∧
      ¬ p ∣ Nat.fib (n + 1) ∧
      ¬ p ∣ (Nat.fib (n + 3) - 1) ∧
      ¬ p ∣ (if Even n then Nat.fib n + 1 else Nat.fib n - 1) ∧
      (p = 2 → n % 3 = 0) ∧
      (p = 3 → n % 8 = 0 ∨ n % 8 = 5) ∧
      (p = 5 → n % 5 ≠ 3 ∧ n % 5 ≠ 4) ∧
      Irreducible (f p n)

def H2 : Prop :=
  ∀ n : ℕ, 400 < n → ¬ (Nat.Prime (Nat.fib (n + 1)) ∨
      5 * n ^ 2 * Nat.fib (n + 1) ≤
        (∏ p ∈ (Nat.fib (n + 2)).primeFactors.filter
          (fun p => 5 < p ∧ (n + 2) ∣ (p + 1) ∧ (p % 5 = 2 ∨ p % 5 = 3)), p) ^ 2) →
    (∀ G : ℤ[X], G.Monic → 0 < G.natDegree →
      G ∣ (∑ k ∈ Finset.range (n + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (n - k)) →
      3 ≤ G.natDegree ∧
      (n : ℝ) + 2 < 64 * (G.natDegree : ℝ) * ((1 + Real.sqrt 5) / 2) ^ G.natDegree ∧
      (7 ≤ G.natDegree →
        (n : ℝ) + 2 < 4 * (G.natDegree : ℝ) * ((1 + Real.sqrt 5) / 2) ^ G.natDegree)) →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ^ 2 + 12 ∧
      ¬ p ∣ Nat.fib (n + 1) ∧
      ¬ p ∣ (Nat.fib (n + 3) - 1) ∧
      ¬ p ∣ (if Even n then Nat.fib n + 1 else Nat.fib n - 1) ∧
      (p = 2 → n % 3 = 0) ∧
      (p = 3 → n % 8 = 0 ∨ n % 8 = 5) ∧
      (p = 5 → n % 5 ≠ 3 ∧ n % 5 ≠ 4) ∧
      Irreducible (f p n)

theorem main : H1 → H2 → OMA.R_oeis_a220947_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 400
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a220947_R1_H2_R1_H2_R1
