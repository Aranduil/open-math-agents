import OMAReductions.R_oeis_a358315_R1_H2_R1

/-!
Bisect H1 band [1, 301] at r = 151.
-/

namespace OMA.R_oeis_a358315_R1_H2_R1_H1_R1

open OMA.S_oeis_a358315 Filter

def H1 : Prop :=
  ∀ r : ℕ, 1 ≤ r → r ≤ 151 → Tendsto
      (fun N : ℕ =>
        (∑ p ∈ (Finset.range (N + 1)).filter (fun p : ℕ => p.Prime ∧ p % 3 = 1),
          ((((Finset.Icc 1 (p - 2)).filter (fun x : ℕ =>
            (p : ℤ) ^ 2 ∣ ((x : ℤ) + 1) ^ p - (x : ℤ) ^ p - 1 ∧
              ¬ (p : ℤ) ∣ (x : ℤ) ^ 2 + (x : ℤ) + 1 ∧
              x ≠ 1 ∧ x ≠ p - 2 ∧ (2 * x + 1) % p ≠ 0)).card / 6).choose r : ℝ)) /
          (((Finset.range (N + 1)).filter (fun p : ℕ => p.Prime ∧ p % 3 = 1)).card : ℝ))
      atTop (nhds ((1 / 6 : ℝ) ^ r / (r.factorial : ℝ)))

def H2 : Prop :=
  ∀ r : ℕ, 151 < r → r ≤ 301 → Tendsto
      (fun N : ℕ =>
        (∑ p ∈ (Finset.range (N + 1)).filter (fun p : ℕ => p.Prime ∧ p % 3 = 1),
          ((((Finset.Icc 1 (p - 2)).filter (fun x : ℕ =>
            (p : ℤ) ^ 2 ∣ ((x : ℤ) + 1) ^ p - (x : ℤ) ^ p - 1 ∧
              ¬ (p : ℤ) ∣ (x : ℤ) ^ 2 + (x : ℤ) + 1 ∧
              x ≠ 1 ∧ x ≠ p - 2 ∧ (2 * x + 1) % p ≠ 0)).card / 6).choose r : ℝ)) /
          (((Finset.range (N + 1)).filter (fun p : ℕ => p.Prime ∧ p % 3 = 1)).card : ℝ))
      atTop (nhds ((1 / 6 : ℝ) ^ r / (r.factorial : ℝ)))

theorem main : H1 → H2 → OMA.R_oeis_a358315_R1_H2_R1.H1 := by
  intro h1 h2 r hlo hhi
  by_cases h : r ≤ 151
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a358315_R1_H2_R1_H1_R1
