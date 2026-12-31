import OMAReductions.R_oeis_a358315_R1

/-!
Split H1 at r = 300.
-/

namespace OMA.R_oeis_a358315_R1_H1_R1

open OMA.S_oeis_a358315 Filter

def H1 : Prop :=
  ∀ r : ℕ, r ≤ 300 → r = 1 ∨ r = 2 →
    Tendsto
      (fun N : ℕ =>
        ((((Finset.range (N + 1)).filter (fun p : ℕ => p.Prime ∧ p % 3 = r)).filter
          (fun p : ℕ => (p : ℤ) ^ 2 ∣ (2 : ℤ) ^ p - 2)).card : ℝ) /
          (((Finset.range (N + 1)).filter (fun p : ℕ => p.Prime ∧ p % 3 = r)).card : ℝ))
      atTop (nhds 0)

def H2 : Prop :=
  ∀ r : ℕ, 300 < r → r = 1 ∨ r = 2 →
    Tendsto
      (fun N : ℕ =>
        ((((Finset.range (N + 1)).filter (fun p : ℕ => p.Prime ∧ p % 3 = r)).filter
          (fun p : ℕ => (p : ℤ) ^ 2 ∣ (2 : ℤ) ^ p - 2)).card : ℝ) /
          (((Finset.range (N + 1)).filter (fun p : ℕ => p.Prime ∧ p % 3 = r)).card : ℝ))
      atTop (nhds 0)

theorem main : H1 → H2 → OMA.R_oeis_a358315_R1.H1 := by
  intro h1 h2 r
  by_cases h : r ≤ 300
  · exact h1 r h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_oeis_a358315_R1_H1_R1
