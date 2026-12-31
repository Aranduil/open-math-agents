import OMAReductions.R_oeis_a231903_R2_H2_R1_H2_R1

/-!
Refine H2 at n = 201200.
-/

namespace OMA.R_oeis_a231903_R2_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a231903 Finset ArithmeticFunction

def H1 : Prop :=
  ∀ n : ℕ, 100600 < n → n ≤ 201200 → Even n →
    (4 : ℝ) / 5 * n <
      -(∑ d ∈ (Finset.Icc 1 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter (fun d => Nat.Coprime d n),
        (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) *
          ∑ x ∈ (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ d ∣ (n - x)),
            Real.log (x : ℝ))

def H2 : Prop :=
  ∀ n : ℕ, 201200 < n → Even n →
    (4 : ℝ) / 5 * n <
      -(∑ d ∈ (Finset.Icc 1 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter (fun d => Nat.Coprime d n),
        (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) *
          ∑ x ∈ (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ d ∣ (n - x)),
            Real.log (x : ℝ))

theorem main : H1 → H2 → OMA.R_oeis_a231903_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 201200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a231903_R2_H2_R1_H2_R1_H2_R1
