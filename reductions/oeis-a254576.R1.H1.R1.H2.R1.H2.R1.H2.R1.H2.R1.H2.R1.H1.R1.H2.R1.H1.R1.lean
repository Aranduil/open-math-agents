import OMAReductions.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-!
Bisect H1 at r = 150.
-/

namespace OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

open Nat

def H1 : Prop :=
  ∀ r m n : ℕ, r ≤ 150 → r.Prime → ¬ r ∣ m → r * m = n →
    n ≠ 0 → Squarefree n → n % 96 = 95 → ¬ 3 ∣ n → ¬ 5 ∣ n →
    845 ≤ (n.primeFactors.filter (fun q => 541 < q)).card →
    13 ∈ n.primeFactors →
    (∀ a ∈ n.primeFactors, ∀ b ∈ n.primeFactors, b % a ≠ 1) →
    n + 1 = 3 * n.totient →
    3 ≤ 3 * m.totient - m → False

def H2 : Prop :=
  ∀ r m n : ℕ, 150 < r → r ≤ 300 → r.Prime → ¬ r ∣ m → r * m = n →
    n ≠ 0 → Squarefree n → n % 96 = 95 → ¬ 3 ∣ n → ¬ 5 ∣ n →
    845 ≤ (n.primeFactors.filter (fun q => 541 < q)).card →
    13 ∈ n.primeFactors →
    (∀ a ∈ n.primeFactors, ∀ b ∈ n.primeFactors, b % a ≠ 1) →
    n + 1 = 3 * n.totient →
    3 ≤ 3 * m.totient - m → False

theorem main : H1 → H2 → OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 r m n hhi
  by_cases h : r ≤ 150
  · exact h1 r m n h
  · exact h2 r m n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
