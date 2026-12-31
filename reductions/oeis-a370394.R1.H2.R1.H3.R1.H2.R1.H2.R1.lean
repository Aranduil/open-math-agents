import OMAReductions.R_oeis_a370394_R1_H2_R1_H3_R1_H2_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_oeis_a370394_R1_H2_R1_H3_R1_H2_R1_H2_R1

open OMA.S_oeis_a370394

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → n % 486 = 405 → (n / 486) % 729 ∈ ([91, 103, 109, 133, 316, 366, 532, 559, 640, 659, 667, 721] : List ℕ) →
    ∃ k : ℕ, f^[k] n < n

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → n % 486 = 405 → (n / 486) % 729 ∈ ([91, 103, 109, 133, 316, 366, 532, 559, 640, 659, 667, 721] : List ℕ) →
    ∃ k : ℕ, f^[k] n < n

theorem main : H1 → H2 → OMA.R_oeis_a370394_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a370394_R1_H2_R1_H3_R1_H2_R1_H2_R1
