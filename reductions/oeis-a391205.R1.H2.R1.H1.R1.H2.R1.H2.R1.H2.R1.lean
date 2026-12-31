import OMAReductions.R_oeis_a391205_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at m = 4000004000.
-/

namespace OMA.R_oeis_a391205_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.R_oeis_a391205_R1

def H1 : Prop :=
  ∀ m : ℕ, 2000002000 < m → m ≤ 4000004000 → m % 1000 ∈ ([2,102,222,502,602] : List ℕ) →
    m % 1000000 ≠ 2 →
    (∀ k, k ≤ 14 → ∀ i, i ≤ 5 → m^k / 10^i % 10 ≠ 7) →
    ∃ k, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m^k)

def H2 : Prop :=
  ∀ m : ℕ, 4000004000 < m → m % 1000 ∈ ([2,102,222,502,602] : List ℕ) →
    m % 1000000 ≠ 2 →
    (∀ k, k ≤ 14 → ∀ i, i ≤ 5 → m^k / 10^i % 10 ≠ 7) →
    ∃ k, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m^k)

theorem main : H1 → H2 → OMA.R_oeis_a391205_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 4000004000
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a391205_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
