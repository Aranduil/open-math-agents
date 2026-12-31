import OMAReductions.R_oeis_a303462_R1_H2_R3

/-!
Refine H2 at u = 10.
-/

namespace OMA.R_oeis_a303462_R1_H2_R3_H2_R1

open OMA.S_oeis_a303462

def H1 : Prop :=
  ∀ u b : ℕ, 0 < u → u ≤ 10 → u < b →
    let T : ℕ → ℕ := fun x => 10^(Nat.digits 10 b).length * x + b
    (∃ k : ℕ → ℕ, StrictMono k ∧ ∀ n, a (k n+1) = T^[n] u) →
    ∃ n : ℕ, 0 < n ∧ ∃ y < u, ∃ i : ℕ, a (i+1) = T^[n] y

def H2 : Prop :=
  ∀ u b : ℕ, 10 < u → u < b →
    let T : ℕ → ℕ := fun x => 10^(Nat.digits 10 b).length * x + b
    (∃ k : ℕ → ℕ, StrictMono k ∧ ∀ n, a (k n+1) = T^[n] u) →
    ∃ n : ℕ, 0 < n ∧ ∃ y < u, ∃ i : ℕ, a (i+1) = T^[n] y

theorem main : H1 → H2 → OMA.R_oeis_a303462_R1_H2_R3.H2 := by
  intro h1 h2 u b hlo
  by_cases h : u ≤ 10
  · exact h1 u b hlo h
  · exact h2 u b (Nat.lt_of_not_ge h)

end OMA.R_oeis_a303462_R1_H2_R3_H2_R1
