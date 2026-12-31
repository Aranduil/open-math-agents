import OMAReductions.R_oeis_a303462_R1_H2_R3

/-!
Refine H1 at m = 10.
-/

namespace OMA.R_oeis_a303462_R1_H2_R3_H1_R1

open OMA.S_oeis_a303462

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 10 → ∃ z : ℕ, 0 < z ∧
    let b := 10^(Nat.digits 10 z).length * m + z
    ∃ u : ℕ, ∀ n : ℕ, 0 < n →
      ∃ i : ℕ, a (i+1) = (fun x => 10^(Nat.digits 10 b).length * x + b)^[n] u

def H2 : Prop :=
  ∀ m : ℕ, 10 < m → ∃ z : ℕ, 0 < z ∧
    let b := 10^(Nat.digits 10 z).length * m + z
    ∃ u : ℕ, ∀ n : ℕ, 0 < n →
      ∃ i : ℕ, a (i+1) = (fun x => 10^(Nat.digits 10 b).length * x + b)^[n] u

theorem main : H1 → H2 → OMA.R_oeis_a303462_R1_H2_R3.H1 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 10
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a303462_R1_H2_R3_H1_R1
