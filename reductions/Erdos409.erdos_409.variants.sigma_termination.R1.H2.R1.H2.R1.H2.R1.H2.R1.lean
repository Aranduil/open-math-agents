import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at m = 1200.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset Function

def H1 : Prop :=
  ∀ m : ℕ, 600 < m → m ≤ 1200 → 128 < m^2 → Even (m^2) → ∃ B : ℕ, ∀ i : ℕ,
    (fun n => (∑ d ∈ n.divisors, d) - 1)^[i] (m^2) ≤ B

def H2 : Prop :=
  ∀ m : ℕ, 1200 < m → 128 < m^2 → Even (m^2) → ∃ B : ℕ, ∀ i : ℕ,
    (fun n => (∑ d ∈ n.divisors, d) - 1)^[i] (m^2) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 1200
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R1_H2_R1_H2_R1_H2_R1
