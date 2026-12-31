import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at m = 450.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Finset Function

def H1 : Prop :=
  ∀ m : ℕ, 300 < m → m ≤ 450 → 128 < m^2 → Even (m^2) → ∃ B : ℕ, ∀ i : ℕ,
    (fun n => (∑ d ∈ n.divisors, d) - 1)^[i] (m^2) ≤ B

def H2 : Prop :=
  ∀ m : ℕ, 450 < m → m ≤ 600 → 128 < m^2 → Even (m^2) → ∃ B : ℕ, ∀ i : ℕ,
    (fun n => (∑ d ∈ n.divisors, d) - 1)^[i] (m^2) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 450
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R1_H2_R1_H2_R1_H1_R1
