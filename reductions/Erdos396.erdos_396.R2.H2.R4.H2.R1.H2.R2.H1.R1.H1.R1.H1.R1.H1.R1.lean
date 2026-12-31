import OMAReductions.R_Erdos396_erdos_396_R2_H2_R4_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1

/-!
Bisect H1 band (0, 150] at w = 75.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ w : ℕ, 0 < w → w ≤ 75 → ∃ C : ℕ, 0 < C ∧ ∀ M : ℕ, w < M → ∀ N : ℕ,
    ∃ T ≥ N, T ≤ C * ((Icc 1 T).filter fun t =>
      ∀ u ∈ Ico (M*t-w) (M*t), ¬ ∃ p ∈ u.primeFactors,
        Nat.log 2 T < p ∧ ∀ d ∈ p.digits (u/p), 2*d < p).card

def H2 : Prop :=
  ∀ w : ℕ, 75 < w → w ≤ 150 → ∃ C : ℕ, 0 < C ∧ ∀ M : ℕ, w < M → ∀ N : ℕ,
    ∃ T ≥ N, T ≤ C * ((Icc 1 T).filter fun t =>
      ∀ u ∈ Ico (M*t-w) (M*t), ¬ ∃ p ∈ u.primeFactors,
        Nat.log 2 T < p ∧ ∀ d ∈ p.digits (u/p), 2*d < p).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 w hlo hhi
  by_cases h : w ≤ 75
  · exact h1 w hlo h
  · exact h2 w (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1
