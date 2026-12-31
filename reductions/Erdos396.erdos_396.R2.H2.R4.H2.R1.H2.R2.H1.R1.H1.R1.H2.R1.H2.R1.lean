import OMAReductions.R_Erdos396_erdos_396_R2_H2_R4_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at w = 1200.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ w : ℕ, 600 < w → w ≤ 1200 → ∃ C : ℕ, 0 < C ∧ ∀ M : ℕ, w < M → ∀ N : ℕ,
    ∃ T ≥ N, T ≤ C * ((Icc 1 T).filter fun t =>
      ∀ u ∈ Ico (M*t-w) (M*t), ¬ ∃ p ∈ u.primeFactors,
        Nat.log 2 T < p ∧ ∀ d ∈ p.digits (u/p), 2*d < p).card

def H2 : Prop :=
  ∀ w : ℕ, 1200 < w → ∃ C : ℕ, 0 < C ∧ ∀ M : ℕ, w < M → ∀ N : ℕ,
    ∃ T ≥ N, T ≤ C * ((Icc 1 T).filter fun t =>
      ∀ u ∈ Ico (M*t-w) (M*t), ¬ ∃ p ∈ u.primeFactors,
        Nat.log 2 T < p ∧ ∀ d ∈ p.digits (u/p), 2*d < p).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 w hlo
  by_cases h : w ≤ 1200
  · exact h1 w hlo h
  · exact h2 w (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R1
