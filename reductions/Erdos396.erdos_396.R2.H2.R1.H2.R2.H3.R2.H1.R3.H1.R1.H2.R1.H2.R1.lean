import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R3_H1_R1_H2_R1

/-!
Refine H2 at M = 1200.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R3_H1_R1_H2_R1_H2_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ M T P W i : ℕ, 600 < M → M ≤ 1200 → 0 < P →
    (∀ p : ℕ, p.Prime → P < p → p ≤ P + W → ¬ p ∣ M) →
    ((Finset.range T).filter (fun t =>
      ∃ p : ℕ, p.Prime ∧ P < p ∧ p ≤ P + W ∧ p ∣ M * (t + 1) - 1 - i)).card ≤
      W * (T / P + 1)

def H2 : Prop :=
  ∀ M T P W i : ℕ, 1200 < M → 0 < P →
    (∀ p : ℕ, p.Prime → P < p → p ≤ P + W → ¬ p ∣ M) →
    ((Finset.range T).filter (fun t =>
      ∃ p : ℕ, p.Prime ∧ P < p ∧ p ≤ P + W ∧ p ∣ M * (t + 1) - 1 - i)).card ≤
      W * (T / P + 1)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R3_H1_R1_H2_R1.H2 := by
  intro h1 h2 M T P W i hlo
  by_cases h : M ≤ 1200
  · exact h1 M T P W i hlo h
  · exact h2 M T P W i (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R3_H1_R1_H2_R1_H2_R1
