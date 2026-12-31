import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R3_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at M = 450.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R3_H1_R1_H2_R1_H1_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ M T P W i : ℕ, 300 < M → M ≤ 450 → 0 < P →
    (∀ p : ℕ, p.Prime → P < p → p ≤ P + W → ¬ p ∣ M) →
    ((Finset.range T).filter (fun t =>
      ∃ p : ℕ, p.Prime ∧ P < p ∧ p ≤ P + W ∧ p ∣ M * (t + 1) - 1 - i)).card ≤
      W * (T / P + 1)

def H2 : Prop :=
  ∀ M T P W i : ℕ, 450 < M → M ≤ 600 → 0 < P →
    (∀ p : ℕ, p.Prime → P < p → p ≤ P + W → ¬ p ∣ M) →
    ((Finset.range T).filter (fun t =>
      ∃ p : ℕ, p.Prime ∧ P < p ∧ p ≤ P + W ∧ p ∣ M * (t + 1) - 1 - i)).card ≤
      W * (T / P + 1)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R3_H1_R1_H2_R1.H1 := by
  intro h1 h2 M T P W i hlo hhi
  by_cases h : M ≤ 450
  · exact h1 M T P W i hlo h
  · exact h2 M T P W i (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R3_H1_R1_H2_R1_H1_R1
