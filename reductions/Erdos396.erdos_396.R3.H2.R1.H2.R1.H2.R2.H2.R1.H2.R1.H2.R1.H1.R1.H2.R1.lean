import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at k = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → k ≤ 300 → ∃ E : ℕ, 0 < E ∧ ∀ B : ℕ, 2 * k + 2 ≤ B → ∃ T1 : ℕ, ∀ T : ℕ, T1 ≤ T →
    ((Finset.range T).filter (fun t =>
      ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ (B.factorial ^ (k + 1) * (t + 1) - 1) - i →
        p * p ≤ 2 * (B.factorial ^ (k + 1) * (t + 1) - 1))).card ≤
    E * ((Finset.range T).filter (fun t =>
      ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ (B.factorial ^ (k + 1) * (t + 1) - 1) - i →
        ∃ r : ℕ, p ≤ 2 * ((((B.factorial ^ (k + 1) * (t + 1) - 1) / p ^ r) % p)))).card

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 300 → ∃ E : ℕ, 0 < E ∧ ∀ B : ℕ, 2 * k + 2 ≤ B → ∃ T1 : ℕ, ∀ T : ℕ, T1 ≤ T →
    ((Finset.range T).filter (fun t =>
      ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ (B.factorial ^ (k + 1) * (t + 1) - 1) - i →
        p * p ≤ 2 * (B.factorial ^ (k + 1) * (t + 1) - 1))).card ≤
    E * ((Finset.range T).filter (fun t =>
      ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ (B.factorial ^ (k + 1) * (t + 1) - 1) - i →
        ∃ r : ℕ, p ≤ 2 * ((((B.factorial ^ (k + 1) * (t + 1) - 1) / p ^ r) % p)))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 300
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
