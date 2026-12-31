import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R2_H3_R2_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at k = 450.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R2_H3_R2_H2_R1_H2_R1_H1_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 450 → ∃ B T : ℕ, 2 * k + 2 ≤ B ∧
    (k + 1) * (T / B + Nat.sqrt (B.factorial ^ (k + 1) * T) + 1) <
      ((Finset.range T).filter (fun t =>
        ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
          p ∣ (B.factorial ^ (k + 1) * (t + 1) - 1) - i →
          ∃ r : ℕ, p ≤ 2 * (((B.factorial ^ (k + 1) * (t + 1) - 1) / p ^ r) % p))).card

def H2 : Prop :=
  ∀ k : ℕ, 450 < k → k ≤ 600 → ∃ B T : ℕ, 2 * k + 2 ≤ B ∧
    (k + 1) * (T / B + Nat.sqrt (B.factorial ^ (k + 1) * T) + 1) <
      ((Finset.range T).filter (fun t =>
        ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
          p ∣ (B.factorial ^ (k + 1) * (t + 1) - 1) - i →
          ∃ r : ℕ, p ≤ 2 * (((B.factorial ^ (k + 1) * (t + 1) - 1) / p ^ r) % p))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R2_H3_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 450
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R2_H3_R2_H2_R1_H2_R1_H1_R1
