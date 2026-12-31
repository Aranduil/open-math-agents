import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R2_H3_R2_H2_R1_H2_R1

/-!
Refine H2 at k = 1268.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R2_H3_R2_H2_R1_H2_R1_H2_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, 634 < k → k ≤ 1268 → (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ B T : ℕ, 2 * k + 4 ≤ B ∧
      (k + 2) * (T / B + Nat.sqrt (B.factorial ^ (k + 2) * T) + 1) <
        ((Finset.range T).filter (fun t =>
          ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k + 1,
            p ∣ (B.factorial ^ (k + 2) * (t + 1) - 1) - i →
            ∃ r : ℕ, p ≤ 2 * (((((B.factorial ^ (k + 2) * (t + 1) - 1) - i) / p ^ r) % p)))).card

def H2 : Prop :=
  ∀ k : ℕ, 1268 < k → (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ B T : ℕ, 2 * k + 4 ≤ B ∧
      (k + 2) * (T / B + Nat.sqrt (B.factorial ^ (k + 2) * T) + 1) <
        ((Finset.range T).filter (fun t =>
          ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k + 1,
            p ∣ (B.factorial ^ (k + 2) * (t + 1) - 1) - i →
            ∃ r : ℕ, p ≤ 2 * (((((B.factorial ^ (k + 2) * (t + 1) - 1) - i) / p ^ r) % p)))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R2_H3_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1268
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R2_H3_R2_H2_R1_H2_R1_H2_R1
