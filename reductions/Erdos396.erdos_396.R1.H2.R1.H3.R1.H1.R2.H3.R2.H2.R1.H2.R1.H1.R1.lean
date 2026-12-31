import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R2_H3_R2_H2_R1_H2_R1

/-!
Bisect H1 band (317, 634] at k = 475.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R2_H3_R2_H2_R1_H2_R1_H1_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, 317 < k → k ≤ 475 → (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ B T : ℕ, 2 * k + 4 ≤ B ∧
      (k + 2) * (T / B + Nat.sqrt (B.factorial ^ (k + 2) * T) + 1) <
        ((Finset.range T).filter (fun t =>
          ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k + 1,
            p ∣ (B.factorial ^ (k + 2) * (t + 1) - 1) - i →
            ∃ r : ℕ, p ≤ 2 * (((((B.factorial ^ (k + 2) * (t + 1) - 1) - i) / p ^ r) % p)))).card

def H2 : Prop :=
  ∀ k : ℕ, 475 < k → k ≤ 634 → (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ B T : ℕ, 2 * k + 4 ≤ B ∧
      (k + 2) * (T / B + Nat.sqrt (B.factorial ^ (k + 2) * T) + 1) <
        ((Finset.range T).filter (fun t =>
          ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k + 1,
            p ∣ (B.factorial ^ (k + 2) * (t + 1) - 1) - i →
            ∃ r : ℕ, p ≤ 2 * (((((B.factorial ^ (k + 2) * (t + 1) - 1) - i) / p ^ r) % p)))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R2_H3_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 475
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R2_H3_R2_H2_R1_H2_R1_H1_R1
