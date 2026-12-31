import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R2_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 1220.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 610 < k → k ≤ 1220 → ∃ n : ℕ, k < n ∧
    Nat.factorial (2 * k) ^ (k + 1) ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      let v := padicValNat p (n - i)
      let cofactor := (n - i) / p ^ v
      v ≤ ((Ico 1 (Nat.log p cofactor + 2)).filter
        (fun j => p ≤ 2 * ((cofactor / p ^ (j - 1)) % p))).card

def H2 : Prop :=
  ∀ k : ℕ, 1220 < k → ∃ n : ℕ, k < n ∧
    Nat.factorial (2 * k) ^ (k + 1) ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      let v := padicValNat p (n - i)
      let cofactor := (n - i) / p ^ v
      v ≤ ((Ico 1 (Nat.log p cofactor + 2)).filter
        (fun j => p ≤ 2 * ((cofactor / p ^ (j - 1)) % p))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1220
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
