import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1_H2_R3_H2_R1_H1_R1

/-!
Refine H2 at K = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ K : ℕ, 150 < K → K ≤ 300 → K ≤ 300 → ∃ k : ℕ, K ≤ k ∧ ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k, p ∣ n - i →
      (2*i < p → padicValNat p (n - i) ≤ ((Icc 1 (Nat.log p (2 * (n - i)))).filter fun j => p ^ j ≤ 2 * ((n - i) % p ^ j)).card) ∧
      (p ≤ 2*i → p^2 ∣ n - i → padicValNat p (n - i) ≤ ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card))

def H2 : Prop :=
  ∀ K : ℕ, 300 < K → K ≤ 300 → ∃ k : ℕ, K ≤ k ∧ ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k, p ∣ n - i →
      (2*i < p → padicValNat p (n - i) ≤ ((Icc 1 (Nat.log p (2 * (n - i)))).filter fun j => p ^ j ≤ 2 * ((n - i) % p ^ j)).card) ∧
      (p ≤ 2*i → p^2 ∣ n - i → padicValNat p (n - i) ≤ ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1_H2_R3_H2_R1_H1_R1.H2 := by
  intro h1 h2 K hlo
  by_cases h : K ≤ 300
  · exact h1 K hlo h
  · exact h2 K (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1
