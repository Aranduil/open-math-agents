import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1

/-!
Bisect H1 band (305, 610] at k = 457.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 305 < k → k ≤ 457 → ∃ t n : ℕ, n + 1 = t * Nat.factorial (k + 1) ^ (k + 1) ∧ k + 1 ≤ n ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k →
      padicValNat p (n - i) ≤
        ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      padicValNat p (n - i) ≤
        ∑ j ∈ Icc 1 (Nat.log p (2 * ((n - i) / p ^ padicValNat p (n - i)))),
          ((2 * ((n - i) / p ^ padicValNat p (n - i))) / p ^ j -
            2 * (((n - i) / p ^ padicValNat p (n - i)) / p ^ j)))

def H2 : Prop :=
  ∀ k : ℕ, 457 < k → k ≤ 610 → ∃ t n : ℕ, n + 1 = t * Nat.factorial (k + 1) ^ (k + 1) ∧ k + 1 ≤ n ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k →
      padicValNat p (n - i) ≤
        ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      padicValNat p (n - i) ≤
        ∑ j ∈ Icc 1 (Nat.log p (2 * ((n - i) / p ^ padicValNat p (n - i)))),
          ((2 * ((n - i) / p ^ padicValNat p (n - i))) / p ^ j -
            2 * (((n - i) / p ^ padicValNat p (n - i)) / p ^ j)))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 457
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H1_R1
