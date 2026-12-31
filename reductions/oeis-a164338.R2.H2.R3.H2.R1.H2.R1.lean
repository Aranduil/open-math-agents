import OMAReductions.R_oeis_a164338_R2_H2_R3_H2_R1

/-!
Refine H2 at y = 10.
-/

namespace OMA.R_oeis_a164338_R2_H2_R3_H2_R1_H2_R1

open OMA.S_oeis_a164338
open OMA.R_oeis_a164338_R2_H2_R3

def H1 : Prop :=
  ∀ y k : ℕ, 0 < y → y ≤ 10 → (Nat.digits 10 y).Pairwise (· ≥ ·) → (∀ d ∈ Nat.digits 10 y, 0 < d) →
    241 ≤ (Nat.digits 10 y).length →
    (∀ i : ℕ, i < k →
      let x := (rats^[2 * i]) y
      241 ≤ (Nat.digits 10 x).length ∧
      (Nat.digits 10 (rats x)).length = (Nat.digits 10 x).length ∧
      (Nat.digits 10 (rats (rats x))).length = (Nat.digits 10 x).length + 1 ∧
      ¬ ∃ m : ℕ, x = Nat.ofDigits 10 ([4, 4, 4, 4] ++ List.replicate (m + 2) 3 ++ [2, 1])) →
    ∃ a1 b1 a2 b2 : ℕ,
      a1 ≤ b1 ∧ b1 ≤ k ∧ a2 ≤ b2 ∧ b2 ≤ k ∧
      (∀ i : ℕ, a1 ≤ i → i < b1 →
        let x := (rats^[2 * i]) y
        (Nat.digits 10 (rats x)).sum = 2 * (Nat.digits 10 x).sum ∧
        (Nat.digits 10 (rats (rats x))).sum + 9 * (Nat.digits 10 x).length =
          2 * (Nat.digits 10 (rats x)).sum) ∧
      (∀ i : ℕ, a2 ≤ i → i < b2 →
        let x := (rats^[2 * i]) y
        (Nat.digits 10 (rats x)).sum = 2 * (Nat.digits 10 x).sum ∧
        (Nat.digits 10 (rats (rats x))).sum + 9 * (Nat.digits 10 x).length =
          2 * (Nat.digits 10 (rats x)).sum) ∧
      k ≤ (b1 - a1) + (b2 - a2) + 10

def H2 : Prop :=
  ∀ y k : ℕ, 10 < y → (Nat.digits 10 y).Pairwise (· ≥ ·) → (∀ d ∈ Nat.digits 10 y, 0 < d) →
    241 ≤ (Nat.digits 10 y).length →
    (∀ i : ℕ, i < k →
      let x := (rats^[2 * i]) y
      241 ≤ (Nat.digits 10 x).length ∧
      (Nat.digits 10 (rats x)).length = (Nat.digits 10 x).length ∧
      (Nat.digits 10 (rats (rats x))).length = (Nat.digits 10 x).length + 1 ∧
      ¬ ∃ m : ℕ, x = Nat.ofDigits 10 ([4, 4, 4, 4] ++ List.replicate (m + 2) 3 ++ [2, 1])) →
    ∃ a1 b1 a2 b2 : ℕ,
      a1 ≤ b1 ∧ b1 ≤ k ∧ a2 ≤ b2 ∧ b2 ≤ k ∧
      (∀ i : ℕ, a1 ≤ i → i < b1 →
        let x := (rats^[2 * i]) y
        (Nat.digits 10 (rats x)).sum = 2 * (Nat.digits 10 x).sum ∧
        (Nat.digits 10 (rats (rats x))).sum + 9 * (Nat.digits 10 x).length =
          2 * (Nat.digits 10 (rats x)).sum) ∧
      (∀ i : ℕ, a2 ≤ i → i < b2 →
        let x := (rats^[2 * i]) y
        (Nat.digits 10 (rats x)).sum = 2 * (Nat.digits 10 x).sum ∧
        (Nat.digits 10 (rats (rats x))).sum + 9 * (Nat.digits 10 x).length =
          2 * (Nat.digits 10 (rats x)).sum) ∧
      k ≤ (b1 - a1) + (b2 - a2) + 10

theorem main : H1 → H2 → OMA.R_oeis_a164338_R2_H2_R3_H2_R1.H2 := by
  intro h1 h2 y k hlo
  by_cases h : y ≤ 10
  · exact h1 y k hlo h
  · exact h2 y k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a164338_R2_H2_R3_H2_R1_H2_R1
