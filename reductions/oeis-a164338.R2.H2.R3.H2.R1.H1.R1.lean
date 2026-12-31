import OMAReductions.R_oeis_a164338_R2_H2_R3_H2_R1

/-!
Refine H1 at z = 10.
-/

namespace OMA.R_oeis_a164338_R2_H2_R3_H2_R1_H1_R1

open OMA.S_oeis_a164338
open OMA.R_oeis_a164338_R2_H2_R3

def H1 : Prop :=
  ∀ z k : ℕ, 0 < z → z ≤ 10 → (Nat.digits 10 z).Pairwise (· ≥ ·) → (∀ d ∈ Nat.digits 10 z, 0 < d) →
    241 ≤ (Nat.digits 10 z).length →
    (Nat.digits 10 z).sum = 3 * (Nat.digits 10 z).length + 1 →
    (∀ i : ℕ, i < k →
      let x := (rats^[2 * i]) z
      241 ≤ (Nat.digits 10 x).length ∧
      (Nat.digits 10 (rats x)).length = (Nat.digits 10 x).length ∧
      (Nat.digits 10 (rats (rats x))).length = (Nat.digits 10 x).length + 1 ∧
      (¬ ∃ m : ℕ, x = Nat.ofDigits 10 ([4, 4, 4, 4] ++ List.replicate (m + 2) 3 ++ [2, 1])) ∧
      (Nat.digits 10 (rats x)).sum = 2 * (Nat.digits 10 x).sum ∧
      (Nat.digits 10 (rats (rats x))).sum + 9 * (Nat.digits 10 x).length =
        2 * (Nat.digits 10 (rats x)).sum) →
    k ≤ Nat.log 4 (Nat.digits 10 z).length + 5

def H2 : Prop :=
  ∀ z k : ℕ, 10 < z → (Nat.digits 10 z).Pairwise (· ≥ ·) → (∀ d ∈ Nat.digits 10 z, 0 < d) →
    241 ≤ (Nat.digits 10 z).length →
    (Nat.digits 10 z).sum = 3 * (Nat.digits 10 z).length + 1 →
    (∀ i : ℕ, i < k →
      let x := (rats^[2 * i]) z
      241 ≤ (Nat.digits 10 x).length ∧
      (Nat.digits 10 (rats x)).length = (Nat.digits 10 x).length ∧
      (Nat.digits 10 (rats (rats x))).length = (Nat.digits 10 x).length + 1 ∧
      (¬ ∃ m : ℕ, x = Nat.ofDigits 10 ([4, 4, 4, 4] ++ List.replicate (m + 2) 3 ++ [2, 1])) ∧
      (Nat.digits 10 (rats x)).sum = 2 * (Nat.digits 10 x).sum ∧
      (Nat.digits 10 (rats (rats x))).sum + 9 * (Nat.digits 10 x).length =
        2 * (Nat.digits 10 (rats x)).sum) →
    k ≤ Nat.log 4 (Nat.digits 10 z).length + 5

theorem main : H1 → H2 → OMA.R_oeis_a164338_R2_H2_R3_H2_R1.H1 := by
  intro h1 h2 z k hlo
  by_cases h : z ≤ 10
  · exact h1 z k hlo h
  · exact h2 z k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a164338_R2_H2_R3_H2_R1_H1_R1
