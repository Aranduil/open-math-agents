import OMAReductions.R_oeis_a164338_R2_H2_R1_H1_R1

/-!
Refine H3 at n = 10.
-/

namespace OMA.R_oeis_a164338_R2_H2_R1_H1_R1_H3_R1

open OMA.S_oeis_a164338
open OMA.R_oeis_a164338_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 10 → (Nat.digits 10 n).Pairwise (· ≥ ·) → (∀ d ∈ Nat.digits 10 n, 0 < d) →
    n % 9 = 1 →
    (∀ B : ℕ, ∃ J : ℕ, ∀ j ≥ J, B ≤ (Nat.digits 10 ((rats^[j]) n)).length) →
    ∃ s k : ℕ,
      let y := fun i : ℕ => (rats^[s + 2 * i]) n
      let D := Nat.digits 10
      let L := fun i => (D (y i)).length
      (∀ i, i ≤ k →
        2 * (D (y i)).countP (fun d => decide (d < 3)) ≤ L i ∧
        2 * (D (y i)).countP (fun d => decide (3 < d)) ≤ L i) ∧
      (∀ i, i < k →
        2 * (D (rats (y i))).countP (fun d => decide (d < 6)) ≤ (D (rats (y i))).length ∧
        2 * (D (rats (y i))).countP (fun d => decide (6 < d)) ≤ (D (rats (y i))).length) ∧
      4 ^ (L 0 + 4) * (6 * L k) < 4 ^ L k

def H2 : Prop :=
  ∀ n : ℕ, 10 < n → (Nat.digits 10 n).Pairwise (· ≥ ·) → (∀ d ∈ Nat.digits 10 n, 0 < d) →
    n % 9 = 1 →
    (∀ B : ℕ, ∃ J : ℕ, ∀ j ≥ J, B ≤ (Nat.digits 10 ((rats^[j]) n)).length) →
    ∃ s k : ℕ,
      let y := fun i : ℕ => (rats^[s + 2 * i]) n
      let D := Nat.digits 10
      let L := fun i => (D (y i)).length
      (∀ i, i ≤ k →
        2 * (D (y i)).countP (fun d => decide (d < 3)) ≤ L i ∧
        2 * (D (y i)).countP (fun d => decide (3 < d)) ≤ L i) ∧
      (∀ i, i < k →
        2 * (D (rats (y i))).countP (fun d => decide (d < 6)) ≤ (D (rats (y i))).length ∧
        2 * (D (rats (y i))).countP (fun d => decide (6 < d)) ≤ (D (rats (y i))).length) ∧
      4 ^ (L 0 + 4) * (6 * L k) < 4 ^ L k

theorem main : H1 → H2 → OMA.R_oeis_a164338_R2_H2_R1_H1_R1.H3 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 10
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a164338_R2_H2_R1_H1_R1_H3_R1
