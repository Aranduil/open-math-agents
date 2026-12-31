import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1

-- Reduction CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1 of step CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (b : ℕ → Bool) (o e c : ℕ → ℕ), n % 2 = 0 → 100000 ≤ n →
    n % 8192 ∈ ([2767, 2811, 2847, 2919, 2927, 2943, 3007, 3071, 3239, 3279, 3355, 3375, 3615, 3791, 3871, 3943, 3951, 4031, 4095, 4263, 4303, 4319] : List ℕ) →
    Nat.testBit 0x5c500c5c5c504c4c4c5040505c504c5c7141313131410141714131717140317155dbdbdb5dd8dddf5d5b1fdf5ddbdfdffffffffffffffffffffffffffffffeff28062e2e282626262820282e28262e2ec5c500c5c5c504c4c4c5040505c504c5fffffffffffffffffffffffffbffffffc4c5040505c504c5c5c500c5c5c504c47d756c7f7d776f7f7d576f6f6d776377c4c4c5040505c504c5c5c500c5c5c504c5c5c500c5c5c504c4c4c5040505c504b1bbbebab63fbebbb7bfbeabb7b7b6bb1417141317171403171714131313141098a080a0b8a098b8b8a018b8b8a09898ffffffbfbf9fffafffffffbbffffffbf5ddbdfdf55dbdbdb5dd8dddf5d5b1fdfddffffffdfffffffdfdfcfffd7ffffff4c4c4c5040505c504c5c5c500c5c5c50bbbebab63fbebbb7bfbeabb7b7b6bbb16262820282e28262e2e28062e2e28262ad8fefaeedefefaaedededaeec6eefaee2e28062e2e282626262820282e28262 (128 * ([2767, 2811, 2847, 2919, 2927, 2943, 3007, 3071, 3239, 3279, 3355, 3375, 3615, 3791, 3871, 3943, 3951, 4031, 4095, 4263, 4303, 4319] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
    2510 ≤ k → 971 ≤ o k → 1539 ≤ e k →
    1054 * o k < 665 * e k → 306 * e k < 485 * o k →
    o 0 = 0 → e 0 = 0 → c 0 = 0 →
    (∀ i < k, o (i + 1) = o i + (if b i then 1 else 0) ∧
      e (i + 1) = e i + (if b i then 0 else 1) ∧
      c (i + 1) = if b i then 3 * c i + 2 ^ e i else c i) →
    (∀ i ≤ k, let z := 3 ^ o i * n + c i
      2 ^ e i ∣ z ∧ n ≤ z / 2 ^ e i) →
    (∀ i < k, b i = decide (((3 ^ o i * n + c i) / 2 ^ e i) % 2 = 1)) →
    (3 : ℕ) ^ o k < 2 ^ e k → n ^ o k * 2 ^ e k ≤ (3 * n + 1) ^ o k →
    2 ^ e k * n = 3 ^ o k * n + c k → False

/-- Second half. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (b : ℕ → Bool) (o e c : ℕ → ℕ), n % 2 ≠ 0 → 100000 ≤ n →
    n % 8192 ∈ ([2767, 2811, 2847, 2919, 2927, 2943, 3007, 3071, 3239, 3279, 3355, 3375, 3615, 3791, 3871, 3943, 3951, 4031, 4095, 4263, 4303, 4319] : List ℕ) →
    Nat.testBit 0x5c500c5c5c504c4c4c5040505c504c5c7141313131410141714131717140317155dbdbdb5dd8dddf5d5b1fdf5ddbdfdffffffffffffffffffffffffffffffeff28062e2e282626262820282e28262e2ec5c500c5c5c504c4c4c5040505c504c5fffffffffffffffffffffffffbffffffc4c5040505c504c5c5c500c5c5c504c47d756c7f7d776f7f7d576f6f6d776377c4c4c5040505c504c5c5c500c5c5c504c5c5c500c5c5c504c4c4c5040505c504b1bbbebab63fbebbb7bfbeabb7b7b6bb1417141317171403171714131313141098a080a0b8a098b8b8a018b8b8a09898ffffffbfbf9fffafffffffbbffffffbf5ddbdfdf55dbdbdb5dd8dddf5d5b1fdfddffffffdfffffffdfdfcfffd7ffffff4c4c4c5040505c504c5c5c500c5c5c50bbbebab63fbebbb7bfbeabb7b7b6bbb16262820282e28262e2e28062e2e28262ad8fefaeedefefaaedededaeec6eefaee2e28062e2e282626262820282e28262 (128 * ([2767, 2811, 2847, 2919, 2927, 2943, 3007, 3071, 3239, 3279, 3355, 3375, 3615, 3791, 3871, 3943, 3951, 4031, 4095, 4263, 4303, 4319] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
    2510 ≤ k → 971 ≤ o k → 1539 ≤ e k →
    1054 * o k < 665 * e k → 306 * e k < 485 * o k →
    o 0 = 0 → e 0 = 0 → c 0 = 0 →
    (∀ i < k, o (i + 1) = o i + (if b i then 1 else 0) ∧
      e (i + 1) = e i + (if b i then 0 else 1) ∧
      c (i + 1) = if b i then 3 * c i + 2 ^ e i else c i) →
    (∀ i ≤ k, let z := 3 ^ o i * n + c i
      2 ^ e i ∣ z ∧ n ≤ z / 2 ^ e i) →
    (∀ i < k, b i = decide (((3 ^ o i * n + c i) / 2 ^ e i) % 2 = 1)) →
    (3 : ℕ) ^ o k < 2 ^ e k → n ^ o k * 2 ^ e k ≤ (3 * n + 1) ^ o k →
    2 ^ e k * n = 3 ^ o k * n + c k → False

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n k b o e c
  by_cases hc : n % 2 = 0
  · exact @h1 n k b o e c hc
  · exact @h2 n k b o e c hc

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
