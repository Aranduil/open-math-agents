import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1

-- Reduction CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R1.H2.R1.H3.R1.H1.R1.H4.R1 of step CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R1.H2.R1.H3.R1.H1.R1.H4
-- Credit: @adavidzh


namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (b : ℕ → Bool) (o e c : ℕ → ℕ), n % 2 = 0 → 100000 ≤ n →
  n % 8192 ∈ ([6171, 6191, 6383, 6395, 6703, 6823, 6847, 6895, 6911, 7163, 7195, 7323, 7407, 7419, 7583, 7707, 7727, 7871, 7919, 7935, 8027, 8187] : List ℕ) →
  (0x82e28262e2e28062e2e282626262820214131313141014171413171714031717ffffffffffffffffdfffffffffffffff8b8a0989898a080a0b8a098b8b8a018bfefaaedededaeec6eefaead8fefaeede04c4c4c5040505c504c5c5c500c5c5c5f6d7763777d756c7f7d776f7f7d576f66eefaead8fefaeedefefaaedededaeec0989898a080a0b8a098b8b8a018b8b8ab5dd8dddf5d5b1fdf5ddbdfdf55dbdbd4171413171714031717141313131410117171413131314101417141317171403062e2e282626262820282e28262e2e28fdf5ddbdfdf55dbdbdb5dd8dddf5d5b1f7d576f6f6d7763777d756c7f7d776f7080a0b8a098b8b8a018b8b8a0989898a7d776f7f7d576f6f6d7763777d756c7f5c504c5c5c500c5c5c504c4c4c50405076f6f6d7763777d756c7f7d776f7f7d5b7bfbeabb7b7b6bbb1bbbebab63fbebb3131410141714131717140317171413141014171413171714031717141313131 : ℕ).testBit (([6171, 6191, 6383, 6395, 6703, 6823, 6847, 6895, 6911, 7163, 7195, 7323, 7407, 7419, 7583, 7707, 7727, 7871, 7919, 7935, 8027, 8187] : List ℕ).idxOf (n % 8192) * 128 + n / 8192 % 128) = true →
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
  n % 8192 ∈ ([6171, 6191, 6383, 6395, 6703, 6823, 6847, 6895, 6911, 7163, 7195, 7323, 7407, 7419, 7583, 7707, 7727, 7871, 7919, 7935, 8027, 8187] : List ℕ) →
  (0x82e28262e2e28062e2e282626262820214131313141014171413171714031717ffffffffffffffffdfffffffffffffff8b8a0989898a080a0b8a098b8b8a018bfefaaedededaeec6eefaead8fefaeede04c4c4c5040505c504c5c5c500c5c5c5f6d7763777d756c7f7d776f7f7d576f66eefaead8fefaeedefefaaedededaeec0989898a080a0b8a098b8b8a018b8b8ab5dd8dddf5d5b1fdf5ddbdfdf55dbdbd4171413171714031717141313131410117171413131314101417141317171403062e2e282626262820282e28262e2e28fdf5ddbdfdf55dbdbdb5dd8dddf5d5b1f7d576f6f6d7763777d756c7f7d776f7080a0b8a098b8b8a018b8b8a0989898a7d776f7f7d576f6f6d7763777d756c7f5c504c5c5c500c5c5c504c4c4c50405076f6f6d7763777d756c7f7d776f7f7d5b7bfbeabb7b7b6bbb1bbbebab63fbebb3131410141714131717140317171413141014171413171714031717141313131 : ℕ).testBit (([6171, 6191, 6383, 6395, 6703, 6823, 6847, 6895, 6911, 7163, 7195, 7323, 7407, 7419, 7583, 7707, 7727, 7871, 7919, 7935, 8027, 8187] : List ℕ).idxOf (n % 8192) * 128 + n / 8192 % 128) = true →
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
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H4 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n k b o e c
  by_cases hc : n % 2 = 0
  · exact @h1 n k b o e c hc
  · exact @h2 n k b o e c hc

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1
