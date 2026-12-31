import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1

-- Reduction CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R1.H2.R1.H3.R1.H1.R1.H3.R1 of step CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R1.H2.R1.H3.R1.H1.R1.H3
-- Credit: @adavidzh


namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (b : ℕ → Bool) (o e c : ℕ → ℕ), n % 2 = 0 → 100000 ≤ n →
  n % 8192 ∈ ([4123, 4143, 4335, 4347, 4511, 4635, 4655, 4775, 4799, 4847, 4863, 5147, 5167, 5351, 5359, 5535, 5583, 5659, 5679, 5823, 5887, 6139] : List ℕ) →
  (0x3171714131313141014171413171714fdfdfcfffd7ffffffddffffffdffffffb8a018b8b8a0989898a080a0b8a098b87f7d776f7f7d576f6f6d7763777d756cc504c4c4c5040505c504c5c5c500c5c5daeec6eefaead8fefaeedefefaaedede7ffffffddffffffdfffffffdfdfcfffdffffefffffffffffffffffffffffffff7b6bbb1bbbebab63fbebbb7bfbeabb7b13171714031717141313131410141714f5d5b1fdf5ddbdfdf55dbdbdb5dd8dddffffffbfffffffbfbf9fffafffffffbbfffffefefe7ffebffffffeeffffffefffefaaedededaeec6eefaead8fefaeede504c5c5c500c5c5c504c4c4c5040505c62e2e282626262820282e28262e2e280505c504c5c5c500c5c5c504c4c4c5040f6d7763777d756c7f7d776f7f7d576f6fefefe7ffebffffffeeffffffeffffffaedededaeec6eefaead8fefaeedefefa098b8b8a018b8b8a0989898a080a0b8a8b8a018b8b8a0989898a080a0b8a098b : ℕ).testBit (([4123, 4143, 4335, 4347, 4511, 4635, 4655, 4775, 4799, 4847, 4863, 5147, 5167, 5351, 5359, 5535, 5583, 5659, 5679, 5823, 5887, 6139] : List ℕ).idxOf (n % 8192) * 128 + n / 8192 % 128) = true →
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
  n % 8192 ∈ ([4123, 4143, 4335, 4347, 4511, 4635, 4655, 4775, 4799, 4847, 4863, 5147, 5167, 5351, 5359, 5535, 5583, 5659, 5679, 5823, 5887, 6139] : List ℕ) →
  (0x3171714131313141014171413171714fdfdfcfffd7ffffffddffffffdffffffb8a018b8b8a0989898a080a0b8a098b87f7d776f7f7d576f6f6d7763777d756cc504c4c4c5040505c504c5c5c500c5c5daeec6eefaead8fefaeedefefaaedede7ffffffddffffffdfffffffdfdfcfffdffffefffffffffffffffffffffffffff7b6bbb1bbbebab63fbebbb7bfbeabb7b13171714031717141313131410141714f5d5b1fdf5ddbdfdf55dbdbdb5dd8dddffffffbfffffffbfbf9fffafffffffbbfffffefefe7ffebffffffeeffffffefffefaaedededaeec6eefaead8fefaeede504c5c5c500c5c5c504c4c4c5040505c62e2e282626262820282e28262e2e280505c504c5c5c500c5c5c504c4c4c5040f6d7763777d756c7f7d776f7f7d576f6fefefe7ffebffffffeeffffffeffffffaedededaeec6eefaead8fefaeedefefa098b8b8a018b8b8a0989898a080a0b8a8b8a018b8b8a0989898a080a0b8a098b : ℕ).testBit (([4123, 4143, 4335, 4347, 4511, 4635, 4655, 4775, 4799, 4847, 4863, 5147, 5167, 5351, 5359, 5535, 5583, 5659, 5679, 5823, 5887, 6139] : List ℕ).idxOf (n % 8192) * 128 + n / 8192 % 128) = true →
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
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n k b o e c
  by_cases hc : n % 2 = 0
  · exact @h1 n k b o e c hc
  · exact @h2 n k b o e c hc

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
