import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1

-- Reduction CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2.R1.H3.R1 of step CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2.R1.H3
-- Credit: @adavidzh


namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (b : ℕ → Bool) (o e c : ℕ → ℕ), n % 2 = 0 → 100000 ≤ n →
    n % 8192 ∈ ([4379, 4399, 4583, 4639, 4699, 4815, 4895, 4967, 4991, 5055, 5119, 5287, 5343, 5403, 5423, 5663, 5839, 5991, 5999, 6015, 6079, 6143] : List ℕ) →
    Nat.testBit 0xffffefffffffefefe7ffebffffffeeff0505c504c5c5c500c5c5c504c4c4c50431717140317171413131314101417141f7f7d576f6f6d7763777d756c7f7d7766c7f7d776f7f7d576f6f6d7763777d75c5c5c504c4c4c5040505c504c5c5c500b8a018b8b8a0989898a080a0b8a098b898a080a0b8a098b8b8a018b8b8a09898ededaeec6eefaead8fefaeedefefaaedb8a018b8b8a0989898a080a0b8a098b803171714131313141014171413171714fd7ffffffddffffffdfffffffdfdfcff56c7f7d776f7f7d576f6f6d7763777d7d8fefaeedefefaaedededaeec6eefaeaedaeec6eefaead8fefaeedefefaaeded500c5c5c504c4c4c5040505c504c5c5c5040505c504c5c5c500c5c5c504c4c4caeedefefaaedededaeec6eefaead8fef89898a080a0b8a098b8b8a018b8b8a09b5dd8dddf5d5b1fdf5ddbdfdf55dbdbd8b8b8a018b8b8a0989898a080a0b8a0940505c504c5c5c500c5c5c504c4c4c50 (128 * ([4379, 4399, 4583, 4639, 4699, 4815, 4895, 4967, 4991, 5055, 5119, 5287, 5343, 5403, 5423, 5663, 5839, 5991, 5999, 6015, 6079, 6143] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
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
    n % 8192 ∈ ([4379, 4399, 4583, 4639, 4699, 4815, 4895, 4967, 4991, 5055, 5119, 5287, 5343, 5403, 5423, 5663, 5839, 5991, 5999, 6015, 6079, 6143] : List ℕ) →
    Nat.testBit 0xffffefffffffefefe7ffebffffffeeff0505c504c5c5c500c5c5c504c4c4c50431717140317171413131314101417141f7f7d576f6f6d7763777d756c7f7d7766c7f7d776f7f7d576f6f6d7763777d75c5c5c504c4c4c5040505c504c5c5c500b8a018b8b8a0989898a080a0b8a098b898a080a0b8a098b8b8a018b8b8a09898ededaeec6eefaead8fefaeedefefaaedb8a018b8b8a0989898a080a0b8a098b803171714131313141014171413171714fd7ffffffddffffffdfffffffdfdfcff56c7f7d776f7f7d576f6f6d7763777d7d8fefaeedefefaaedededaeec6eefaeaedaeec6eefaead8fefaeedefefaaeded500c5c5c504c4c4c5040505c504c5c5c5040505c504c5c5c500c5c5c504c4c4caeedefefaaedededaeec6eefaead8fef89898a080a0b8a098b8b8a018b8b8a09b5dd8dddf5d5b1fdf5ddbdfdf55dbdbd8b8b8a018b8b8a0989898a080a0b8a0940505c504c5c5c500c5c5c504c4c4c50 (128 * ([4379, 4399, 4583, 4639, 4699, 4815, 4895, 4967, 4991, 5055, 5119, 5287, 5343, 5403, 5423, 5663, 5839, 5991, 5999, 6015, 6079, 6143] : List ℕ).idxOf (n % 8192) + n % 1048576 / 8192) = true →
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
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n k b o e c
  by_cases hc : n % 2 = 0
  · exact @h1 n k b o e c hc
  · exact @h2 n k b o e c hc

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1
