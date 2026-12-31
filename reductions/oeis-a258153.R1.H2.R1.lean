import OMAReductions.R_oeis_a258153_R1
import Mathlib

/-!
Threshold split of `oeis-a258153.R1.H2` at `n = 6000`.

`H1` is the finite range `n ≤ 6000`, proved below as `H1_holds` with explicit `r`, `p`, `q` for
every odd `n` in range. `H2` is the open range `n > 6000`.
-/

namespace OMA.R_oeis_a258153_R1_H2_R1

private theorem blk_1 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 50) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨5, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_51 (n : ℕ) (hlo : 51 ≤ n) (hhi : n ≤ 100) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨0, 2, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 71, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 71, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 71, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_101 (n : ℕ) (hlo : 101 ≤ n) (hhi : n ≤ 150) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨0, 2, 97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_151 (n : ℕ) (hlo : 151 ≤ n) (hhi : n ≤ 200) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨2, 2, 149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_201 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 250) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨0, 2, 197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_251 (n : ℕ) (hlo : 251 ≤ n) (hhi : n ≤ 300) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨4, 2, 251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_301 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 350) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨1, 5, 277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 311, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 311, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 317, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 317, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 331, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 331, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 331, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 13, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 13, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_351 (n : ℕ) (hlo : 351 ≤ n) (hhi : n ≤ 400) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨0, 2, 347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 349, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 353, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 353, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 317, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 379, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 379, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 379, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 389, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 389, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 389, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_401 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 450) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨0, 2, 397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 409, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 409, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 409, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 419, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 419, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 419, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 379, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 409, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 431, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 431, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 431, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 439, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 439, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 439, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 443, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 443, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_451 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 500) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨2, 2, 449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 431, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 463, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 431, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 479, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 479, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 479, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 487, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 487, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 487, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 499, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_501 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 550) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨2, 2, 499, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 499, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 509, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 509, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 509, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 13, 349, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 499, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 523, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 509, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 509, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 509, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 487, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 541, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 541, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 541, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 547, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 547, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_551 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 600) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨0, 2, 547, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 509, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 509, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 563, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 563, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 563, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 563, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 563, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 587, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 587, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 587, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 599, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_601 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 650) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨2, 2, 599, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 599, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 607, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 607, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 607, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 619, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 607, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 607, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 631, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 631, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 631, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 643, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 647, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_651 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 700) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨0, 2, 647, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 643, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 647, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 647, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 677, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 677, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 677, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_701 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 750) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨4, 2, 701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 719, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 719, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 719, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 727, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 727, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 727, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 739, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 739, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 739, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 743, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 743, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 727, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_751 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 800) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨4, 2, 751, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 751, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 751, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 757, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 757, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 757, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 743, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 769, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 769, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 769, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 773, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 773, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 757, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 757, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 787, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 787, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 787, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 769, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 773, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_801 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 850) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨0, 2, 797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 757, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 757, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 787, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 823, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 827, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 827, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 829, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 13, 673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 839, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 839, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 839, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 823, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 827, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_851 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 900) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨1, 5, 827, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 859, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 863, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 863, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 823, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 881, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 881, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 883, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 887, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 887, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 13, 727, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 13, 727, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_901 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 950) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨1, 5, 877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 881, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 881, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 13, 751, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 929, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 929, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 929, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 941, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 941, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 947, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 947, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_951 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 1000) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨0, 2, 947, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 953, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 953, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 953, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 941, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 941, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 983, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 983, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 983, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 991, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 991, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 991, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_1001 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1050) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨0, 2, 997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 983, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 983, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 983, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1019, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1019, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1019, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 983, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 1009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 1021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 13, 881, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_1051 (n : ℕ) (hlo : 1051 ≤ n) (hhi : n ≤ 1100) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨2, 2, 1049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1051, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 1033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 1039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1063, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1069, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1069, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1069, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 1051, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 1031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 1031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 1061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 1061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 1061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_1101 (n : ℕ) (hlo : 1101 ≤ n) (hhi : n ≤ 1150) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨0, 2, 1097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 1091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1123, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1123, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1123, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1129, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1129, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1129, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 1087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 1117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 1117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 1117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 1123, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 1123, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 1123, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 1129, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_1151 (n : ℕ) (hlo : 1151 ≤ n) (hhi : n ≤ 1200) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨4, 2, 1151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 13, 991, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 1117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 1123, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1171, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1171, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1171, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 1153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 13, 1013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 1151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_1201 (n : ℕ) (hlo : 1201 ≤ n) (hhi : n ≤ 1250) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨4, 2, 1201, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1201, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1201, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 1187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 1187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 1187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 1223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 1223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 1223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_1251 (n : ℕ) (hlo : 1251 ≤ n) (hhi : n ≤ 1300) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨2, 2, 1249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 1231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 1237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 1217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 1223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 1249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 1249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 1249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 1229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1279, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1291, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_1301 (n : ℕ) (hlo : 1301 ≤ n) (hhi : n ≤ 1350) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨0, 2, 1297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1301, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1301, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1303, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 1289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 1291, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 1297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1321, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1327, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1327, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1327, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 1289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 1289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 1289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 1319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 1319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 1319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 1321, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 1327, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 1327, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_1351 (n : ℕ) (hlo : 1351 ≤ n) (hhi : n ≤ 1400) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨1, 5, 1327, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 1307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 1307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 13, 1193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 13, 1193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 13, 1213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 1367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 1367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 1367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 1373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 1373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 1373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1399, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_1401 (n : ℕ) (hlo : 1401 ≤ n) (hhi : n ≤ 1450) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨2, 2, 1399, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1399, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 1381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 1361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1409, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1409, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1409, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 1367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 1373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 1399, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 1399, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1427, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1427, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1429, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1439, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1439, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1439, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 1423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_1451 (n : ℕ) (hlo : 1451 ≤ n) (hhi : n ≤ 1500) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨0, 2, 1447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1451, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1451, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1453, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1459, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1459, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1459, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 13, 1297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 1447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 1447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 1453, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 1459, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1481, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1481, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1481, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1483, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1487, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1487, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1489, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1493, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1493, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1499, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_1501 (n : ℕ) (hlo : 1501 ≤ n) (hhi : n ≤ 1550) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨2, 2, 1499, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1499, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 1481, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 1483, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 1487, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1511, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1511, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1511, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 1493, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 1499, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 1499, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1523, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1523, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1523, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 1481, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 1489, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 1493, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 1493, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1543, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1543, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1543, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1549, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_1551 (n : ℕ) (hlo : 1551 ≤ n) (hhi : n ≤ 1600) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨2, 2, 1549, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1549, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1559, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1559, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1559, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 1543, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1567, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1567, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1567, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 1553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1579, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1579, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1579, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1583, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1583, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 1567, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 1567, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 1571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 1571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_1601 (n : ℕ) (hlo : 1601 ≤ n) (hhi : n ≤ 1650) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨0, 2, 1597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1607, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1607, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1607, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1609, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1619, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1619, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1619, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1621, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 1609, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 1613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 1619, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 1621, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 1627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 1627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_1651 (n : ℕ) (hlo : 1651 ≤ n) (hhi : n ≤ 1700) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨1, 5, 1627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 1607, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 1607, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1663, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1663, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1663, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1667, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1667, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1669, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 1627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 1657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 1657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 1657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 1663, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 1663, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 1663, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 1667, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 1667, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1693, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1693, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1693, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1697, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_1701 (n : ℕ) (hlo : 1701 ≤ n) (hhi : n ≤ 1750) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨0, 2, 1697, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1699, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 1657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 1663, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 1693, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 1693, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 1697, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1721, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1721, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1721, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1723, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 1709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 1709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 1693, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1741, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1741, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1741, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1747, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1747, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_1751 (n : ℕ) (hlo : 1751 ≤ n) (hhi : n ≤ 1800) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨0, 2, 1747, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1753, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1753, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1753, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1759, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1759, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1759, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 1741, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 1747, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 1747, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 1747, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 1753, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 1753, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1777, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1777, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1777, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1783, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1783, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1783, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1787, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1787, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1789, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 1747, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 1777, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 1777, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_1801 (n : ℕ) (hlo : 1801 ≤ n) (hhi : n ≤ 1850) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨4, 2, 1801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 1783, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 1787, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 17, 1531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 17, 1531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 1801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1823, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1823, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1823, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 1783, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1831, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1831, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1831, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 1789, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 17, 1553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 17, 1553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 1823, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 1823, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1847, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1847, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_1851 (n : ℕ) (hlo : 1851 ≤ n) (hhi : n ≤ 1900) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨0, 2, 1847, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 1831, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 1831, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 1811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 1811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1867, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1867, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1867, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1871, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1871, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1873, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1879, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 1861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 1867, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 1871, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 1873, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 1877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_1901 (n : ℕ) (hlo : 1901 ≤ n) (hhi : n ≤ 1950) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨4, 2, 1901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 1871, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 1901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 1901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 1901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 1907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 1907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1933, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 19, 1579, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 13, 1777, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 13, 1777, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 1901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 1901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1949, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_1951 (n : ℕ) (hlo : 1951 ≤ n) (hhi : n ≤ 2000) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨2, 2, 1949, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1949, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1951, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 1933, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 1913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 1913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 19, 1607, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 13, 1801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 13, 1801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 1949, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 1949, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 17, 1697, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 1993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 1997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_2001 (n : ℕ) (hlo : 2001 ≤ n) (hhi : n ≤ 2050) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨0, 2, 1997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 1999, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 1987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 1999, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 2003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 2017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 1997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 2027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 2027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_2051 (n : ℕ) (hlo : 2051 ≤ n) (hhi : n ≤ 2100) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨1, 5, 2027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 2039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 2039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2063, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2063, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2063, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2069, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2069, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2069, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 2053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 13, 1913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2081, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2081, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2081, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2083, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 13, 1931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 2053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_2101 (n : ℕ) (hlo : 2101 ≤ n) (hhi : n ≤ 2150) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨2, 2, 2099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2081, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2083, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 2087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2111, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2111, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2111, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 2099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 2099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 2081, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 2081, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2129, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2129, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2129, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2143, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 2129, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_2151 (n : ℕ) (hlo : 2151 ≤ n) (hhi : n ≤ 2200) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨3, 5, 2129, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 2137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2143, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 13, 2003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 13, 2003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 2153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 2153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 2141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 2141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 2143, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 13, 2027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 13, 2027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 2153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 2179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_2201 (n : ℕ) (hlo : 2201 ≤ n) (hhi : n ≤ 2250) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨3, 5, 2179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 13, 2053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2221, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2221, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2221, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 2207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 2213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 2213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2243, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2243, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 2203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_2251 (n : ℕ) (hlo : 2251 ≤ n) (hhi : n ≤ 2300) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨4, 2, 2251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 2237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 2237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 2243, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2267, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2267, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2267, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 13, 2111, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_2301 (n : ℕ) (hlo : 2301 ≤ n) (hhi : n ≤ 2350) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨0, 2, 2297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 2281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 2287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2311, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 2297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 17, 2039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 2281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 2281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 2309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 2309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2339, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2339, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2339, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2341, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_2351 (n : ℕ) (hlo : 2351 ≤ n) (hhi : n ≤ 2400) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨0, 2, 2347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2357, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2357, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2357, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2339, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2341, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 2347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 2347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2371, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2371, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2371, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2389, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2389, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2389, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2393, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2393, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2399, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_2401 (n : ℕ) (hlo : 2401 ≤ n) (hhi : n ≤ 2450) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨2, 2, 2399, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2399, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 2389, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 2381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 2411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 2411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_2451 (n : ℕ) (hlo : 2451 ≤ n) (hhi : n ≤ 2500) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨0, 2, 2447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 13, 2287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 2411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 2437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2459, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2459, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2459, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2473, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2473, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2473, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2477, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2477, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2459, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 2437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 2467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 2467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 2473, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 2473, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2473, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 2477, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_2501 (n : ℕ) (hlo : 2501 ≤ n) (hhi : n ≤ 2550) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨1, 5, 2477, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 13, 2341, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 2467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 2467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 2467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 2473, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 2473, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 17, 2243, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 13, 2371, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2543, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2543, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2549, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_2551 (n : ℕ) (hlo : 2551 ≤ n) (hhi : n ≤ 2600) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨2, 2, 2549, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2549, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2551, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 2543, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2543, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 2549, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 2549, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2549, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2551, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 2557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2579, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2579, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2579, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 2539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 2539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 2543, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 2579, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_2601 (n : ℕ) (hlo : 2601 ≤ n) (hhi : n ≤ 2650) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨3, 5, 2579, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2579, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 2557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 13, 2441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2609, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2609, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2609, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2621, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2621, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 2579, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 2609, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 2609, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 2617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 2621, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2621, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2647, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2647, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_2651 (n : ℕ) (hlo : 2651 ≤ n) (hhi : n ≤ 2700) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨0, 2, 2647, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 2633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 2633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2663, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2663, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 2647, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2677, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2677, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2677, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2687, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2687, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2689, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2693, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2693, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2699, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_2701 (n : ℕ) (hlo : 2701 ≤ n) (hhi : n ≤ 2750) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨2, 2, 2699, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2699, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 2683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2707, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2707, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2707, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2711, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2711, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2719, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2719, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2719, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 2677, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 2707, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2731, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 2719, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2741, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2741, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2741, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 2699, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_2751 (n : ℕ) (hlo : 2751 ≤ n) (hhi : n ≤ 2800) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨2, 2, 2749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2753, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2753, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 2711, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 2741, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 2741, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2741, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 2753, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2777, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2777, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2777, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 13, 2617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 2741, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 2767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2789, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2789, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2789, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2791, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_2801 (n : ℕ) (hlo : 2801 ≤ n) (hhi : n ≤ 2850) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨0, 2, 2797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2803, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 2789, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 2789, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2789, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2791, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 2797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2819, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2819, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2819, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2803, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 13, 2663, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 13, 2663, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2833, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2833, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2833, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 2801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_2851 (n : ℕ) (hlo : 2851 ≤ n) (hhi : n ≤ 2900) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨4, 2, 2851, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2851, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2851, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 29, 2029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 2851, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 2851, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2851, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 2857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2879, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2879, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2879, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2887, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2887, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2887, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 13, 2729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 2851, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_2901 (n : ℕ) (hlo : 2901 ≤ n) (hhi : n ≤ 2950) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨0, 2, 2897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 13, 2749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 2903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 2903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2927, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2927, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2927, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 2887, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 2917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2939, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2939, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2939, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 2897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 2927, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 2927, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_2951 (n : ℕ) (hlo : 2951 ≤ n) (hhi : n ≤ 3000) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨1, 5, 2927, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2953, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2953, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2953, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2963, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2963, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2963, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 2969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2953, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 2957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 2963, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 2963, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2963, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 2969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 2969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 2971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 2953, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 2999, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_3001 (n : ℕ) (hlo : 3001 ≤ n) (hhi : n ≤ 3050) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨2, 2, 2999, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 2999, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 2963, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 2963, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 2969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3019, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3019, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3019, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3023, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3023, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 13, 2861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 3011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 3011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3023, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_3051 (n : ℕ) (hlo : 3051 ≤ n) (hhi : n ≤ 3100) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨2, 2, 3049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 3011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 3037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 3037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3067, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3067, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3067, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 13, 2909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 13, 2909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3079, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3079, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3079, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3083, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3083, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 3049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 3049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 3079, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_3101 (n : ℕ) (hlo : 3101 ≤ n) (hhi : n ≤ 3150) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨3, 5, 3079, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3079, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 3083, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3083, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 3067, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 13, 2953, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 3079, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 3109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 3109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 3089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 17, 2861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 17, 2861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_3151 (n : ℕ) (hlo : 3151 ≤ n) (hhi : n ≤ 3200) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨1, 19, 2791, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 3109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 3109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 3137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 3137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3169, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 13, 3011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 13, 3011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 13, 3011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 17, 2909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 19, 2843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_3201 (n : ℕ) (hlo : 3201 ≤ n) (hhi : n ≤ 3250) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨5, 5, 3181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3221, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3221, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 3187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 3217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 3217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 3221, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3221, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 3203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 3229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_3251 (n : ℕ) (hlo : 3251 ≤ n) (hhi : n ≤ 3300) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨4, 2, 3251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 3217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 3221, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 3221, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 3257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 13, 3119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 13, 3119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 13, 3121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 3271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 3271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 3251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3299, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_3301 (n : ℕ) (hlo : 3301 ≤ n) (hhi : n ≤ 3350) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨2, 2, 3299, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3299, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3301, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3331, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 3319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 3319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3343, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3343, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3343, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_3351 (n : ℕ) (hlo : 3351 ≤ n) (hhi : n ≤ 3400) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨0, 2, 3347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3331, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 3313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3343, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 3347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3371, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3371, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3371, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 3359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 3359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 3343, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3389, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3389, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3389, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3391, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 19, 3041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_3401 (n : ℕ) (hlo : 3401 ≤ n) (hhi : n ≤ 3450) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨1, 19, 3041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 3359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 3359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 3371, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 3373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 13, 3257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 13, 3257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 3407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 3407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 3391, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 19, 3083, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 19, 3083, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 19, 3089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 17, 3163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_3451 (n : ℕ) (hlo : 3451 ≤ n) (hhi : n ≤ 3500) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨2, 2, 3449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 3433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3463, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3469, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 13, 3307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 3457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 3457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 3461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3463, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 3467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 3449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3499, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_3501 (n : ℕ) (hlo : 3501 ≤ n) (hhi : n ≤ 3550) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨2, 2, 3499, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3499, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 3457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 3461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 3461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3511, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3511, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3511, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3499, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 13, 3359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3527, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3527, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3527, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3529, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3533, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3533, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3541, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3547, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3547, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_3551 (n : ℕ) (hlo : 3551 ≤ n) (hhi : n ≤ 3600) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨0, 2, 3547, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3529, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 3533, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3559, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3541, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 3547, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 3547, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 3557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 3557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3583, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 3541, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 3571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 13, 3433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_3601 (n : ℕ) (hlo : 3601 ≤ n) (hhi : n ≤ 3650) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨5, 5, 3581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 3581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3607, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3607, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3607, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3623, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3623, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3623, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 3607, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3631, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3631, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3631, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3643, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3643, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3643, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 17, 3361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_3651 (n : ℕ) (hlo : 3651 ≤ n) (hhi : n ≤ 3700) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨5, 5, 3631, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 3631, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3631, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 3637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 3643, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3643, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 3623, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3677, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3677, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 3637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 3643, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 3643, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3697, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3697, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_3701 (n : ℕ) (hlo : 3701 ≤ n) (hhi : n ≤ 3750) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨0, 2, 3697, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 3659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 3697, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3719, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3719, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3719, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3727, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3727, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3727, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3739, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3739, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3739, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 3697, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 3727, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 3727, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_3751 (n : ℕ) (hlo : 3751 ≤ n) (hhi : n ≤ 3800) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨1, 5, 3727, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 3733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 3733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 3739, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3769, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 3727, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 3733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3779, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3779, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3779, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 3767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 3767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_3801 (n : ℕ) (hlo : 3801 ≤ n) (hhi : n ≤ 3850) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨0, 2, 3797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3803, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3803, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3803, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 3761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 3767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 3793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 3793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 3797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3823, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 17, 3541, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 17, 3547, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3833, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3833, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3833, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 3793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 3821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 3821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3847, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3847, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_3851 (n : ℕ) (hlo : 3851 ≤ n) (hhi : n ≤ 3900) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨0, 2, 3847, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3851, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3851, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 13, 3691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 13, 3697, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3863, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3863, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3863, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 3847, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3847, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 3851, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3851, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3881, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3881, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3863, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 3847, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 3877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 3877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_3901 (n : ℕ) (hlo : 3901 ≤ n) (hhi : n ≤ 3950) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨1, 5, 3877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 3881, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3881, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3929, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3929, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3929, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 3917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 3917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3947, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_3951 (n : ℕ) (hlo : 3951 ≤ n) (hhi : n ≤ 4000) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨0, 2, 3947, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3929, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 3931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 3911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 3911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 3917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 3943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 3943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 3929, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 3929, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 3929, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 3931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 17, 3697, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 17, 3697, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 13, 3821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 3967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 3989, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 3989, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 3989, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 3947, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 13, 3833, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 13, 3833, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_4001 (n : ℕ) (hlo : 4001 ≤ n) (hhi : n ≤ 4050) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨4, 2, 4001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4019, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4019, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4019, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 4013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 4013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 4019, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 4019, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4019, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 4027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_4051 (n : ℕ) (hlo : 4051 ≤ n) (hhi : n ≤ 4100) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨2, 2, 4049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4051, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 4019, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 4019, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 4019, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 4049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 4049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4079, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4079, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4079, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 13, 3917, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 13, 3919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 13, 3923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_4101 (n : ℕ) (hlo : 4101 ≤ n) (hhi : n ≤ 4150) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨2, 2, 4099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 4057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 13, 3943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 13, 3943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4111, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4111, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4111, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 4099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 4099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 4079, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4129, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4133, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4133, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 4099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 4127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 4127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_4151 (n : ℕ) (hlo : 4151 ≤ n) (hhi : n ≤ 4200) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨1, 5, 4127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4159, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 13, 4001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 13, 4001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 13, 4001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 4127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 4153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 4153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4159, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 4139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 4139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 13, 4021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 13, 4027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 13, 4027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 13, 4027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 4177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 4177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_4201 (n : ℕ) (hlo : 4201 ≤ n) (hhi : n ≤ 4250) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨4, 2, 4201, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4201, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4201, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 4159, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 17, 3923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4219, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4201, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 17, 3943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 4217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 4217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4243, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 4229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_4251 (n : ℕ) (hlo : 4251 ≤ n) (hhi : n ≤ 4300) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨3, 5, 4229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4243, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 19, 3911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 4259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 4259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_4301 (n : ℕ) (hlo : 4301 ≤ n) (hhi : n ≤ 4350) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨0, 2, 4297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 4283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 4283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 4289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 4289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 4271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 4297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 4297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 13, 4157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 13, 4157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4327, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4327, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4327, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 4289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 4289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4339, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 4297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 4327, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4349, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_4351 (n : ℕ) (hlo : 4351 ≤ n) (hhi : n ≤ 4400) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨2, 2, 4349, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4349, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 29, 3517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4357, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4357, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4357, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4363, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4363, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4363, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 4349, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 4349, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 4357, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4357, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 4363, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 4363, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4363, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 43, 2543, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4391, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4391, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4391, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_4401 (n : ℕ) (hlo : 4401 ≤ n) (hhi : n ≤ 4450) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨0, 2, 4397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 4357, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 4357, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 4363, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4409, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4409, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4409, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4391, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 4397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 4397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 4409, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 4409, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4409, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 4391, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 4391, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 4391, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_4451 (n : ℕ) (hlo : 4451 ≤ n) (hhi : n ≤ 4500) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨0, 2, 4447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4451, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4451, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4463, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4463, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4463, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 4447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 4451, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4451, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 4457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 4457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4481, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4481, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4481, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4483, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 4441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 4447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4493, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4493, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4493, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 4451, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_4501 (n : ℕ) (hlo : 4501 ≤ n) (hhi : n ≤ 4550) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨5, 5, 4481, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 4481, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4481, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4513, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4513, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4513, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4523, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4523, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 4507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 4513, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 4513, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4513, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 4517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 4523, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4547, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4547, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_4551 (n : ℕ) (hlo : 4551 ≤ n) (hhi : n ≤ 4600) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨0, 2, 4547, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4549, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 4507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 4513, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 4513, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4567, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4567, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4567, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4549, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 13, 4409, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 13, 4409, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 19, 4219, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 4561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4583, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4583, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4583, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 4567, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_4601 (n : ℕ) (hlo : 4601 ≤ n) (hhi : n ≤ 4650) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨0, 2, 4597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4603, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4603, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4603, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 4561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 4591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 4591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 4597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 4597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4621, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4621, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4621, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4603, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 4583, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 4583, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 17, 4349, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 4591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4639, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4643, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4643, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4649, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_4651 (n : ℕ) (hlo : 4651 ≤ n) (hhi : n ≤ 4700) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨2, 2, 4649, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4649, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4651, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4663, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4663, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4663, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 4649, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 4649, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4679, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4679, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4679, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 4663, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4663, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 4643, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 4679, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_4701 (n : ℕ) (hlo : 4701 ≤ n) (hhi : n ≤ 4750) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨3, 5, 4679, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4703, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4703, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4703, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 4663, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 4691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 4691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 4673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 4673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4721, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4721, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4721, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4723, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 4691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 4721, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 4721, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4721, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4723, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 4729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_4751 (n : ℕ) (hlo : 4751 ≤ n) (hhi : n ≤ 4800) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨4, 2, 4751, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4751, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4751, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4759, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4759, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4759, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 4721, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 4721, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 4721, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 4751, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 4751, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4751, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 4729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 4759, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 4759, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4783, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4783, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4783, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4787, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4787, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4789, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4799, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_4801 (n : ℕ) (hlo : 4801 ≤ n) (hhi : n ≤ 4850) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨2, 2, 4799, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4799, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4783, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 4787, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4787, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4817, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4817, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4799, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 4783, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 4783, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4831, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4831, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4831, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 4817, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4817, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 4799, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 4799, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 4799, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 4801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_4851 (n : ℕ) (hlo : 4851 ≤ n) (hhi : n ≤ 4900) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨5, 5, 4831, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 4831, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4831, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 4813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 4813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 13, 4703, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 13, 4703, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4871, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4871, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4871, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 4861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 13, 4721, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4871, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 4877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 4877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_4901 (n : ℕ) (hlo : 4901 ≤ n) (hhi : n ≤ 4950) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨1, 5, 4877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 4871, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 4871, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 4903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 4909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4933, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 4903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_4951 (n : ℕ) (hlo : 4951 ≤ n) (hhi : n ≤ 5000) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨4, 2, 4951, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4951, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4951, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 4943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 4943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 4957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 4937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 4937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 4993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 4999, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_5001 (n : ℕ) (hlo : 5001 ≤ n) (hhi : n ≤ 5050) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨2, 2, 4999, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 4999, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 4993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 4999, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5023, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 5009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 5009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 4993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5023, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 5003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_5051 (n : ℕ) (hlo : 5051 ≤ n) (hhi : n ≤ 5100) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨4, 2, 5051, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5051, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5051, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 5009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 5021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 5021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 5021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 5051, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 5051, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5051, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5077, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5077, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5077, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5081, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5081, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 19, 4733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 5051, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 5077, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_5101 (n : ℕ) (hlo : 5101 ≤ n) (hhi : n ≤ 5150) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨2, 2, 5099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 5107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 5107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 5113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 5113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 5119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 5119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 5099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_5151 (n : ℕ) (hlo : 5151 ≤ n) (hhi : n ≤ 5200) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨0, 2, 5147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 5113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 5113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 5119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 5119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5171, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5171, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 13, 5021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 5167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5189, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5189, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5189, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5171, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_5201 (n : ℕ) (hlo : 5201 ≤ n) (hhi : n ≤ 5250) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨0, 2, 5197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 13, 5039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 13, 5039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 5167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 5197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 5197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 5179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 5179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 5197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 5197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 5227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 5227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_5251 (n : ℕ) (hlo : 5251 ≤ n) (hhi : n ≤ 5300) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨1, 5, 5227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 5231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 5237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 13, 5099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 13, 5101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 5227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5279, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5279, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5279, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 13, 5119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 17, 5003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 17, 5003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 5273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 5273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_5301 (n : ℕ) (hlo : 5301 ≤ n) (hhi : n ≤ 5350) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨0, 2, 5297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5303, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5303, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5303, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 13, 5147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 5297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 5297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 5309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 5309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 13, 5171, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 5297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 5323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 5323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_5351 (n : ℕ) (hlo : 5351 ≤ n) (hhi : n ≤ 5400) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨0, 2, 5347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 19, 4999, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 13, 5197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 13, 5197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 13, 5197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 5347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 5347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 5351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 5333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 5333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5393, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5393, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5393, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5399, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_5401 (n : ℕ) (hlo : 5401 ≤ n) (hhi : n ≤ 5450) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨2, 2, 5399, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5399, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5419, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 5381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 5407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 5407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5431, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5431, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5431, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5443, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_5451 (n : ℕ) (hlo : 5451 ≤ n) (hhi : n ≤ 5500) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨2, 2, 5449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5431, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 5437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 5437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 5441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5443, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 5449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5477, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5477, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5477, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5479, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5483, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5483, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 5441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 5471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 5471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 5477, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 5477, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_5501 (n : ℕ) (hlo : 5501 ≤ n) (hhi : n ≤ 5550) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨4, 2, 5501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 13, 5347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 5471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 5471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5527, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5527, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5527, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 19, 5179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 5519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 5519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 5527, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 5527, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_5551 (n : ℕ) (hlo : 5551 ≤ n) (hhi : n ≤ 5600) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨1, 5, 5527, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 5531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5563, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5563, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5563, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 5557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5563, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 5569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 13, 5431, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_5601 (n : ℕ) (hlo : 5601 ≤ n) (hhi : n ≤ 5650) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨5, 5, 5581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 5581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 5563, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 5563, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 5591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 5591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 5569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 5573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 5573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5623, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5623, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5623, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 5581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 17, 5347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 17, 5347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 5591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 5591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5639, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5639, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5639, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5647, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5647, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_5651 (n : ℕ) (hlo : 5651 ≤ n) (hhi : n ≤ 5700) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨0, 2, 5647, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5651, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5651, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 5647, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5669, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5669, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5669, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5651, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 5657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5689, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5689, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5689, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5693, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5693, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 5651, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_5701 (n : ℕ) (hlo : 5701 ≤ n) (hhi : n ≤ 5750) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨4, 2, 5701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 5689, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5711, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5711, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5711, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5717, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5717, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5717, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 5701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 5683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 5683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 5711, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 5711, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5711, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5737, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5737, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5737, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5741, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5741, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5743, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_5751 (n : ℕ) (hlo : 5751 ≤ n) (hhi : n ≤ 5800) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨2, 2, 5749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 5711, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 5737, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 5737, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5737, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 5741, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5741, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5743, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 5749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 5749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 19, 5417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 19, 5417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5779, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5779, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5779, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5783, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5783, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 5741, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5791, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5791, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5791, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 5749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 5779, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_5801 (n : ℕ) (hlo : 5801 ≤ n) (hhi : n ≤ 5850) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨4, 2, 5801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5807, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5807, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5807, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 13, 5651, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5827, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5827, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5827, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 5813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 5813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5839, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5839, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5839, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5849, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_5851 (n : ℕ) (hlo : 5851 ≤ n) (hhi : n ≤ 5900) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨2, 2, 5849, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5849, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5851, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5867, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5867, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5867, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5869, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5851, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 5857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5879, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5879, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5879, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5881, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 5867, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 5867, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5867, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5869, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 5849, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_5901 (n : ℕ) (hlo : 5901 ≤ n) (hhi : n ≤ 5950) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨0, 2, 5897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 5861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 5867, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 5867, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 5867, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 5897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 5897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5927, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5927, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 17, 5647, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 17, 5647, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 17, 5651, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5939, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5939, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5939, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 5923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 5927, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem blk_5951 (n : ℕ) (hlo : 5951 ≤ n) (hhi : n ≤ 6000) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  interval_cases n
  · exact ⟨1, 5, 5927, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5953, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5953, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5953, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 5939, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 5939, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5939, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 13, 5801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 5923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 5923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 7, 5923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 5, 5953, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 5, 5953, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 5, 5953, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 13, 5813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5981, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5981, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5981, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨4, 2, 5987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨2, 2, 5987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨0, 2, 5987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 13, 5827, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨1, 13, 5827, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨5, 7, 5953, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2
  · exact ⟨3, 7, 5953, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd (by norm_num) h2

private theorem grp_1 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 1000) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  rcases Nat.lt_or_ge n 51 with g50 | g50
  · exact blk_1 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 101 with g100 | g100
  · exact blk_51 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 151 with g150 | g150
  · exact blk_101 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 201 with g200 | g200
  · exact blk_151 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 251 with g250 | g250
  · exact blk_201 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 301 with g300 | g300
  · exact blk_251 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 351 with g350 | g350
  · exact blk_301 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 401 with g400 | g400
  · exact blk_351 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 451 with g450 | g450
  · exact blk_401 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 501 with g500 | g500
  · exact blk_451 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 551 with g550 | g550
  · exact blk_501 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 601 with g600 | g600
  · exact blk_551 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 651 with g650 | g650
  · exact blk_601 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 701 with g700 | g700
  · exact blk_651 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 751 with g750 | g750
  · exact blk_701 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 801 with g800 | g800
  · exact blk_751 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 851 with g850 | g850
  · exact blk_801 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 901 with g900 | g900
  · exact blk_851 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 951 with g950 | g950
  · exact blk_901 n (by omega) (by omega) h2
  exact blk_951 n (by omega) (by omega) h2

private theorem grp_1001 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 2000) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  rcases Nat.lt_or_ge n 1051 with g1050 | g1050
  · exact blk_1001 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 1101 with g1100 | g1100
  · exact blk_1051 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 1151 with g1150 | g1150
  · exact blk_1101 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 1201 with g1200 | g1200
  · exact blk_1151 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 1251 with g1250 | g1250
  · exact blk_1201 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 1301 with g1300 | g1300
  · exact blk_1251 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 1351 with g1350 | g1350
  · exact blk_1301 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 1401 with g1400 | g1400
  · exact blk_1351 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 1451 with g1450 | g1450
  · exact blk_1401 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 1501 with g1500 | g1500
  · exact blk_1451 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 1551 with g1550 | g1550
  · exact blk_1501 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 1601 with g1600 | g1600
  · exact blk_1551 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 1651 with g1650 | g1650
  · exact blk_1601 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 1701 with g1700 | g1700
  · exact blk_1651 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 1751 with g1750 | g1750
  · exact blk_1701 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 1801 with g1800 | g1800
  · exact blk_1751 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 1851 with g1850 | g1850
  · exact blk_1801 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 1901 with g1900 | g1900
  · exact blk_1851 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 1951 with g1950 | g1950
  · exact blk_1901 n (by omega) (by omega) h2
  exact blk_1951 n (by omega) (by omega) h2

private theorem grp_2001 (n : ℕ) (hlo : 2001 ≤ n) (hhi : n ≤ 3000) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  rcases Nat.lt_or_ge n 2051 with g2050 | g2050
  · exact blk_2001 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 2101 with g2100 | g2100
  · exact blk_2051 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 2151 with g2150 | g2150
  · exact blk_2101 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 2201 with g2200 | g2200
  · exact blk_2151 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 2251 with g2250 | g2250
  · exact blk_2201 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 2301 with g2300 | g2300
  · exact blk_2251 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 2351 with g2350 | g2350
  · exact blk_2301 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 2401 with g2400 | g2400
  · exact blk_2351 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 2451 with g2450 | g2450
  · exact blk_2401 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 2501 with g2500 | g2500
  · exact blk_2451 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 2551 with g2550 | g2550
  · exact blk_2501 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 2601 with g2600 | g2600
  · exact blk_2551 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 2651 with g2650 | g2650
  · exact blk_2601 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 2701 with g2700 | g2700
  · exact blk_2651 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 2751 with g2750 | g2750
  · exact blk_2701 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 2801 with g2800 | g2800
  · exact blk_2751 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 2851 with g2850 | g2850
  · exact blk_2801 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 2901 with g2900 | g2900
  · exact blk_2851 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 2951 with g2950 | g2950
  · exact blk_2901 n (by omega) (by omega) h2
  exact blk_2951 n (by omega) (by omega) h2

private theorem grp_3001 (n : ℕ) (hlo : 3001 ≤ n) (hhi : n ≤ 4000) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  rcases Nat.lt_or_ge n 3051 with g3050 | g3050
  · exact blk_3001 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 3101 with g3100 | g3100
  · exact blk_3051 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 3151 with g3150 | g3150
  · exact blk_3101 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 3201 with g3200 | g3200
  · exact blk_3151 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 3251 with g3250 | g3250
  · exact blk_3201 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 3301 with g3300 | g3300
  · exact blk_3251 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 3351 with g3350 | g3350
  · exact blk_3301 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 3401 with g3400 | g3400
  · exact blk_3351 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 3451 with g3450 | g3450
  · exact blk_3401 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 3501 with g3500 | g3500
  · exact blk_3451 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 3551 with g3550 | g3550
  · exact blk_3501 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 3601 with g3600 | g3600
  · exact blk_3551 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 3651 with g3650 | g3650
  · exact blk_3601 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 3701 with g3700 | g3700
  · exact blk_3651 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 3751 with g3750 | g3750
  · exact blk_3701 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 3801 with g3800 | g3800
  · exact blk_3751 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 3851 with g3850 | g3850
  · exact blk_3801 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 3901 with g3900 | g3900
  · exact blk_3851 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 3951 with g3950 | g3950
  · exact blk_3901 n (by omega) (by omega) h2
  exact blk_3951 n (by omega) (by omega) h2

private theorem grp_4001 (n : ℕ) (hlo : 4001 ≤ n) (hhi : n ≤ 5000) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  rcases Nat.lt_or_ge n 4051 with g4050 | g4050
  · exact blk_4001 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 4101 with g4100 | g4100
  · exact blk_4051 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 4151 with g4150 | g4150
  · exact blk_4101 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 4201 with g4200 | g4200
  · exact blk_4151 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 4251 with g4250 | g4250
  · exact blk_4201 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 4301 with g4300 | g4300
  · exact blk_4251 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 4351 with g4350 | g4350
  · exact blk_4301 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 4401 with g4400 | g4400
  · exact blk_4351 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 4451 with g4450 | g4450
  · exact blk_4401 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 4501 with g4500 | g4500
  · exact blk_4451 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 4551 with g4550 | g4550
  · exact blk_4501 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 4601 with g4600 | g4600
  · exact blk_4551 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 4651 with g4650 | g4650
  · exact blk_4601 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 4701 with g4700 | g4700
  · exact blk_4651 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 4751 with g4750 | g4750
  · exact blk_4701 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 4801 with g4800 | g4800
  · exact blk_4751 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 4851 with g4850 | g4850
  · exact blk_4801 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 4901 with g4900 | g4900
  · exact blk_4851 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 4951 with g4950 | g4950
  · exact blk_4901 n (by omega) (by omega) h2
  exact blk_4951 n (by omega) (by omega) h2

private theorem grp_5001 (n : ℕ) (hlo : 5001 ≤ n) (hhi : n ≤ 6000) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  rcases Nat.lt_or_ge n 5051 with g5050 | g5050
  · exact blk_5001 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 5101 with g5100 | g5100
  · exact blk_5051 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 5151 with g5150 | g5150
  · exact blk_5101 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 5201 with g5200 | g5200
  · exact blk_5151 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 5251 with g5250 | g5250
  · exact blk_5201 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 5301 with g5300 | g5300
  · exact blk_5251 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 5351 with g5350 | g5350
  · exact blk_5301 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 5401 with g5400 | g5400
  · exact blk_5351 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 5451 with g5450 | g5450
  · exact blk_5401 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 5501 with g5500 | g5500
  · exact blk_5451 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 5551 with g5550 | g5550
  · exact blk_5501 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 5601 with g5600 | g5600
  · exact blk_5551 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 5651 with g5650 | g5650
  · exact blk_5601 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 5701 with g5700 | g5700
  · exact blk_5651 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 5751 with g5750 | g5750
  · exact blk_5701 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 5801 with g5800 | g5800
  · exact blk_5751 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 5851 with g5850 | g5850
  · exact blk_5801 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 5901 with g5900 | g5900
  · exact blk_5851 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 5951 with g5950 | g5950
  · exact blk_5901 n (by omega) (by omega) h2
  exact blk_5951 n (by omega) (by omega) h2

private theorem small (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 6000) (h2 : n % 2 ≠ 0) :
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q := by
  rcases Nat.lt_or_ge n 1001 with g1000 | g1000
  · exact grp_1 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 2001 with g2000 | g2000
  · exact grp_1001 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 3001 with g3000 | g3000
  · exact grp_2001 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 4001 with g4000 | g4000
  · exact grp_3001 n (by omega) (by omega) h2
  rcases Nat.lt_or_ge n 5001 with g5000 | g5000
  · exact grp_4001 n (by omega) (by omega) h2
  exact grp_5001 n (by omega) (by omega) h2

/-- The finite range `n ≤ 6000` (proved below as `H1_holds`). -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 6000 → n % 2 ≠ 0 → 0 < n →
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q

/-- The open range `n > 6000`. -/
def H2 : Prop :=
  ∀ n : ℕ, 6000 < n → n % 2 ≠ 0 → 0 < n →
    ∃ r p q : ℕ, r < 6 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (2 * p + 3) ∧
      n + r = p ^ 2 + q

theorem H1_holds : H1 := fun n hle h2 h0 => small n (by omega) hle h2

theorem main : H1 → H2 → OMA.R_oeis_a258153_R1.H2 := by
  intro h1 h2 n hodd hpos
  by_cases hle : n ≤ 6000
  · exact h1 n hle hodd hpos
  · exact h2 n (by omega) hodd hpos

end OMA.R_oeis_a258153_R1_H2_R1
