import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1

-- Reduction CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R2.H3.R1.H3.R1.H3.R1.H2.R1.H4.R1.H1.R1 of step CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R2.H3.R1.H3.R1.H3.R1.H2.R1.H4.R1.H1
-- Credit: @adavidzh


namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (n k : ℕ), n % 2 = 0 → 600000 ≤ n →
  n % 8192 ∈ ([239, 283, 479, 667, 671, 743, 751, 767, 831, 1263, 1279, 1307, 1407, 1503, 1639, 1691, 1695, 1767, 1775, 1791, 1959, 2043, 2255, 2287] : List ℕ) →
  (0xffdfdfcfffd7ffffffddffffffdfffff0a0b8a098b8b8a018b8b8a0989898a08c7f7d776f7f7d576f6f6d7763777d75671413131314101417141317171403171f7f7d576f6f6d7763777d756c7f7d7768262e2e28062e2e282626262820282e2c5c500c5c5c504c4c4c5040505c504c5b7bfbeabb7b7b6bbb1bbbebab63fbebb101417141317171403171714131313146f6d7763777d756c7f7d776f7f7d576faeedefefaaedededaeec6eefaead8fefbdbdb5dd8dddf5d5b1fdf5ddbdfdf55df5fffffff77ffffff7fffffff7f7f3ff5b1fdf5ddbdfdf55dbdbdb5dd8dddf5dffdfdfcfffd7ffffffddffffffdfffff2e28262e2e28062e2e28262626282028faead8fefaeedefefaaedededaeec6eeebbb7bfbeabb7b7b6bbb1bbbebab63fbfbebbb7bfbeabb7b7b6bbb1bbbebab63413131314101417141317171403171715d5b1fdf5ddbdfdf55dbdbdb5dd8dddf9898a080a0b8a098b8b8a018b8b8a098dbdb5dd8dddf5d5b1fdf5ddbdfdf55dbc5040505c504c5c5c500c5c5c504c4c4 : ℕ).testBit (([239, 283, 479, 667, 671, 743, 751, 767, 831, 1263, 1279, 1307, 1407, 1503, 1639, 1691, 1695, 1767, 1775, 1791, 1959, 2043, 2255, 2287] : List ℕ).idxOf (n % 8192) * 128 + n / 8192 % 128) = true →
  5948 ≤ k →
  collatzStep^[k] n = n →
  let e := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card
  let o := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card
  2301 ≤ o →
  3647 ≤ e →
  1054 * o < 665 * e →
  1636 * e < 2593 * o →
  3 ^ o < 2 ^ e →
  2 ^ e * n ^ o ≤ (3 * n + 1) ^ o →
  ∃ i : ℕ, collatzStep^[i] n < n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n k : ℕ), n % 2 ≠ 0 → 600000 ≤ n →
  n % 8192 ∈ ([239, 283, 479, 667, 671, 743, 751, 767, 831, 1263, 1279, 1307, 1407, 1503, 1639, 1691, 1695, 1767, 1775, 1791, 1959, 2043, 2255, 2287] : List ℕ) →
  (0xffdfdfcfffd7ffffffddffffffdfffff0a0b8a098b8b8a018b8b8a0989898a08c7f7d776f7f7d576f6f6d7763777d75671413131314101417141317171403171f7f7d576f6f6d7763777d756c7f7d7768262e2e28062e2e282626262820282e2c5c500c5c5c504c4c4c5040505c504c5b7bfbeabb7b7b6bbb1bbbebab63fbebb101417141317171403171714131313146f6d7763777d756c7f7d776f7f7d576faeedefefaaedededaeec6eefaead8fefbdbdb5dd8dddf5d5b1fdf5ddbdfdf55df5fffffff77ffffff7fffffff7f7f3ff5b1fdf5ddbdfdf55dbdbdb5dd8dddf5dffdfdfcfffd7ffffffddffffffdfffff2e28262e2e28062e2e28262626282028faead8fefaeedefefaaedededaeec6eeebbb7bfbeabb7b7b6bbb1bbbebab63fbfbebbb7bfbeabb7b7b6bbb1bbbebab63413131314101417141317171403171715d5b1fdf5ddbdfdf55dbdbdb5dd8dddf9898a080a0b8a098b8b8a018b8b8a098dbdb5dd8dddf5d5b1fdf5ddbdfdf55dbc5040505c504c5c5c500c5c5c504c4c4 : ℕ).testBit (([239, 283, 479, 667, 671, 743, 751, 767, 831, 1263, 1279, 1307, 1407, 1503, 1639, 1691, 1695, 1767, 1775, 1791, 1959, 2043, 2255, 2287] : List ℕ).idxOf (n % 8192) * 128 + n / 8192 % 128) = true →
  5948 ≤ k →
  collatzStep^[k] n = n →
  let e := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card
  let o := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card
  2301 ≤ o →
  3647 ≤ e →
  1054 * o < 665 * e →
  1636 * e < 2593 * o →
  3 ^ o < 2 ^ e →
  2 ^ e * n ^ o ≤ (3 * n + 1) ^ o →
  ∃ i : ℕ, collatzStep^[i] n < n

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n k
  by_cases hc : n % 2 = 0
  · exact @h1 n k hc
  · exact @h2 n k hc

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1
