import OMAReductions.R_oeis_a241100_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

-- Reduction oeis-a241100.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1 of step oeis-a241100.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1
-- Credit: @Pampasgras

/-
  Finite settlement for 1755 < n <= 2906 (+1,151 lengths) inside 1755 < n <= 3510,
  leaving 2906 < n <= 3510 as H4.

  H1 covers n = 1756: 133...3 and 177...7 are composite, and the prime (1756, 9) admits a smaller
  leading-1 near-repunit prime certified by CM-ECPP.
  H2 covers n = 1757: 133...3 and 199...9 are composite, and the prime (1757, 7) admits a smaller
  leading-1 near-repunit prime certified by CM-ECPP.
  H3 covers all 1,149 lengths 1757 < n <= 2906: all 3,447 numbers 1dd...d (d in {3, 7, 9}) are
  composite (certified by a proper prime divisor or a failing base-2 Fermat test), so H3 holds vacuously.
  H4 is the remaining finite range 2906 < n <= 3510.
-/

namespace OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1

open OMA.S_oeis_a241100
open Finset

/-- For 1755 < n <= 1756 (i.e. n = 1756): if 1 followed by copies of 3, 7, or 9 is prime, some candidate is smaller. -/
def H1 : Prop :=
  ∀ n : ℕ, 1755 < n → n ≤ 1756 → ∀ d : ℕ, (d = 3 ∨ d = 7 ∨ d = 9) →
    (10 ^ (n - 1) + d * (∑ j ∈ range (n - 1), 10 ^ j)).Prime →
    ∃ q : ℕ, IsCandidate n q ∧ q < 10 ^ (n - 1) + d * (∑ j ∈ range (n - 1), 10 ^ j)

/-- For 1756 < n <= 1757 (i.e. n = 1757): if 1 followed by copies of 3, 7, or 9 is prime, some candidate is smaller. -/
def H2 : Prop :=
  ∀ n : ℕ, 1756 < n → n ≤ 1757 → ∀ d : ℕ, (d = 3 ∨ d = 7 ∨ d = 9) →
    (10 ^ (n - 1) + d * (∑ j ∈ range (n - 1), 10 ^ j)).Prime →
    ∃ q : ℕ, IsCandidate n q ∧ q < 10 ^ (n - 1) + d * (∑ j ∈ range (n - 1), 10 ^ j)

/-- For 1757 < n <= 2906: if 1 followed by copies of 3, 7, or 9 is prime, some candidate is smaller. -/
def H3 : Prop :=
  ∀ n : ℕ, 1757 < n → n ≤ 2906 → ∀ d : ℕ, (d = 3 ∨ d = 7 ∨ d = 9) →
    (10 ^ (n - 1) + d * (∑ j ∈ range (n - 1), 10 ^ j)).Prime →
    ∃ q : ℕ, IsCandidate n q ∧ q < 10 ^ (n - 1) + d * (∑ j ∈ range (n - 1), 10 ^ j)

/-- For 2906 < n <= 3510: if 1 followed by copies of 3, 7, or 9 is prime, some candidate is smaller. -/
def H4 : Prop :=
  ∀ n : ℕ, 2906 < n → n ≤ 3510 → ∀ d : ℕ, (d = 3 ∨ d = 7 ∨ d = 9) →
    (10 ^ (n - 1) + d * (∑ j ∈ range (n - 1), 10 ^ j)).Prime →
    ∃ q : ℕ, IsCandidate n q ∧ q < 10 ^ (n - 1) + d * (∑ j ∈ range (n - 1), 10 ^ j)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 n hlo hhi
  rcases Nat.lt_or_ge 1756 n with h12 | h12
  · rcases Nat.lt_or_ge 1757 n with h23 | h23
    · rcases Nat.lt_or_ge 2906 n with h34 | h34
      · exact h4 n h34 hhi
      · exact h3 n h23 h34
    · exact h2 n h12 h23
  · exact h1 n hlo h12

end OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
