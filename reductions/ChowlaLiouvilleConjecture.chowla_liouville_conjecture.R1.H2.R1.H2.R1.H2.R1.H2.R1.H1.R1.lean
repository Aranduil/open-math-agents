import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (301, 602] at d = 451.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open ArithmeticFunction Finset

def H1 : Prop :=
  ∀ d : ℕ, 301 < d → d ≤ 451 → ∀ H : ℕ, 1 ≤ H → ∃ N₀ : ℕ, ∀ N ≥ N₀,
    (∑ x ∈ Icc 1 (2 * H * N),
      (∑ r ∈ Ioc H (2 * H), if x ≤ r * N then liouville (x + r * d) else 0) ^ 2) ≤
      2 * (H : ℤ) ^ 2 * N

def H2 : Prop :=
  ∀ d : ℕ, 451 < d → d ≤ 602 → ∀ H : ℕ, 1 ≤ H → ∃ N₀ : ℕ, ∀ N ≥ N₀,
    (∑ x ∈ Icc 1 (2 * H * N),
      (∑ r ∈ Ioc H (2 * H), if x ≤ r * N then liouville (x + r * d) else 0) ^ 2) ≤
      2 * (H : ℤ) ^ 2 * N

theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 d hlo hhi
  by_cases h : d ≤ 451
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h) hhi

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
