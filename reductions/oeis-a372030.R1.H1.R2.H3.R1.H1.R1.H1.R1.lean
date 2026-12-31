import OMAReductions.R_oeis_a372030_R1_H1_R2_H3_R1_H1_R1

/-!
Bisect H1 at v = 75.
-/

namespace OMA.R_oeis_a372030_R1_H1_R2_H3_R1_H1_R1_H1_R1

open OMA.S_oeis_a372030

def H1 : Prop :=
  ∀ v u : ℕ, v ≤ 75 → 0 < v → (∀ w > v, ∃ n : ℕ, 0 < n ∧ a n = w) → (∀ n : ℕ, 0 < n → a n ≠ v) →
    0 < u → (∀ n : ℕ, 0 < n → a n ≠ u) →
    (∀ w : ℕ, 0 < w → w < u → ∃ n : ℕ, 0 < n ∧ a n = w) → 400 < u →
    5 * (2 * u - (5 * u + 2) / 3) ≤
      8 * ({y : ℕ | (5 * u + 2) / 3 ≤ y ∧ y < 2 * u ∧
        ∃ w n : ℕ, 1 ≤ n ∧ 0 < w ∧ (∀ j : ℕ, 0 < j → a j ≠ w) ∧
          w < sInf {m : ℕ | 0 < m ∧ (∃ j : ℕ, 0 < j ∧ a j = m) ∧ m ∉ terms (n - 1)} ∧
          sInf {m : ℕ | 0 < m ∧ (∃ j : ℕ, 0 < j ∧ a j = m) ∧ m ∉ terms (n - 1)} < y ∧
          a n + w = y} : Set ℕ).ncard

def H2 : Prop :=
  ∀ v u : ℕ, 75 < v → v ≤ 150 → 0 < v → (∀ w > v, ∃ n : ℕ, 0 < n ∧ a n = w) → (∀ n : ℕ, 0 < n → a n ≠ v) →
    0 < u → (∀ n : ℕ, 0 < n → a n ≠ u) →
    (∀ w : ℕ, 0 < w → w < u → ∃ n : ℕ, 0 < n ∧ a n = w) → 400 < u →
    5 * (2 * u - (5 * u + 2) / 3) ≤
      8 * ({y : ℕ | (5 * u + 2) / 3 ≤ y ∧ y < 2 * u ∧
        ∃ w n : ℕ, 1 ≤ n ∧ 0 < w ∧ (∀ j : ℕ, 0 < j → a j ≠ w) ∧
          w < sInf {m : ℕ | 0 < m ∧ (∃ j : ℕ, 0 < j ∧ a j = m) ∧ m ∉ terms (n - 1)} ∧
          sInf {m : ℕ | 0 < m ∧ (∃ j : ℕ, 0 < j ∧ a j = m) ∧ m ∉ terms (n - 1)} < y ∧
          a n + w = y} : Set ℕ).ncard

theorem main : H1 → H2 → OMA.R_oeis_a372030_R1_H1_R2_H3_R1_H1_R1.H1 := by
  intro h1 h2 v u hhi
  by_cases h : v ≤ 75
  · exact h1 v u h
  · exact h2 v u (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a372030_R1_H1_R2_H3_R1_H1_R1_H1_R1
