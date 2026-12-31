import OMAReductions.R_oeis_a352923_R1_H1_R1_H1_R1

/-!
Refine H2 at n = 300.
-/

namespace OMA.R_oeis_a352923_R1_H1_R1_H1_R1_H2_R1

open OMA.S_oeis_a352923

def H1 : Prop :=
  ∀ n s : ℕ, 150 < n → n ≤ 300 → n ≤ 300 → 6 ≤ n → Even n → 2 ^ n - 1 ≤ s → c s = 2 ^ n - 1 →
    2 ^ n ∣ c (s - 1) → 2 ^ n ∣ c (s + 1) →
    c (s - 1) / 2 ^ n < n →
    (∃ i < s, 1 ≤ i ∧ c i = 2 ^ n) →
    (∀ x : ℕ, 1 ≤ x → x < 2 ^ n - 1 → ∃ i < s, 1 ≤ i ∧ c i = x) →
    (∀ u v : ℕ, 1 ≤ u → 1 ≤ v → c u &&& c v = c u → u ≤ v) →
    Set.BijOn c (Set.Ici 1) (Set.Ici 1) →
    ∀ q : ℕ, 2 ≤ q → q < n → ∃ i < s, 1 ≤ i ∧ c i = q * 2 ^ n

def H2 : Prop :=
  ∀ n s : ℕ, 300 < n → n ≤ 300 → 6 ≤ n → Even n → 2 ^ n - 1 ≤ s → c s = 2 ^ n - 1 →
    2 ^ n ∣ c (s - 1) → 2 ^ n ∣ c (s + 1) →
    c (s - 1) / 2 ^ n < n →
    (∃ i < s, 1 ≤ i ∧ c i = 2 ^ n) →
    (∀ x : ℕ, 1 ≤ x → x < 2 ^ n - 1 → ∃ i < s, 1 ≤ i ∧ c i = x) →
    (∀ u v : ℕ, 1 ≤ u → 1 ≤ v → c u &&& c v = c u → u ≤ v) →
    Set.BijOn c (Set.Ici 1) (Set.Ici 1) →
    ∀ q : ℕ, 2 ≤ q → q < n → ∃ i < s, 1 ≤ i ∧ c i = q * 2 ^ n

theorem main : H1 → H2 → OMA.R_oeis_a352923_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 n s hlo
  by_cases h : n ≤ 300
  · exact h1 n s hlo h
  · exact h2 n s (Nat.lt_of_not_ge h)

end OMA.R_oeis_a352923_R1_H1_R1_H1_R1_H2_R1
