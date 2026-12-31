import OMAReductions.R_oeis_a352923_R1_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at n = 450.
-/

namespace OMA.R_oeis_a352923_R1_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a352923

def H1 : Prop :=
  ∀ n s : ℕ, 300 < n → n ≤ 450 → 6 ≤ n → Even n → 2 ^ n - 1 ≤ s → c s = 2 ^ n - 1 →
    2 ^ n ∣ c (s - 1) → 2 ^ n ∣ c (s + 1) →
    c (s - 1) / 2 ^ n < n →
    (∃ i < s, 1 ≤ i ∧ c i = 2 ^ n) →
    (∀ x : ℕ, 1 ≤ x → x < 2 ^ n - 1 → ∃ i < s, 1 ≤ i ∧ c i = x) →
    (∀ u v : ℕ, 1 ≤ u → 1 ≤ v → c u &&& c v = c u → u ≤ v) →
    Set.BijOn c (Set.Ici 1) (Set.Ici 1) →
    ∀ q : ℕ, 2 ≤ q → q < n → ∃ i < s, 1 ≤ i ∧ c i = q * 2 ^ n

def H2 : Prop :=
  ∀ n s : ℕ, 450 < n → n ≤ 600 → 6 ≤ n → Even n → 2 ^ n - 1 ≤ s → c s = 2 ^ n - 1 →
    2 ^ n ∣ c (s - 1) → 2 ^ n ∣ c (s + 1) →
    c (s - 1) / 2 ^ n < n →
    (∃ i < s, 1 ≤ i ∧ c i = 2 ^ n) →
    (∀ x : ℕ, 1 ≤ x → x < 2 ^ n - 1 → ∃ i < s, 1 ≤ i ∧ c i = x) →
    (∀ u v : ℕ, 1 ≤ u → 1 ≤ v → c u &&& c v = c u → u ≤ v) →
    Set.BijOn c (Set.Ici 1) (Set.Ici 1) →
    ∀ q : ℕ, 2 ≤ q → q < n → ∃ i < s, 1 ≤ i ∧ c i = q * 2 ^ n

theorem main : H1 → H2 → OMA.R_oeis_a352923_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 n s hlo hhi
  by_cases h : n ≤ 450
  · exact h1 n s hlo h
  · exact h2 n s (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a352923_R1_H1_R1_H2_R1_H1_R1
