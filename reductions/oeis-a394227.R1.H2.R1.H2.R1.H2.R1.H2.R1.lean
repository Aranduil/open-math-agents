import OMAReductions.R_oeis_a394227_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at m = 1200.
-/

namespace OMA.R_oeis_a394227_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 600 < m → m ≤ 1200 → 10 ^ 65 < m →
    ∃ stem cap : List ℕ,
      stem ++ cap ≠ [] ∧
      m < Nat.ofDigits 10 (stem ++ cap) ∧
      (∀ d ∈ stem, d = 2 ∨ d = 3 ∨ d = 6) ∧
      (∀ d ∈ cap, d = 2 ∨ d = 3 ∨ d = 6) ∧
      cap.count 2 + cap.count 6 = stem.count 3 ∧
      2 ^ stem.length ∣ Nat.ofDigits 10 stem ∧
      3 ^ (cap.length + stem.count 6 + cap.count 6) ∣
        (Nat.ofDigits 10 stem + 10 ^ stem.length * Nat.ofDigits 10 cap)

def H2 : Prop :=
  ∀ m : ℕ, 1200 < m → 10 ^ 65 < m →
    ∃ stem cap : List ℕ,
      stem ++ cap ≠ [] ∧
      m < Nat.ofDigits 10 (stem ++ cap) ∧
      (∀ d ∈ stem, d = 2 ∨ d = 3 ∨ d = 6) ∧
      (∀ d ∈ cap, d = 2 ∨ d = 3 ∨ d = 6) ∧
      cap.count 2 + cap.count 6 = stem.count 3 ∧
      2 ^ stem.length ∣ Nat.ofDigits 10 stem ∧
      3 ^ (cap.length + stem.count 6 + cap.count 6) ∣
        (Nat.ofDigits 10 stem + 10 ^ stem.length * Nat.ofDigits 10 cap)

theorem main : H1 → H2 → OMA.R_oeis_a394227_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 1200
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a394227_R1_H2_R1_H2_R1_H2_R1_H2_R1
