import OMAReductions.R_OeisA234694_conjecture_5_R1_H2_R1

/-!
Bisect H1 band (6000, 7000] at n = 6500.
-/

namespace OMA.R_OeisA234694_conjecture_5_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 6000 < n → n ≤ 6500 → ∃ k, 0 < k ∧ k < n ∧
      let m := k + Nat.nth Nat.Prime (n - k - 1)
      Nat.Prime (Nat.nth Nat.Prime (m - 1) + m) ∧
      Nat.Prime (Nat.nth Nat.Prime (m - 1) - m)

def H2 : Prop :=
  ∀ n : ℕ, 6500 < n → n ≤ 7000 → ∃ k, 0 < k ∧ k < n ∧
      let m := k + Nat.nth Nat.Prime (n - k - 1)
      Nat.Prime (Nat.nth Nat.Prime (m - 1) + m) ∧
      Nat.Prime (Nat.nth Nat.Prime (m - 1) - m)

theorem main : H1 → H2 → OMA.R_OeisA234694_conjecture_5_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 6500
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA234694_conjecture_5_R1_H2_R1_H1_R1
