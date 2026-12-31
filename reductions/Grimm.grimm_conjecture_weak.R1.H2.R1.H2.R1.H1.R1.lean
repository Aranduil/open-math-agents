import OMAReductions.R_Grimm_grimm_conjecture_weak_R1_H2_R1_H2_R1

/-!
Bisect H1 at j = 150.
-/

namespace OMA.R_Grimm_grimm_conjecture_weak_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ j : ℕ, j ≤ 150 → 9 ≤ Nat.nth Nat.Prime (j + 1) - Nat.nth Nat.Prime j →
    (Nat.nth Nat.Prime (j + 1) - Nat.nth Nat.Prime j - 1) ^ 2 ≤
      (Nat.log 2 (Nat.nth Nat.Prime j + 1)) ^ 5

def H2 : Prop :=
  ∀ j : ℕ, 150 < j → j ≤ 300 → 9 ≤ Nat.nth Nat.Prime (j + 1) - Nat.nth Nat.Prime j →
    (Nat.nth Nat.Prime (j + 1) - Nat.nth Nat.Prime j - 1) ^ 2 ≤
      (Nat.log 2 (Nat.nth Nat.Prime j + 1)) ^ 5

theorem main : H1 → H2 → OMA.R_Grimm_grimm_conjecture_weak_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 j hhi
  by_cases h : j ≤ 150
  · exact h1 j h
  · exact h2 j (Nat.lt_of_not_ge h) hhi

end OMA.R_Grimm_grimm_conjecture_weak_R1_H2_R1_H2_R1_H1_R1
