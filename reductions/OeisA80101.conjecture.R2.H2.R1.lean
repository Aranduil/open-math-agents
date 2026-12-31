import OMAReductions.R_OeisA80101_conjecture_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_OeisA80101_conjecture_R2_H2_R1

open OeisA80101

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → 10^18 ≤ Nat.nth Nat.Prime (n-1) →
    (Nat.nth Nat.Prime n - Nat.nth Nat.Prime (n-1))^2 ≤
      4 * Nat.nth Nat.Prime (n-1)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → 10^18 ≤ Nat.nth Nat.Prime (n-1) →
    (Nat.nth Nat.Prime n - Nat.nth Nat.Prime (n-1))^2 ≤
      4 * Nat.nth Nat.Prime (n-1)

theorem main : H1 → H2 → OMA.R_OeisA80101_conjecture_R2.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_OeisA80101_conjecture_R2_H2_R1
