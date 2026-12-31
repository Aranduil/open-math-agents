import OMAReductions.R_oeis_a232269_R1

/-!
Split tail 1000 < n at n = 2000.
-/

namespace OMA.R_oeis_a232269_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1000 < n → n ≤ 2000 → ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 2 * n + 1 ∧ Nat.Prime (x ^ 3 + y ^ 2)

def H2 : Prop :=
  ∀ n : ℕ, 2000 < n → ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = 2 * n + 1 ∧ Nat.Prime (x ^ 3 + y ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a232269_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 2000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a232269_R1_H2_R1
