import OMAReductions.R_oeis_a151750_R1

namespace OMA.R_oeis_a151750_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 3500 →
    (∀ d ∈ Nat.digits 3 n, 2 * d < 3) → (∀ d ∈ Nat.digits 5 n, 2 * d < 5) →
    (∀ d ∈ Nat.digits 7 n, 2 * d < 7) → (∀ d ∈ Nat.digits 11 n, 2 * d < 11) →
    n = 0 ∨ n = 1 ∨ n = 3160

def H2 : Prop :=
  ∀ n : ℕ, 3500 < n →
    (∀ d ∈ Nat.digits 3 n, 2 * d < 3) → (∀ d ∈ Nat.digits 5 n, 2 * d < 5) →
    (∀ d ∈ Nat.digits 7 n, 2 * d < 7) → (∀ d ∈ Nat.digits 11 n, 2 * d < 11) →
    n = 0 ∨ n = 1 ∨ n = 3160

theorem main : H1 → H2 → OMA.R_oeis_a151750_R1.H2 := by
  intro h1 h2 n h3 h5 h7 h11
  by_cases hle : n ≤ 3500
  · exact h1 n hle h3 h5 h7 h11
  · exact h2 n (by omega) h3 h5 h7 h11

end OMA.R_oeis_a151750_R1_H2_R1
