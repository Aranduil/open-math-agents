import OMAReductions.R_oeis_a266153_R1

namespace OMA.R_oeis_a266153_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1000 < n → n ≤ 1020 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ y ^ 3 = x ^ 4 + z ^ 2 + n

def H2 : Prop :=
  ∀ n : ℕ, 1020 < n →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ y ^ 3 = x ^ 4 + z ^ 2 + n

theorem main : H1 → H2 → OMA.R_oeis_a266153_R1.H2 := by
  intro h1 h2 n hgt
  by_cases hle : n ≤ 1020
  · exact h1 n hgt hle
  · exact h2 n (by omega)

end OMA.R_oeis_a266153_R1_H2_R1
