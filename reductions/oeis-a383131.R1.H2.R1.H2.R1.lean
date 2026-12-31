import OMAReductions.R_oeis_a383131_R1_H2_R1

/-!
In the residue class 11 modulo 16, five iterations give (27n + 7)/4.
Separate the inputs for which that value is a signed power of two.
-/

namespace OMA.R_oeis_a383131_R1_H2_R1_H2_R1

open OMA.S_oeis_a383131

def H1 : Prop :=
  (∀ n : ℤ, n % 16 = 11 →
    (∃ j : ℕ, 27 * n + 7 = 4 * (2 : ℤ)^j ∨ 27 * n + 7 = -(4 * (2 : ℤ)^j)) →
    ∃ k : ℕ, f^[k] n = 1) ∧
  ∀ j : ℕ,
    let positive := ((2 : ℤ)^(18*j + 16) - 7) / 27
    let negative := (-(2 : ℤ)^(18*j + 7) - 7) / 27
    (positive % 16 = 11 ∧ ∃ k : ℕ, f^[k] positive = 1) ∧
    (negative % 16 = 11 ∧ ∃ k : ℕ, f^[k] negative = 1)

def H2 : Prop :=
  ∀ n : ℤ, n % 16 = 11 → (n < -20000 ∨ 20000 < n) →
    (¬ ∃ j : ℕ, 27 * n + 7 = 4 * (2 : ℤ)^j ∨ 27 * n + 7 = -(4 * (2 : ℤ)^j)) →
    ∃ k : ℕ, f^[k] n = 1

theorem main : H1 → H2 → OMA.R_oeis_a383131_R1_H2_R1.H2 := by
  intro h1 h2 n hr ht
  by_cases hp : ∃ j : ℕ, 27 * n + 7 = 4 * (2 : ℤ)^j ∨ 27 * n + 7 = -(4 * (2 : ℤ)^j)
  · exact h1.1 n hr hp
  · exact h2 n hr ht hp

end OMA.R_oeis_a383131_R1_H2_R1_H2_R1
