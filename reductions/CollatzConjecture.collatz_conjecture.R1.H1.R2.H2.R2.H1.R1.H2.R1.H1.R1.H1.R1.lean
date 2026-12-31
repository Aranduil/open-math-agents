import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H1_R1_H2_R1_H1_R1

-- Reduction CollatzConjecture.collatz_conjecture.R1.H1.R2.H2.R2.H1.R1.H2.R1.H1.R1.H1.R1 of step CollatzConjecture.collatz_conjecture.R1.H1.R2.H2.R2.H1.R1.H2.R1.H1.R1.H1
-- Credit: @adavidzh


namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1

open Function CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H1_R1_H2_R1_H1_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 300 < n → n%4608 ∈ ([31, 91, 103, 127, 283, 415, 511, 559, 583, 667, 679, 703,
      751, 763, 799, 859, 871, 1051, 1135, 1183, 1255, 1279, 1327, 1351,
      1447, 1471, 1519, 1531, 1567, 1627, 1639, 1663, 1819, 1951, 2047, 2095,
      2119, 2203, 2215, 2239, 2287, 2299, 2335, 2395, 2407, 2587, 2671, 2719,
      2791, 2815, 2863, 2887, 2983, 3007, 3055, 3067, 3103, 3163, 3175, 3199,
      3355, 3487, 3583, 3631, 3655, 3739, 3751, 3775, 3823, 3835, 3871, 3931,
      3943, 4123, 4207, 4255, 4327, 4351, 4399, 4423, 4519, 4543, 4591, 4603] : List ℕ) → n%9=1 → n%27=1 →
    (∀ k l u v : ℕ, n=3^k*u+1 → 0 < l → 4^k*2^l≤3^(k+l) →
      4^k*u+2=3^l*v → (2^l*v)%3≠1 → False) →
    (∀ k e l u v : ℕ, 3≤e → 0 < l → n=3^k*u+1 →
      4^k*2^(e+l)≤3^(k+l+1) → 2^e*(4^k*u+1)+2=3^(l+1)*v →
      (2^l*v)%3≠1 → False) →
    (∃ B : ℕ, ∀ t : ℕ, collatzStep^[t] n ≤ B) ∨
    (∃ m i j : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ collatzStep^[i] n = collatzStep^[j] m)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 300 < n → n%4608 ∈ ([31, 91, 103, 127, 283, 415, 511, 559, 583, 667, 679, 703,
      751, 763, 799, 859, 871, 1051, 1135, 1183, 1255, 1279, 1327, 1351,
      1447, 1471, 1519, 1531, 1567, 1627, 1639, 1663, 1819, 1951, 2047, 2095,
      2119, 2203, 2215, 2239, 2287, 2299, 2335, 2395, 2407, 2587, 2671, 2719,
      2791, 2815, 2863, 2887, 2983, 3007, 3055, 3067, 3103, 3163, 3175, 3199,
      3355, 3487, 3583, 3631, 3655, 3739, 3751, 3775, 3823, 3835, 3871, 3931,
      3943, 4123, 4207, 4255, 4327, 4351, 4399, 4423, 4519, 4543, 4591, 4603] : List ℕ) → n%9=1 → n%27=1 →
    (∀ k l u v : ℕ, n=3^k*u+1 → 0 < l → 4^k*2^l≤3^(k+l) →
      4^k*u+2=3^l*v → (2^l*v)%3≠1 → False) →
    (∀ k e l u v : ℕ, 3≤e → 0 < l → n=3^k*u+1 →
      4^k*2^(e+l)≤3^(k+l+1) → 2^e*(4^k*u+1)+2=3^(l+1)*v →
      (2^l*v)%3≠1 → False) →
    (∃ B : ℕ, ∀ t : ℕ, collatzStep^[t] n ≤ B) ∨
    (∃ m i j : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ collatzStep^[i] n = collatzStep^[j] m)

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1
