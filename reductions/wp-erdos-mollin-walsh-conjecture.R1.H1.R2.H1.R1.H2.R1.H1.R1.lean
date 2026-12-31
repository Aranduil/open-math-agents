import OMAReductions.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at d = 450.
-/

namespace OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2_H1_R1_H2_R1_H1_R1

open OMA.S_wp_erdos_mollin_walsh_conjecture

def H1 : Prop :=
  ∀ d : ℕ, 300 < d → d ≤ 450 → Squarefree d → d % 8 = 7 → d ≠ 209991 →
    (∀ k ∈ ({d.sqrt, d.sqrt+1} : Finset ℕ), ∀ t : ℤ, ((d:ℤ)-(k:ℤ)^2)*t = 2*k → (d:ℤ) ∣ t) →
    ∃ X Y : ℕ, 0 < Y ∧ X^2 = 1+d*Y^2 ∧
      ∀ s z : ℕ, s^2 ∈ X.divisors ∪ Y.divisors → d*z ∈ Y.divisors →
        4 ∣ s^2 → s^4 ≠ 1+d^3*z^2

def H2 : Prop :=
  ∀ d : ℕ, 450 < d → d ≤ 600 → Squarefree d → d % 8 = 7 → d ≠ 209991 →
    (∀ k ∈ ({d.sqrt, d.sqrt+1} : Finset ℕ), ∀ t : ℤ, ((d:ℤ)-(k:ℤ)^2)*t = 2*k → (d:ℤ) ∣ t) →
    ∃ X Y : ℕ, 0 < Y ∧ X^2 = 1+d*Y^2 ∧
      ∀ s z : ℕ, s^2 ∈ X.divisors ∪ Y.divisors → d*z ∈ Y.divisors →
        4 ∣ s^2 → s^4 ≠ 1+d^3*z^2

theorem main : H1 → H2 → OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 d hlo hhi
  by_cases h : d ≤ 450
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h) hhi

end OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2_H1_R1_H2_R1_H1_R1
