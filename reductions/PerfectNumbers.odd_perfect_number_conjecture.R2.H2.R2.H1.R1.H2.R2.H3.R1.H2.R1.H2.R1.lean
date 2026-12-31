import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R2_H3_R1_H2_R1

/-!
Refine H2 at D = 3700.
-/

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1

open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ D : ℕ, 1850 < D → D ≤ 3700 → Odd D → ¬3 ∣ D →
    (∀ r : ℕ, r.Prime → r ∣ D → r^4 ∣ D) →
    IsSquare D →
    ∀ s : ℕ, s.Prime → 5 ≤ s → s % 3 = 2 → s^2 ∣ sigma 1 D →
    ∀ q : ℕ, q.Prime → q % 12 = 1 → q ∣ s^2+s+1 → ¬q ∣ sigma 1 D → (q+1)/2 ≤ D →
    ∀ Y : ℕ, Y ∣ sigma 1 D * ((q+1)/2) →
    Odd Y → D.Coprime Y →
    (∀ r : ℕ, r.Prime → r ∣ Y → r % 3 = 2 ∧ r^2 ∣ Y ∧ ¬r^3 ∣ Y) →
    ¬q ∣ D*Y → Y < 2*D^2 → q*D*Y < 4*D^4 →
    s^2 ∣ Y → sigma 1 D * ((q+1)/2) * sigma 1 Y ≠ q*D*Y

def H2 : Prop :=
  ∀ D : ℕ, 3700 < D → Odd D → ¬3 ∣ D →
    (∀ r : ℕ, r.Prime → r ∣ D → r^4 ∣ D) →
    IsSquare D →
    ∀ s : ℕ, s.Prime → 5 ≤ s → s % 3 = 2 → s^2 ∣ sigma 1 D →
    ∀ q : ℕ, q.Prime → q % 12 = 1 → q ∣ s^2+s+1 → ¬q ∣ sigma 1 D → (q+1)/2 ≤ D →
    ∀ Y : ℕ, Y ∣ sigma 1 D * ((q+1)/2) →
    Odd Y → D.Coprime Y →
    (∀ r : ℕ, r.Prime → r ∣ Y → r % 3 = 2 ∧ r^2 ∣ Y ∧ ¬r^3 ∣ Y) →
    ¬q ∣ D*Y → Y < 2*D^2 → q*D*Y < 4*D^4 →
    s^2 ∣ Y → sigma 1 D * ((q+1)/2) * sigma 1 Y ≠ q*D*Y

theorem main : H1 → H2 → OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2 D hlo
  by_cases h : D ≤ 3700
  · exact h1 D hlo h
  · exact h2 D (Nat.lt_of_not_ge h)

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1
