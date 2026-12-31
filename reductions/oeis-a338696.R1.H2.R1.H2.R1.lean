import OMAReductions.R_oeis_a338696_R1_H2_R1

namespace OMA.R_oeis_a338696_R1_H2_R1_H2_R1

/-- The conditional claim in the class 3 modulo 4 through 65000. -/
def H1 : Prop := ∀ n : ℕ, 125 ≤ n → n ≤ 65000 → n % 4 = 3 →
  (¬ ∃ (x y : ℕ) (z : ℤ), -1 ≤ z ∧ z ≤ 1 ∧ (x:ℤ)^3 + (y:ℤ)^2 + z*(3*z+2) = (n:ℤ)) →
  ∃ (x y : ℕ) (z : ℤ), Odd x ∧ (z ≤ -2 ∨ 2 ≤ z) ∧ (x:ℤ)^3 + (y:ℤ)^2 + z*(3*z+2) = (n:ℤ)

/-- The conditional claim for the remaining inputs. -/
def H2 : Prop := ∀ n : ℕ, 65000 < n → n % 4 = 3 →
  (¬ ∃ (x y : ℕ) (z : ℤ), -1 ≤ z ∧ z ≤ 1 ∧ (x:ℤ)^3 + (y:ℤ)^2 + z*(3*z+2) = (n:ℤ)) →
  ∃ (x y : ℕ) (z : ℤ), Odd x ∧ (z ≤ -2 ∨ 2 ≤ z) ∧ (x:ℤ)^3 + (y:ℤ)^2 + z*(3*z+2) = (n:ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a338696_R1_H2_R1.H2 := by
  intro first rest n hlo hmod hsmall
  exact (le_or_gt n 65000).elim (fun h => first n hlo h hmod hsmall) (fun h => rest n h hmod hsmall)

end OMA.R_oeis_a338696_R1_H2_R1_H2_R1
