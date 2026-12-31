import OMAReductions.R_mse_468037_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at q = 450.
-/

namespace OMA.R_mse_468037_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ q k m r : ℕ, 300 < q → q ≤ 450 → q.Prime → q % 4 = 1 → 5 ≤ k → k % 4 = 1 → q.Coprime m →
    Odd (q ^ k * m ^ 2) → Nat.Perfect (q ^ k * m ^ 2) → r.Prime → r ∣ m →
    (r : ZMod 101) ^ 25 = 1 → (r < 101 → r ∈ ([5, 19, 31, 37, 71, 79, 97] : List ℕ)) →
    ¬ 101 ∣ sigma 1 (r ^ (2 * m.factorization r))

def H2 : Prop :=
  ∀ q k m r : ℕ, 450 < q → q ≤ 600 → q.Prime → q % 4 = 1 → 5 ≤ k → k % 4 = 1 → q.Coprime m →
    Odd (q ^ k * m ^ 2) → Nat.Perfect (q ^ k * m ^ 2) → r.Prime → r ∣ m →
    (r : ZMod 101) ^ 25 = 1 → (r < 101 → r ∈ ([5, 19, 31, 37, 71, 79, 97] : List ℕ)) →
    ¬ 101 ∣ sigma 1 (r ^ (2 * m.factorization r))

theorem main : H1 → H2 → OMA.R_mse_468037_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 q k m r hlo hhi
  by_cases h : q ≤ 450
  · exact h1 q k m r hlo h
  · exact h2 q k m r (Nat.lt_of_not_ge h) hhi

end OMA.R_mse_468037_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
