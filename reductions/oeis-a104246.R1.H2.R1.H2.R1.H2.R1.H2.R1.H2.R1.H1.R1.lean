import OMAReductions.R_oeis_a104246_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (15834689794, 31669379588] at n = 23752034691.
-/

namespace OMA.R_oeis_a104246_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 15834689794 < n → n ≤ 23752034691 → ¬ 2 ∣ n →
    ∃ m k r : ℕ, 24*n + 8*m = 4*k*(k+1)*(k+2) + 2*m^3 + 3*m*r ∧
      r < m^2 ∧ r % 4 = (2*m) % 4 ∧
      ∀ q ∈ r.primeFactors, q % 4 = 3 → Even (padicValNat q r)

def H2 : Prop :=
  ∀ n : ℕ, 23752034691 < n → n ≤ 31669379588 → ¬ 2 ∣ n →
    ∃ m k r : ℕ, 24*n + 8*m = 4*k*(k+1)*(k+2) + 2*m^3 + 3*m*r ∧
      r < m^2 ∧ r % 4 = (2*m) % 4 ∧
      ∀ q ∈ r.primeFactors, q % 4 = 3 → Even (padicValNat q r)

theorem main : H1 → H2 → OMA.R_oeis_a104246_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 23752034691
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a104246_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
