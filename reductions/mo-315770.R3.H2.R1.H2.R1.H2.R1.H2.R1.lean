import OMAReductions.R_mo_315770_R3_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at m = 1200.
-/

namespace OMA.R_mo_315770_R3_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.R_mo_315770_R3

def H1 : Prop :=
  ∀ m p : ℕ, 600 < m → m ≤ 1200 → 1 < m → ¬ IsPrimePow m → p.Prime → (∀ q ∈ m.primeFactors, q ≤ p) →
    p*m+1 ∣ Nat.lcm (m.divisors.lcm fun d => d+1)
      ((m.divisors.erase 1).lcm fun d => d-1) → ∃ r ∈ m.divisors.erase m, ¬ p*r+1 ∣ Nat.lcm (m.divisors.lcm fun s => s+1)
      ((m.divisors.erase r).lcm fun s => Nat.dist r s / Nat.gcd r (Nat.dist r s))

def H2 : Prop :=
  ∀ m p : ℕ, 1200 < m → 1 < m → ¬ IsPrimePow m → p.Prime → (∀ q ∈ m.primeFactors, q ≤ p) →
    p*m+1 ∣ Nat.lcm (m.divisors.lcm fun d => d+1)
      ((m.divisors.erase 1).lcm fun d => d-1) → ∃ r ∈ m.divisors.erase m, ¬ p*r+1 ∣ Nat.lcm (m.divisors.lcm fun s => s+1)
      ((m.divisors.erase r).lcm fun s => Nat.dist r s / Nat.gcd r (Nat.dist r s))

theorem main : H1 → H2 → OMA.R_mo_315770_R3_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m p hlo
  by_cases h : m ≤ 1200
  · exact h1 m p hlo h
  · exact h2 m p (Nat.lt_of_not_ge h)

end OMA.R_mo_315770_R3_H2_R1_H2_R1_H2_R1_H2_R1
