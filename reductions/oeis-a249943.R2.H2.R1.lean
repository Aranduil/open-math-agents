import OMAReductions.R_oeis_a249943_R2

-- Reduction oeis-a249943.R2.H2.R1 of step oeis-a249943.R2.H2
-- Credit: @Pampasgras
-- Split H2 at p = 300: H1 = primes 7 < p ≤ 300 (a finite check), H2 = primes p > 300.
-- Both keep the parent hypothesis word for word apart from the bound on p.

namespace OMA.R_oeis_a249943_R2_H2_R1

open OMA.S_oeis_a249943

def H1 : Prop := ∀ j p : ℕ, p.Prime → 7 < p → p ≤ 300 →
  p ∣ OMA.S_oeis_a249943.next (terms j) → (∀ z ∈ terms j, ¬ p ∣ z) →
  ∀ m : ℕ, 0 < m → m < p → 1 < Nat.gcd m (OMA.S_oeis_a249943.next (terms j)) →
    m ∈ terms j

def H2 : Prop := ∀ j p : ℕ, p.Prime → 300 < p →
  p ∣ OMA.S_oeis_a249943.next (terms j) → (∀ z ∈ terms j, ¬ p ∣ z) →
  ∀ m : ℕ, 0 < m → m < p → 1 < Nat.gcd m (OMA.S_oeis_a249943.next (terms j)) →
    m ∈ terms j

theorem main : H1 → H2 → OMA.R_oeis_a249943_R2.H2 := by
  intro h1 h2 j p hp hlo
  by_cases hle : p ≤ 300
  · exact h1 j p hp hlo hle
  · exact h2 j p hp (by omega)

end OMA.R_oeis_a249943_R2_H2_R1
