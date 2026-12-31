import OMAReductions.R_oeis_a386888_R1_H1_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_oeis_a386888_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → Odd n → 905 < n →
    ∃ u v : ℕ, OMA.S_oeis_a386888.isSumThreeConsecutivePrimes u ∧
      OMA.S_oeis_a386888.isSumThreeConsecutivePrimes v ∧ v ≤ n / 2 ∧ u + 2 * v = n

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → Odd n → 905 < n →
    ∃ u v : ℕ, OMA.S_oeis_a386888.isSumThreeConsecutivePrimes u ∧
      OMA.S_oeis_a386888.isSumThreeConsecutivePrimes v ∧ v ≤ n / 2 ∧ u + 2 * v = n

theorem main : H1 → H2 → OMA.R_oeis_a386888_R1_H1_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a386888_R1_H1_R1_H1_R1
