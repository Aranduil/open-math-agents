import OMAReductions.R_oeis_a113191_R1_H4_R3_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_oeis_a113191_R1_H4_R3_H2_R1_H1_R1

open OMA.S_oeis_a113191 (lucas IsPerfectPower)
open OMA.S_oeis_a113191 (lucas)

def H1 : Prop :=
  ∀ n k a p : ℕ, n ≤ 150 → p.Prime → 3 < p → ¬ IsSquare a → 27 < a ^ p → 0 < k →
    23 < n + (2 * k + 3) →
    (lucas (n + (2 * k + 3)) - lucas n) % 8 ≠ 2 →
    (lucas (n + (2 * k + 3)) - lucas n) % 8 ≠ 4 →
    (lucas (n + (2 * k + 3)) - lucas n) % 8 ≠ 6 →
      lucas (n + (2 * k + 3)) ≠ lucas n + a ^ p

/-! ## The mod-8 obstruction -/

def H2 : Prop :=
  ∀ n k a p : ℕ, 150 < n → n ≤ 300 → p.Prime → 3 < p → ¬ IsSquare a → 27 < a ^ p → 0 < k →
    23 < n + (2 * k + 3) →
    (lucas (n + (2 * k + 3)) - lucas n) % 8 ≠ 2 →
    (lucas (n + (2 * k + 3)) - lucas n) % 8 ≠ 4 →
    (lucas (n + (2 * k + 3)) - lucas n) % 8 ≠ 6 →
      lucas (n + (2 * k + 3)) ≠ lucas n + a ^ p

/-! ## The mod-8 obstruction -/

theorem main : H1 → H2 → OMA.R_oeis_a113191_R1_H4_R3_H2_R1.H1 := by
  intro h1 h2 n k a p hhi
  by_cases h : n ≤ 150
  · exact h1 n k a p h
  · exact h2 n k a p (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a113191_R1_H4_R3_H2_R1_H1_R1
