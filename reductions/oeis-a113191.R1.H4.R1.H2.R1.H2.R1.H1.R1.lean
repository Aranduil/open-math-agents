import OMAReductions.R_oeis_a113191_R1_H4_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at n = 450.
-/

namespace OMA.R_oeis_a113191_R1_H4_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a113191 (lucas)

def H1 : Prop :=
  ∀ n k a p : ℕ, 300 < n → n ≤ 450 → p.Prime → 5 ≤ p → ¬ IsSquare a → 27 < a ^ p → 1 ≤ k →
    (lucas (n + (2 * k + 3)) + 8 - lucas n) % 8 ∉ ({2, 4, 6} : Finset ℕ) →
    lucas (n + (2 * k + 3)) ≠ lucas n + a ^ p

def H2 : Prop :=
  ∀ n k a p : ℕ, 450 < n → n ≤ 600 → p.Prime → 5 ≤ p → ¬ IsSquare a → 27 < a ^ p → 1 ≤ k →
    (lucas (n + (2 * k + 3)) + 8 - lucas n) % 8 ∉ ({2, 4, 6} : Finset ℕ) →
    lucas (n + (2 * k + 3)) ≠ lucas n + a ^ p

theorem main : H1 → H2 → OMA.R_oeis_a113191_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n k a p hlo hhi
  by_cases h : n ≤ 450
  · exact h1 n k a p hlo h
  · exact h2 n k a p (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a113191_R1_H4_R1_H2_R1_H2_R1_H1_R1
