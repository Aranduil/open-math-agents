import OMAReductions.R_oeis_a113191_R1_H3_R1_H2_R1_H2_R1

/-!
Refine H2 at u = 1200.
-/

namespace OMA.R_oeis_a113191_R1_H3_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a113191 (lucas)

def H1 : Prop :=
  ∀ u v a p : ℕ, 600 < u → u ≤ 1200 → v < u → Odd v → ¬ (lucas u).Coprime (lucas v) → p.Prime → 5 ≤ p →
    ¬ IsSquare a → ¬ (v % 12 = 3 ∧ ¬ 3 ∣ u) → lucas u * lucas v ≠ a ^ p

def H2 : Prop :=
  ∀ u v a p : ℕ, 1200 < u → v < u → Odd v → ¬ (lucas u).Coprime (lucas v) → p.Prime → 5 ≤ p →
    ¬ IsSquare a → ¬ (v % 12 = 3 ∧ ¬ 3 ∣ u) → lucas u * lucas v ≠ a ^ p

theorem main : H1 → H2 → OMA.R_oeis_a113191_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 u v a p hlo
  by_cases h : u ≤ 1200
  · exact h1 u v a p hlo h
  · exact h2 u v a p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a113191_R1_H3_R1_H2_R1_H2_R1_H2_R1
