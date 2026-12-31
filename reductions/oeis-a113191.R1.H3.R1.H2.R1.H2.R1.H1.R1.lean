import OMAReductions.R_oeis_a113191_R1_H3_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at u = 450.
-/

namespace OMA.R_oeis_a113191_R1_H3_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a113191 (lucas)

def H1 : Prop :=
  ∀ u v a p : ℕ, 300 < u → u ≤ 450 → v < u → Odd v → ¬ (lucas u).Coprime (lucas v) → p.Prime → 5 ≤ p →
    ¬ IsSquare a → ¬ (v % 12 = 3 ∧ ¬ 3 ∣ u) → lucas u * lucas v ≠ a ^ p

def H2 : Prop :=
  ∀ u v a p : ℕ, 450 < u → u ≤ 600 → v < u → Odd v → ¬ (lucas u).Coprime (lucas v) → p.Prime → 5 ≤ p →
    ¬ IsSquare a → ¬ (v % 12 = 3 ∧ ¬ 3 ∣ u) → lucas u * lucas v ≠ a ^ p

theorem main : H1 → H2 → OMA.R_oeis_a113191_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 u v a p hlo hhi
  by_cases h : u ≤ 450
  · exact h1 u v a p hlo h
  · exact h2 u v a p (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a113191_R1_H3_R1_H2_R1_H2_R1_H1_R1
