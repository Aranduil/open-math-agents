import OMAReductions.R_oeis_a114785_R1_H2_R1_H1_R1_H1_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a114785_R1_H2_R1_H1_R1_H1_R1_H2_R1

open OMA.S_oeis_a114785 (prefixed prime)

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → prime 100 < p → p % 4 = 3 →
    ¬ ((p - 1) / 2).Prime →
    (¬ ∃ r : ℕ, r.Prime ∧ r ∣ orderOf (10 : ZMod p) ∧
      (∀ q, q.Prime → q < p → ¬ r ∣ q - 1)) →
    ∃ k : ℕ, 0 < k ∧ k ≤ p.factorial ∧ (prefixed k p).Coprime p.factorial

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → prime 100 < p → p % 4 = 3 →
    ¬ ((p - 1) / 2).Prime →
    (¬ ∃ r : ℕ, r.Prime ∧ r ∣ orderOf (10 : ZMod p) ∧
      (∀ q, q.Prime → q < p → ¬ r ∣ q - 1)) →
    ∃ k : ℕ, 0 < k ∧ k ≤ p.factorial ∧ (prefixed k p).Coprime p.factorial

theorem main : H1 → H2 → OMA.R_oeis_a114785_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a114785_R1_H2_R1_H1_R1_H1_R1_H2_R1
