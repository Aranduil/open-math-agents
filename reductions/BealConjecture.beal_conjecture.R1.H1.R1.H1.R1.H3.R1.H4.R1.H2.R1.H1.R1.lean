import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1

/-!
Bisect H1 band (300, 600] at p = 450.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ p v s t : ℕ, 300 < p → p ≤ 450 → p.Prime → 5 ≤ p → 0 < v → 0 < s → 2 * p + 1 ≤ t →
    Odd t → t % (2 * p) = 1 → v.Coprime s → s.Coprime t → v.Coprime t →
    ¬ p ∣ v → ¬ p ∣ t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    ((Odd (v + p ^ 2 * s ^ 3) ∧ Odd v ∧ Even s ∧ 8 ∣ p ^ 2 * s ^ 3) ∨
     (Odd s ∧ ((Even (v + p ^ 2 * s ^ 3) ∧ Odd v) ∨ (Odd (v + p ^ 2 * s ^ 3) ∧ Even v)))) →
    (v + p ^ 2 * s ^ 3) ^ p ≠ v ^ p + (p * s * t) ^ 3

def H2 : Prop :=
  ∀ p v s t : ℕ, 450 < p → p ≤ 600 → p.Prime → 5 ≤ p → 0 < v → 0 < s → 2 * p + 1 ≤ t →
    Odd t → t % (2 * p) = 1 → v.Coprime s → s.Coprime t → v.Coprime t →
    ¬ p ∣ v → ¬ p ∣ t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    ((Odd (v + p ^ 2 * s ^ 3) ∧ Odd v ∧ Even s ∧ 8 ∣ p ^ 2 * s ^ 3) ∨
     (Odd s ∧ ((Even (v + p ^ 2 * s ^ 3) ∧ Odd v) ∨ (Odd (v + p ^ 2 * s ^ 3) ∧ Even v)))) →
    (v + p ^ 2 * s ^ 3) ^ p ≠ v ^ p + (p * s * t) ^ 3

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro h1 h2 p v s t hlo hhi
  by_cases h : p ≤ 450
  · exact h1 p v s t hlo h
  · exact h2 p v s t (Nat.lt_of_not_ge h) hhi

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
