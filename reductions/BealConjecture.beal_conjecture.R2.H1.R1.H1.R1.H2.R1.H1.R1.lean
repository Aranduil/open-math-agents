import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R1_H2_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → Odd p → 5 ≤ p →
    (∀ r₀ s v : ℕ, 0 < r₀ → 0 < s → 0 < v → Odd s → Odd v → v % 8 = 1 →
      (2 * r₀).Coprime s → s.Coprime v → r₀.Coprime v →
      (s ^ 2) ^ p + 2 ^ (2 * p - 6) * (r₀ ^ 2) ^ p ≠ v ^ p) ∧
    (∀ r s v : ℕ, 0 < r → r < s → 0 < v → Odd r → Odd s → Odd v → v % 4 = 1 →
      r.Coprime s → r.Coprime v → s.Coprime v →
      (r ^ 2) ^ p + (s ^ 2) ^ p ≠ 2 * v ^ p)

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → Odd p → 5 ≤ p →
    (∀ r₀ s v : ℕ, 0 < r₀ → 0 < s → 0 < v → Odd s → Odd v → v % 8 = 1 →
      (2 * r₀).Coprime s → s.Coprime v → r₀.Coprime v →
      (s ^ 2) ^ p + 2 ^ (2 * p - 6) * (r₀ ^ 2) ^ p ≠ v ^ p) ∧
    (∀ r s v : ℕ, 0 < r → r < s → 0 < v → Odd r → Odd s → Odd v → v % 4 = 1 →
      r.Coprime s → r.Coprime v → s.Coprime v →
      (r ^ 2) ^ p + (s ^ 2) ^ p ≠ 2 * v ^ p)

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 p
  by_cases h : p ≤ 300
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H1_R1_H2_R1_H1_R1
