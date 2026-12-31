import OMAReductions.R_Kurepa_kurepa_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 band (51000, 102000] at p = 76500.
-/

namespace OMA.R_Kurepa_kurepa_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, 51000 < p → p ≤ 76500 → p.Prime → p % 4 = 1 →
    ∃ D : ℕ → ZMod p, D 0 = 1 ∧
      (∀ n : ℕ, D (n + 1) = ((n + 1 : ℕ) : ZMod p) * D n + (-1 : ZMod p) ^ (n + 1)) ∧
      D (p - 1) ≠ 0

def H2 : Prop :=
  ∀ p : ℕ, 76500 < p → p ≤ 102000 → p.Prime → p % 4 = 1 →
    ∃ D : ℕ → ZMod p, D 0 = 1 ∧
      (∀ n : ℕ, D (n + 1) = ((n + 1 : ℕ) : ZMod p) * D n + (-1 : ZMod p) ^ (n + 1)) ∧
      D (p - 1) ≠ 0

theorem main : H1 → H2 → OMA.R_Kurepa_kurepa_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 p hlo hhi
  by_cases h : p ≤ 76500
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h) hhi

end OMA.R_Kurepa_kurepa_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
