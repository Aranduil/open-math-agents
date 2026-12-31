import OMAReductions.R_oeis_a240131_R1_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_oeis_a240131_R1_H1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 600 < p → p ≤ 1200 → p.Prime → 541 < p → p % 4 = 3 →
    ∃ a b t : ℕ, 0 < b ∧ (a^2+b^2).Prime ∧
      (t = 0 ∨ (2*t+1).Prime) ∧ ((⟨a,b⟩ : GaussianInt)^(2*t+1)).re.natAbs = p

def H2 : Prop :=
  ∀ p : ℕ, 1200 < p → p.Prime → 541 < p → p % 4 = 3 →
    ∃ a b t : ℕ, 0 < b ∧ (a^2+b^2).Prime ∧
      (t = 0 ∨ (2*t+1).Prime) ∧ ((⟨a,b⟩ : GaussianInt)^(2*t+1)).re.natAbs = p

theorem main : H1 → H2 → OMA.R_oeis_a240131_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 1200
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a240131_R1_H1_R1_H2_R1_H2_R1_H2_R1
