import OMAReductions.R_mo_452005_R1_H1_R1_H2_R1

/-!
Refine H2 at d = 1200.
-/

namespace OMA.R_mo_452005_R1_H1_R1_H2_R1_H2_R1

open scoped Classical

def H1 : Prop :=
  ∀ d : ℕ, 600 < d → d ≤ 1200 → ∃ M : ℕ, ∀ N ≥ M, d * ((Finset.range N).filter fun k =>
    ∃ p : ℕ, p.Prime ∧ orderOf (2 : ZMod p) = 2 ^ (k + 1) ∧
      p ^ 2 ∣ 2 ^ (p - 1) - 1).card ≤ N

def H2 : Prop :=
  ∀ d : ℕ, 1200 < d → ∃ M : ℕ, ∀ N ≥ M, d * ((Finset.range N).filter fun k =>
    ∃ p : ℕ, p.Prime ∧ orderOf (2 : ZMod p) = 2 ^ (k + 1) ∧
      p ^ 2 ∣ 2 ^ (p - 1) - 1).card ≤ N

theorem main : H1 → H2 → OMA.R_mo_452005_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 d hlo
  by_cases h : d ≤ 1200
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h)

end OMA.R_mo_452005_R1_H1_R1_H2_R1_H2_R1
