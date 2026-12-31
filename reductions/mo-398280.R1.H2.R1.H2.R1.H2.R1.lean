import OMAReductions.R_mo_398280_R1_H2_R1_H2_R1

/-!
Refine H2 at N = 1212.
-/

namespace OMA.R_mo_398280_R1_H2_R1_H2_R1_H2_R1

open OMA.S_mo_398280 (level eis degreeProducts)

def H1 : Prop :=
  ∀ N : ℕ, 606 < N → N ≤ 1212 → ∀ f : ModularForm (level N) 3,
    UpperHalfPlane.qExpansion (N : ℝ) f ∈ Submodule.span ℂ (degreeProducts N 3)

def H2 : Prop :=
  ∀ N : ℕ, 1212 < N → ∀ f : ModularForm (level N) 3,
    UpperHalfPlane.qExpansion (N : ℝ) f ∈ Submodule.span ℂ (degreeProducts N 3)

theorem main : H1 → H2 → OMA.R_mo_398280_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 N hlo
  by_cases h : N ≤ 1212
  · exact h1 N hlo h
  · exact h2 N (Nat.lt_of_not_ge h)

end OMA.R_mo_398280_R1_H2_R1_H2_R1_H2_R1
