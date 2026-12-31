import OMAReductions.R_mo_398280_R1_H3_R1_H1_R1

/-!
Bisect H1 at N = 75.
-/

namespace OMA.R_mo_398280_R1_H3_R1_H1_R1_H1_R1

open OMA.S_mo_398280 (level eis degreeProducts)

def H1 : Prop :=
  ∀ N k : ℕ, N ≤ 75 → 3 ≤ N → 2 ≤ k → ∀ f : ModularForm (level N) ((k + 2 : ℕ) : ℤ),
    UpperHalfPlane.qExpansion (N : ℝ) f ∈
      Submodule.span ℂ {P : PowerSeries ℂ |
        ∃ (g : ModularForm (level N) 2) (h : ModularForm (level N) (k : ℤ)),
          P = UpperHalfPlane.qExpansion (N : ℝ) g * UpperHalfPlane.qExpansion (N : ℝ) h}

def H2 : Prop :=
  ∀ N k : ℕ, 75 < N → N ≤ 150 → 3 ≤ N → 2 ≤ k → ∀ f : ModularForm (level N) ((k + 2 : ℕ) : ℤ),
    UpperHalfPlane.qExpansion (N : ℝ) f ∈
      Submodule.span ℂ {P : PowerSeries ℂ |
        ∃ (g : ModularForm (level N) 2) (h : ModularForm (level N) (k : ℤ)),
          P = UpperHalfPlane.qExpansion (N : ℝ) g * UpperHalfPlane.qExpansion (N : ℝ) h}

theorem main : H1 → H2 → OMA.R_mo_398280_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 N k hhi
  by_cases h : N ≤ 75
  · exact h1 N k h
  · exact h2 N k (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_398280_R1_H3_R1_H1_R1_H1_R1
