import OMAReductions.R_oeis_a025064_R1_H2_R4

/-!
Split H3 at N = 300.
-/

namespace OMA.R_oeis_a025064_R1_H2_R4_H3_R1

open OMA.S_oeis_a025064 Finset

def H1 : Prop :=
  ∀ N : ℕ, N ≤ 300 → 75 * 10 ^ 18 < N → N % 4 = 2 → Squarefree N →
    ∀ [NeZero (4 * N)], ∀ χ : DirichletCharacter ℂ (4 * N),
      χ.IsPrimitive → χ ≠ 1 → χ (-1) = -1 →
      (∀ a : ZMod (4 * N), (χ a).im = 0) →
      (∀ n : ℕ, χ (n : ZMod (4 * N)) =
        if n % 2 = 1 then (jacobiSym (-(N : ℤ)) n : ℂ) else 0) →
      ∀ s : ℝ, 1 - (56 : ℝ) / (10000 * Real.log ((4 * N : ℕ) : ℝ)) ≤ s →
        s < 1 → χ.LFunction (s : ℂ) ≠ 0

def H2 : Prop :=
  ∀ N : ℕ, 300 < N → 75 * 10 ^ 18 < N → N % 4 = 2 → Squarefree N →
    ∀ [NeZero (4 * N)], ∀ χ : DirichletCharacter ℂ (4 * N),
      χ.IsPrimitive → χ ≠ 1 → χ (-1) = -1 →
      (∀ a : ZMod (4 * N), (χ a).im = 0) →
      (∀ n : ℕ, χ (n : ZMod (4 * N)) =
        if n % 2 = 1 then (jacobiSym (-(N : ℤ)) n : ℂ) else 0) →
      ∀ s : ℝ, 1 - (56 : ℝ) / (10000 * Real.log ((4 * N : ℕ) : ℝ)) ≤ s →
        s < 1 → χ.LFunction (s : ℂ) ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a025064_R1_H2_R4.H3 := by
  intro h1 h2 N
  by_cases h : N ≤ 300
  · exact h1 N h
  · exact h2 N (Nat.lt_of_not_ge h)

end OMA.R_oeis_a025064_R1_H2_R4_H3_R1
