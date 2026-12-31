import OMAReductions.R_oeis_a055174_R1_H2_R1_H3_R1

/-!
Bisect H1 band (188, 488] at m = 338.
-/

namespace OMA.R_oeis_a055174_R1_H2_R1_H3_R1_H1_R1

open OMA.S_oeis_a055174
open Finset

def H1 : Prop :=
  ∀ m : ℕ, 188 < m → m ≤ 338 → (∃ K : ℕ, ∀ j : ℕ, 0 < j → j < m → j ∈ stage K) →
    ∃ n x : ℕ, 2 < (stage n).count x ∧
      ∀ j : ℕ, j < n+m → ∀ y : ℕ, (stage j).count y = (stage n).count x → y = x

def H2 : Prop :=
  ∀ m : ℕ, 338 < m → m ≤ 488 → (∃ K : ℕ, ∀ j : ℕ, 0 < j → j < m → j ∈ stage K) →
    ∃ n x : ℕ, 2 < (stage n).count x ∧
      ∀ j : ℕ, j < n+m → ∀ y : ℕ, (stage j).count y = (stage n).count x → y = x

theorem main : H1 → H2 → OMA.R_oeis_a055174_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 338
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a055174_R1_H2_R1_H3_R1_H1_R1
