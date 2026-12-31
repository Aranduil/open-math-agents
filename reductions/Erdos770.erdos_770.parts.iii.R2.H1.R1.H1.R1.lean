import OMAReductions.R_Erdos770_erdos_770_parts_iii_R2_H1_R1

/-!
Bisect H1 at N = 150.
-/

namespace OMA.R_Erdos770_erdos_770_parts_iii_R2_H1_R1_H1_R1

open Filter Finset Erdos770

def H1 : Prop :=
  ∀ N : ℕ, N ≤ 150 → ∀ [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

def H2 : Prop :=
  ∀ N : ℕ, 150 < N → N ≤ 300 → ∀ [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

theorem main : H1 → H2 → OMA.R_Erdos770_erdos_770_parts_iii_R2_H1_R1.H1 := by
  intro h1 h2 N hhi
  by_cases h : N ≤ 150
  · exact h1 N h
  · exact h2 N (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos770_erdos_770_parts_iii_R2_H1_R1_H1_R1
