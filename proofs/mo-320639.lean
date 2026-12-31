import OMAStatements.S_mo_320639
import Mathlib

-- All three x-coordinates square to 1 - y^2, so each is r or -r, and two of them coincide.
-- The second part is a direct check (3/5)^2 + (4/5)^2 = 1.

theorem OMA.solution : type_of% @OMA.S_mo_320639.main := by
  refine ⟨?_, ?_⟩
  · intro x₁ x₂ x₃ y h1 h2 h3
    have e12 : x₁ ^ 2 = x₂ ^ 2 := by linarith
    have e13 : x₁ ^ 2 = x₃ ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e12 with h | h
    · exact Or.inl h
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp e13 with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (by linarith))
  · intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num
