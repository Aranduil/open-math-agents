import OMAStatements.S_mo_133135
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_133135.main := by
  intro X A B C a b c d t hs hb ht hd
  have hA : ∀ x, A x = 0 := by
    intro x0
    by_contra h
    have hB : ∀ y, B y = 0 := by
      intro y
      have h1 := (hb x0 y).1
      have h2 := (hb x0 x0).1
      have h0 : B x0 = 0 := by
        have : A x0 * B x0 = 0 := by linarith
        rcases mul_eq_zero.1 this with h' | h'
        · exact absurd h' h
        · exact h'
      rw [h0, mul_zero, add_zero] at h1
      rcases mul_eq_zero.1 h1 with h' | h'
      · exact absurd h' h
      · exact h'
    have hC : ∀ y, C y = 0 := by
      intro y
      have h1 := (hb x0 y).2
      have h2 := (hb x0 x0).2
      have h0 : C x0 = 0 := by
        have : A x0 * C x0 = 0 := by linarith
        rcases mul_eq_zero.1 this with h' | h'
        · exact absurd h' h
        · exact h'
      rw [h0, mul_zero, add_zero] at h1
      rcases mul_eq_zero.1 h1 with h' | h'
      · exact absurd h' h
      · exact h'
    obtain ⟨n, x, -, h1, h2⟩ := hs 0 1 0
    obtain ⟨m, y, -, -, h4⟩ := hs 0 0 1
    rw [hB, add_zero] at h1
    rw [hC, add_zero] at h2 h4
    rcases mul_eq_zero.1 h2 with h' | h'
    · rw [h'] at h1; simp at h1
    · rw [h'] at h4; simp at h4
  obtain ⟨n, x, h1, -, -⟩ := hs 1 0 0
  rw [hA, add_zero, mul_comm] at h1
  have ha := Int.eq_one_or_neg_one_of_mul_eq_one h1
  refine ⟨hA, ha, ?_⟩
  rcases ha with rfl | rfl <;> omega
