import OMAStatements.S_mo_336311
import Mathlib
-- Credit: @pankajarm
open Polynomial

theorem x4_rep (a : ℤ) (α : ℂ) (hα : α ^ 2 = -3) (z : ℂ)
    (hz : z ∈ Algebra.adjoin ℤ ({(a : ℂ) * α} : Set ℂ)) :
    ∃ m n : ℤ, z = (m : ℂ) + (n : ℂ) * ((a : ℂ) * α) := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    exact ⟨0, 1, by rw [hx]; push_cast; ring⟩
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | add x y _ _ h1 h2 =>
    obtain ⟨m, n, rfl⟩ := h1
    obtain ⟨m', n', rfl⟩ := h2
    exact ⟨m + m', n + n', by push_cast; ring⟩
  | mul x y _ _ h1 h2 =>
    obtain ⟨m, n, rfl⟩ := h1
    obtain ⟨m', n', rfl⟩ := h2
    refine ⟨m * m' - 3 * a ^ 2 * n * n', m * n' + n * m', ?_⟩
    push_cast
    linear_combination ((n : ℂ) * n' * a ^ 2) * hα

theorem x4_irr : Irreducible (X ^ 2 + C 3 : ℚ[X]) := by
  have hd : (X ^ 2 + C 3 : ℚ[X]).natDegree = 2 := natDegree_X_pow_add_C
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [hd]; decide
  · intro x hx
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_C] at hx
    nlinarith [sq_nonneg x]

theorem OMA.solution : type_of% @OMA.S_mo_336311.main := by
  refine ⟨X ^ 2 + C (C 3), monic_X_pow_add_C _ (by norm_num), natDegree_X_pow_add_C, ?_,
    ⟨X ^ 2 + C (C 3), by simp; exact (map_ofNat C 3).symm⟩, ?_⟩
  · apply Monic.irreducible_of_irreducible_map (φ := Polynomial.evalRingHom (0 : ℚ))
    · exact monic_X_pow_add_C _ (by norm_num)
    · simpa using x4_irr
  · intro x
    have hp : (X ^ 2 + C (C 3) : (ℚ[X])[X]).map (Polynomial.evalRingHom x) = X ^ 2 + C 3 := by
      simp
    simp only [hp]
    refine ⟨x4_irr, ?_⟩
    intro α hα a ha
    have hα2 : α ^ 2 = -3 := by
      simp [IsRoot] at hα
      linear_combination hα
    refine ⟨(1 + α) / 2, ?_, ?_, ?_⟩
    · have h1 : (a : ℂ) * α ∈ IntermediateField.adjoin ℚ ({(a : ℂ) * α} : Set ℂ) :=
        IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
      have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha
      have h2 : α = ((a : ℚ)⁻¹ : ℚ) • ((a : ℂ) * α) := by
        rw [Rat.smul_def]; push_cast; field_simp
      have h3 : α ∈ IntermediateField.adjoin ℚ ({(a : ℂ) * α} : Set ℂ) := by
        have := IntermediateField.smul_mem _ h1 (x := ((a : ℚ)⁻¹))
        rwa [← h2] at this
      have h4 : (1 + α) / 2 = ((1 / 2 : ℚ) : ℚ) • (1 + α) := by
        rw [Rat.smul_def]; push_cast; ring
      rw [h4]
      exact IntermediateField.smul_mem _ (add_mem (one_mem _) h3)
    · refine ⟨X ^ 2 - X + 1, ?_, ?_⟩
      · have hd : natDegree (X ^ 2 - X + 1 : ℤ[X]) = 2 := by compute_degree!
        rw [Monic, leadingCoeff, hd]; simp [coeff_X, coeff_one]
      · simp only [eval₂_add, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one]
        linear_combination (1 / 4 : ℂ) * hα2
    · intro hmem
      obtain ⟨m, n, h⟩ := x4_rep a α hα2 _ hmem
      have key : (((-3) * ((1 / 2 : ℚ) - n * a) ^ 2 - (m - 1 / 2) ^ 2 : ℚ) : ℂ) = 0 := by
        push_cast
        have : α * ((1 / 2 : ℂ) - n * a) = m - 1 / 2 := by linear_combination h
        linear_combination (α * ((1 / 2 : ℂ) - n * a) + (m - 1 / 2)) * this
          - ((1 / 2 : ℂ) - n * a) ^ 2 * hα2
      have key' : (-3) * ((1 / 2 : ℚ) - n * a) ^ 2 - (m - 1 / 2) ^ 2 = 0 := by exact_mod_cast key
      have hm : ((m : ℚ) - 1 / 2) ≠ 0 := by
        intro h0
        have : (2 * m : ℚ) = 1 := by linarith
        have : (2 * m : ℤ) = 1 := by exact_mod_cast this
        omega
      have := sq_pos_of_ne_zero hm
      nlinarith [sq_nonneg ((1 / 2 : ℚ) - n * a)]
