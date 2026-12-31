import OMAReductions.R_rational_matrix_zero_word_polynomial_R2_H2_R1

-- Credit: @sashaMSU

private theorem omaTriangle {n d : ℕ} (u v : Fin n → Fin d → ℚ)
    (diag : ∀ i, dotProduct (u i) (v i) = 0)
    (upper : ∀ i j, i < j → dotProduct (u i) (v j) ^ 2 = 1) :
    n ≤ d ^ 2 + 1 := by
  let L : Fin n → Option (Fin d × Fin d) → ℚ := fun i p =>
    match p with
    | none => -1
    | some (a,b) => u i a * u i b
  let R : Fin n → Option (Fin d × Fin d) → ℚ := fun i p =>
    match p with
    | none => 1
    | some (a,b) => v i a * v i b
  have pair (i j) : dotProduct (L i) (R j) = -1 + dotProduct (u i) (v j) ^ 2 := by
    simp only [dotProduct, Fintype.sum_option, Fintype.sum_prod_type, L, R, mul_one,
      pow_two, Finset.sum_mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  have h : LinearIndependent ℚ R := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have he := congrArg (dotProduct (L i)) hg
      rw [dotProduct_sum, dotProduct_zero, Finset.sum_eq_single i] at he
      · simpa [dotProduct_smul, pair, diag] using he
      · intro j _ hji
        rcases lt_or_gt_of_ne hji with hj | hj
        · simp [ih j hj]
        · simp [dotProduct_smul, pair, upper i j hj]
      · simp
  simpa [Module.finrank_pi, pow_two] using h.fintype_card_le_finrank

theorem OMA.solution : OMA.R_rational_matrix_zero_word_polynomial_R2_H2_R1.H1 := by
  classical
  refine ⟨1, 2, ?_⟩
  intro d m A _ _ mortal _ _ x y _ _ values
  let M := fun w : List (Fin m) => (Int.castRingHom ℚ).mapMatrix (w.map A).prod
  let f := fun w => dotProduct y ((M w).mulVec x)
  have ex : ∃ n, ∃ w, List.length w = n ∧ f w = 0 := by
    obtain ⟨w, hw⟩ := mortal
    exact ⟨_, w, rfl, by simp [f, M, hw]⟩
  obtain ⟨w, hw, hz⟩ := Nat.find_spec ex
  refine ⟨w, ?_, hz⟩
  let u := fun i : Fin (w.length + 1) => Matrix.vecMul y (M (w.take i.val))
  let v := fun j : Fin (w.length + 1) => (M (w.drop j.val)).mulVec x
  have split (i j) : dotProduct (u i) (v j) = f (w.take i.val ++ w.drop j.val) := by
    dsimp [u, v, f, M]
    rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, List.map_append,
      List.prod_append, map_mul]
  rw [one_mul]
  apply Nat.le_of_succ_le_succ
  apply omaTriangle u v
  · intro i
    rw [split, List.take_append_drop, hz]
  · intro i j hij
    rw [split]
    let t := w.take i.val ++ w.drop j.val
    have hl : t.length < Nat.find ex := by
      simp only [t, List.length_append, List.length_take, List.length_drop]
      omega
    have hn : f t ≠ 0 := fun h => Nat.find_min ex hl ⟨t, rfl, h⟩
    change f t ^ 2 = 1
    have h : f t = -1 ∨ f t = 0 ∨ f t = 1 := values t
    rcases h with h | h | h
    · norm_num [h]
    · exact (hn h).elim
    · norm_num [h]
