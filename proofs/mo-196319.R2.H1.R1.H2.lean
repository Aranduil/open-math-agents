import OMAReductions.R_mo_196319_R2_H1_R1

-- Credit: @sashaMSU

open OMA.S_mo_196319 Matrix WithLp
open scoped MatrixOrder

private theorem padGram {r n : ℕ} (h : r ≤ n) :
    ∃ f : Space r → Space n, ∀ x y, inner ℝ (f x) (f y) = inner ℝ x y := by
  induction h with
  | refl => exact ⟨id, fun _ _ => rfl⟩
  | @step n _ ih =>
    obtain ⟨f, hf⟩ := ih
    refine ⟨fun x => toLp 2 (Fin.cons (0 : ℝ) (ofLp (f x)) : Fin (n+1) → ℝ), ?_⟩
    intro x y
    rw [← hf x y, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_succ]

theorem OMA.solution : OMA.R_mo_196319_R2_H1_R1.H2 := by
  intro m M hM hr
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  rw [Matrix.star_eq_conjTranspose, Matrix.rank_conjTranspose_mul_self] at hr
  let V := LinearMap.range (Matrix.toEuclideanLin B)
  have hV : Module.finrank ℝ V ≤ 9 := by
    change Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin B)) ≤ 9
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.rank_eq_finrank_range_toLin]
    exact hr
  let c (i : Fin m) : V := ⟨toLp 2 (B.col i), by
    refine ⟨toLp 2 (Pi.single i (1 : ℝ)), ?_⟩
    rw [Matrix.toEuclideanLin_apply_piLp_toLp, Matrix.mulVec_single_one]⟩
  let e := (stdOrthonormalBasis ℝ V).repr
  obtain ⟨f, hf⟩ := padGram hV
  refine ⟨fun i => f (e (c i)), ?_⟩
  intro i j
  rw [hf, e.inner_map_map]
  change inner ℝ (toLp 2 (B.col i)) (toLp 2 (B.col j)) = _
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.star_eq_conjTranspose, Matrix.mul_apply]
  simp [dotProduct, Matrix.col, mul_comm]
