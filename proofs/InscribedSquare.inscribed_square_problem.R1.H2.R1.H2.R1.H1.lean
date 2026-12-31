import OMAReductions.R_InscribedSquare_inscribed_square_problem_R1_H2_R1_H2_R1

/-!
# Proof of `InscribedSquare.inscribed_square_problem.R1.H2.R1.H2.R1.H1`

Lattice rounding for planar squares. Take `K ≥ 2 / ρ` and, for each `N`, mesh
`h = 1 / (m + 1)` with `m = 4 * N + 3 + K`. Rounding the base vertex and side vector of an
`h`-approximate square coordinatewise to the `h`-grid moves each of them (and the rotated side)
by at most `h`, so the side stays at least `ρ - h` and each vertex is within `4 * h` of `S`.

Attribution: reduction `InscribedSquare.inscribed_square_problem.R1.H2.R1.H2.R1` (PR #282531 by
`@zxcipo753`).
-/

open scoped EuclideanGeometry in

theorem OMA.solution : OMA.R_InscribedSquare_inscribed_square_problem_R1_H2_R1_H2_R1.H1 := by
  intro S ρ hρ happrox
  obtain ⟨K, hK⟩ := exists_nat_ge (2 / ρ)
  rw [div_le_iff₀ hρ] at hK
  refine ⟨K, fun N => ?_⟩
  let h : ℝ := 1 / (((4 * N + 3 + K : ℕ) : ℝ) + 1)
  have hh : 0 < h := by positivity
  have hm : h * (((4 * N + 3 + K : ℕ) : ℝ) + 1) = 1 := one_div_mul_cancel (by positivity)
  push_cast at hm
  have hK' : 1 / ((K : ℝ) + 1) ≤ ρ / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hhK : h ≤ 1 / ((K : ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    linarith [N.cast_nonneg (α := ℝ)]
  obtain ⟨a, b, hb, h₀, h₁, h₂, h₃⟩ := happrox h hh
  have key (x : ℝ) : (round (x / h) * h - x) ^ 2 ≤ (h / 2) ^ 2 := by
    have ⟨l, r⟩ := abs_le.1 (abs_sub_round (x / h))
    have := div_mul_cancel₀ x hh.ne'
    exact sq_le_sq' (by nlinarith) (by nlinarith)
  have G (s t : ℤ) (p : ℝ²) (h0 : (s * h - p 0) ^ 2 ≤ (h / 2) ^ 2)
      (h1 : (t * h - p 1) ^ 2 ≤ (h / 2) ^ 2) : dist !₂[s * h, t * h] p ≤ h := by
    rw [EuclideanSpace.dist_eq, Real.sqrt_le_left hh.le]
    simp [Real.dist_eq, sq_abs]
    nlinarith
  have A := G _ _ a (key (a 0)) (key (a 1))
  have B := G _ _ b (key (b 0)) (key (b 1))
  have D := G (-round (b 1 / h)) _ !₂[-b 1, b 0] (by
    convert key (b 1) using 1
    simp
    ring) (key (b 0))
  have T {x y p q : ℝ²} {c d : ℝ} (l : dist x p ≤ c) (r : dist y q ≤ d) :
      dist (x + y) (p + q) ≤ c + d := (dist_add_add_le _ _ _ _).trans (add_le_add l r)
  have V {x w : ℝ²} {c} : (∃ y ∈ S, dist w y ≤ h) → dist x w ≤ c → c ≤ 3 * h →
      ∃ y ∈ S, dist x y ≤ 4 * h :=
    fun ⟨y, hy, hw⟩ hx _ => ⟨y, hy, by linarith [dist_triangle x w y]⟩
  refine ⟨4 * N + 3 + K, round (a 0 / h), round (a 1 / h), round (b 0 / h), round (b 1 / h),
    ?_, ?_, fun k => ?_⟩
  · change 4 * h ≤ _
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg hh.le (K.cast_nonneg (α := ℝ))]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, dist_self_add_right]
    linarith [norm_le_of_mem_closedBall (Metric.mem_closedBall'.2 B)]
  · fin_cases k
    exacts [V h₀ A (by linarith), V h₁ (T A B) (by linarith), V h₂ (T (T A B) D) (by linarith),
      V h₃ (T A D) (by linarith)]
