import OMAStatements.S_mo_322321
import Mathlib

open OMA.S_mo_322321 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_322321.main) := by
  intro h
  let F : Fin 2 → Fin 3 → ℝ → ℝ := fun i _ t => if i = 0 then t else Real.sqrt t
  let B : Fin 2 → ℝ := ![1, 5 / 3]
  let C : Fin 3 → ℝ := ![0, 0, 1]
  let X : Fin 3 → ℝ := ![16 / 81, 16 / 81, 49 / 81]
  have hF (i : Fin 2) (j : Fin 3) : ConcaveOn ℝ (Set.Ici 0) (F i j) := by
    fin_cases i
    · exact concaveOn_id (convex_Ici 0)
    · exact Real.strictConcaveOn_sqrt.concaveOn
  have fp (x : Fin 3 → ℝ) (hx : Feasible F B x) : x 2 ≤ 49 / 81 ∧ ∀ j, x j ≠ 0 := by
    have h0 := hx.1
    have h1 : x 0 + x 1 + x 2 = 1 := by simpa [F, B, Fin.sum_univ_three] using hx.2 0
    have h2 : Real.sqrt (x 0) + Real.sqrt (x 1) + Real.sqrt (x 2) = 5 / 3 := by
      simpa [F, B, Fin.sum_univ_three] using hx.2 1
    set s0 := Real.sqrt (x 0); set s1 := Real.sqrt (x 1); set s2 := Real.sqrt (x 2)
    have hq : s0 ^ 2 + s1 ^ 2 + s2 ^ 2 = 1 := by
      rw [Real.sq_sqrt (h0 0), Real.sq_sqrt (h0 1), Real.sq_sqrt (h0 2)]; exact h1
    have hs2 : s2 ≤ 7 / 9 := by nlinarith [sq_nonneg (s0 - s1)]
    have p0 : 0 < s0 := by
      by_contra hn; have h : s0 = 0 := by linarith [Real.sqrt_nonneg (x 0)]
      nlinarith [sq_nonneg (s1 - s2)]
    have p1 : 0 < s1 := by
      by_contra hn; have h : s1 = 0 := by linarith [Real.sqrt_nonneg (x 1)]
      nlinarith [sq_nonneg (s0 - s2)]
    have p2 : 0 < s2 := by
      by_contra hn; have h : s2 = 0 := by linarith [Real.sqrt_nonneg (x 2)]
      nlinarith [sq_nonneg (s0 - s1)]
    refine ⟨by nlinarith [Real.sq_sqrt (h0 2), Real.sqrt_nonneg (x 2)], fun j => ?_⟩
    fin_cases j
    · exact (Real.sqrt_pos.1 p0).ne'
    · exact (Real.sqrt_pos.1 p1).ne'
    · exact (Real.sqrt_pos.1 p2).ne'
  have hXf : Feasible F B X := ⟨fun j => by fin_cases j <;> norm_num [X], fun i => by
    fin_cases i
    · simp [F, B, X, Fin.sum_univ_three]; norm_num
    · simp only [F, B, X, Fin.sum_univ_three, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rw [show Real.sqrt (16 / 81 : ℝ) = 4 / 9 by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num,
        show Real.sqrt (49 / 81 : ℝ) = 7 / 9 by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num]
      norm_num⟩
  obtain ⟨x, hx, hcard⟩ := h 2 3 F B C hF ⟨X, hXf, fun y hy => by
    have := (fp y hy).1; simp [C, X, Fin.sum_univ_three]; linarith⟩
  have hnz := (fp x hx.1).2
  have : (Finset.univ.filter fun j : Fin 3 => x j ≠ 0) = Finset.univ := by ext j; simp [hnz j]
  rw [this] at hcard; simp at hcard
