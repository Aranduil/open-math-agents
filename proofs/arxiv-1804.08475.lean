import OMAStatements.S_arxiv_1804_08475

-- Problem: arxiv-1804.08475 (statement written in this run, statements/arxiv-1804.08475.lean)
-- Credit: @julianibarz

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_08475.main := by
  intro Γ G Y _ _ σ μ l hcompat c a hcomm
  let f (s : Γ) : Equiv.Perm Y := a s * l (c s) * μ s
  have defect (s t : Γ) :
      f s * f t * (f (s * t))⁻¹ =
        a s * (μ s * a t * (μ s)⁻¹) *
          l (c s * σ s (c t) * (c (s * t))⁻¹) * (a (s * t))⁻¹ := by
    let g := (σ s).symm (c s)
    have hg : μ s * l g = l (c s) * μ s := by
      simpa [g] using hcompat s g
    have move : l (c s) * μ s * a t =
        μ s * a t * (μ s)⁻¹ * (l (c s) * μ s) := by
      rw [← hg]
      simp only [mul_assoc, (hcomm t g).eq, inv_mul_cancel_left]
    calc
      _ = a s * (l (c s) * μ s * a t) * (l (c t) * μ t) *
            (μ s * μ t)⁻¹ * (l (c (s * t)))⁻¹ * (a (s * t))⁻¹ := by
        simp only [f, map_mul, mul_inv_rev]
        group
      _ = a s * (μ s * a t * (μ s)⁻¹) * l (c s) * (μ s * l (c t)) *
            μ t * (μ s * μ t)⁻¹ * (l (c (s * t)))⁻¹ * (a (s * t))⁻¹ := by
        rw [move]
        group
      _ = _ := by
        rw [hcompat, map_mul, map_mul, map_inv]
        group
  constructor
  · rintro ⟨m, hm⟩ s t
    rw [← defect]
    change ∀ s, m s = f s at hm
    rw [← hm s, ← hm t, ← hm (s * t), ← map_mul]
    exact mul_inv_cancel _
  · intro h
    have hmul (s t : Γ) : f (s * t) = f s * f t :=
      (mul_inv_eq_one.mp ((defect s t).trans (h s t))).symm
    have h_one : f 1 = 1 := by
      have hh : f 1 = f 1 * f 1 := by simpa only [one_mul] using hmul 1 1
      exact mul_left_cancel (show f 1 * f 1 = f 1 * 1 by rw [mul_one, ← hh])
    exact ⟨{ toFun := f, map_one' := h_one, map_mul' := hmul }, fun _ => rfl⟩
