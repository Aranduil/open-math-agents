import OMAStatements.S_mo_248921

open scoped BigOperators
open OMA.S_mo_248921 (l1 l2)

theorem OMA.solution : type_of% @OMA.S_mo_248921.main := by
  intro n a u v t _ _ _ hopt
  dsimp only
  obtain ⟨hsplit, hmin⟩ := hopt
  have hcost : l1 u + t * l2 v ≤ l1 a := by
    simpa [l2] using hmin 0
  have hl2 : 0 ≤ l2 v := Real.sqrt_nonneg _
  have hcs : l1 v ≤ Real.sqrt n * l2 v := by
    simpa [l1, l2, sq_abs] using
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin n => 1)
        (fun i => |v i|)
  have htriangle : l1 a ≤ l1 u + l1 v := by
    rw [← hsplit]
    simp only [l1, ← Finset.sum_add_distrib, Pi.add_apply]
    exact Finset.sum_le_sum fun i _ => abs_add_le (u i) (v i)
  refine ⟨⟨by linarith, ?_⟩, ?_, ?_⟩
  · rw [sub_mul]
    linarith
  · intro δ hδ hδa
    let w : Fin n → ℝ := fun _ => δ
    have hl1w : l1 (a - w) = l1 a - (n : ℝ) * δ := by
      have ha (i : Fin n) : 0 ≤ a i := hδ.trans (hδa i)
      have haw (i : Fin n) : 0 ≤ a i - δ := sub_nonneg.mpr (hδa i)
      simp [l1, w, abs_of_nonneg (ha _), abs_of_nonneg (haw _), Finset.sum_sub_distrib]
    have hl2w : l2 w = Real.sqrt n * δ := by
      simp [l2, w, Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hδ]
    have hw := hmin w
    rw [hl1w, hl2w] at hw
    have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
    linear_combination hw + δ * hs
  · intro ht
    have hy : l2 v = 0 := by
      by_contra hne
      have hpos := mul_pos (sub_pos.mpr ht) (lt_of_le_of_ne hl2 (Ne.symm hne))
      nlinarith
    rw [hy, mul_zero] at hcost hcs
    exact ⟨by linarith, hy⟩
