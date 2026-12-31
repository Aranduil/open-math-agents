import OMAReductions.R_mo_332336_R2_H2_R1

-- Step mo-332336.R2.H2.R1.H1
-- Credit: @Cube-Oakley

open Finset OMA.S_mo_332336

/-- A periodic tail is a geometric sum of copies of one finite block. -/
theorem OMA.solution : OMA.R_mo_332336_R2_H2_R1.H1 := by
  intro c hc t ht
  by_contra! h
  obtain ⟨ξ,hξ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) ht
  have hu : ‖ξ‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg ξ) ht.ne', ← norm_pow, hξ]
    simp
  have ho : IsOpen {z : ℂ | 1 - z^t ≠ 0} :=
    isOpen_ne_fun (continuous_const.sub (continuous_id.pow t)) continuous_const
  have hξ' : 1 - ξ^t ≠ 0 := by rw [hξ]; norm_num
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp ho ξ hξ'
  let a := fun (z : ℂ) (k : ℕ) => coefficient c k * z^k
  let P := fun (u : ℕ) (z : ℂ) => ∑ i ∈ range t, a z (i+u)
  apply hc ξ hu
  refine ⟨r,fun z => P 0 z + P t z / (1-z^t),hr,?_,?_⟩
  · intro z hz
    have hP (u) : AnalyticAt ℂ (P u) z := by
      unfold P a
      fun_prop
    have hn : 1 - z^t ≠ 0 := hr' hz
    exact (hP 0).add ((hP t).div (analyticAt_const.sub (analyticAt_id.pow t)) hn)
  · intro z hz hnorm
    have hs : Summable (a z) := by
      apply (summable_geometric_of_lt_one (norm_nonneg z) hnorm).of_norm_bounded
      intro k
      unfold a coefficient
      split <;> simp [norm_pow, pow_nonneg (norm_nonneg z)]
    have hd := (summable_nat_add_iff t).mpr hs
    have step (i : ℕ) : a z (i+t+t) = z^t * a z (i+t) := by
      have he : c (i+t+t) = c (i+t) := by
        rw [show i+t+t = 2*t+i by omega, show i+t = t+i by omega, h i]
      unfold a coefficient
      rw [he, pow_add z (i+t) t]
      ring
    have eq : P t z / (1-z^t) = ∑' i, a z (i+t) := by
      apply (div_eq_iff (show 1 - z^t ≠ 0 from hr' hz)).mpr
      have he := hd.sum_add_tsum_nat_add t
      change P t z + (∑' i, a z (i+t+t)) = ∑' i, a z (i+t) at he
      simp_rw [step] at he
      rw [hd.tsum_mul_left] at he
      linear_combination he
    change P 0 z + P t z / (1-z^t) = ∑' i, a z i
    rw [eq]
    exact hs.sum_add_tsum_nat_add t
