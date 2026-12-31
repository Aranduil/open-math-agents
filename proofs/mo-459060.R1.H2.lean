import OMAReductions.R_mo_459060_R1

-- Step mo-459060.R1.H2: hypothesis H2 of reduction mo-459060.R1
-- Credit: @Clavskob
-- Counterexample family on vertices 0, 1 and a set of k = 2m further vertices: edge 0-1 of weight 2k+1,
-- vertex 0 joined to the others with weight 3, the others pairwise joined with weight 1. The top eigenvalue
-- is 6k+3 with eigenvector (2k, -k, -1, ..., -1); its sign rounding cuts 20k+4, the max cut is at least k^2.

namespace OMA.Step

open OMA.S_mo_459060 Matrix

noncomputable def W (k : ℕ) : Matrix (Fin (k+2)) (Fin (k+2)) ℝ :=
  .of (Fin.cons (Fin.cons 0 (Fin.cons (2*k+1) 3)) (Fin.cons (Fin.cons (2*k+1) 0)
    fun i => Fin.cons 3 (Fin.cons 0 (1 - Pi.single i 1))))

theorem L (k : ℕ) (u : Fin (k+2) → ℝ) : laplacian (W k) *ᵥ u =
    Fin.cons ((2*k+1) * (u 0 - u 1) + 3 * (k * u 0 - ∑ j : Fin k, u j.succ.succ))
      (Fin.cons ((2*k+1) * (u 1 - u 0))
        fun i => (k+3) * u i.succ.succ - 3 * u 0 - ∑ j : Fin k, u j.succ.succ) := by
  ext i
  rw [laplacian, sub_mulVec, Pi.sub_apply, mulVec_diagonal]
  refine Fin.cases ?_ (Fin.cases ?_ fun j => ?_) i <;>
    simp [W, mulVec, dotProduct, Fin.sum_univ_succ, Pi.single_apply, sub_mul, ← Finset.mul_sum] <;> ring

end OMA.Step

open OMA.Step OMA.S_mo_459060 Matrix in
theorem OMA.solution : OMA.R_mo_459060_R1.H2 := by
  rintro ⟨α, hα, hq⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (12 / α)
  have hm0 : (0:ℝ) < m := (div_pos (by norm_num) hα).trans hm
  rw [div_lt_iff₀ hα] at hm
  have hw : IsWeightedGraph (W (2*m)) := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [W, Fin.forall_fin_succ, Pi.single_apply, eq_comm]
    exact ⟨by positivity, fun _ _ => by split_ifs <;> norm_num⟩
  let V : Fin (2*m+2) → ℝ := Fin.cons (4*m) (Fin.cons (-(2*m)) (-1))
  have hnz : ∀ i, V i ≠ 0 := by
    simp [V, Fin.forall_fin_succ, hm0.ne']
  have key := hq _ _ hw V ⟨fun h => hnz 0 (congrFun h 0), 12*m+3, ?_, fun ν u hu h => ?_⟩ hnz
    (fun i => (-1)^i.val) fun i => neg_one_pow_eq_or ℝ _
  · have hs : signRound V = Fin.cons 1 (-1) := by
      ext i
      refine Fin.cases ?_ (Fin.cases ?_ fun j => ?_) i <;> simp [signRound, V, hm0]
    simp [hs, cutValue, W, Fin.sum_univ_succ, pow_add, Pi.single_apply, sub_mul, Finset.sum_add_distrib,
      Fin.sum_neg_one_pow, ← Finset.mul_sum, ← mul_pow] at key
    nlinarith [mul_pos (sub_pos.2 hm) hm0]
  · rw [L]
    ext i
    refine Fin.cases ?_ (Fin.cases ?_ fun j => ?_) i <;> simp [V] <;> ring
  · have e := congrArg (u ⬝ᵥ ·) h
    simp [L, dotProduct, Fin.sum_univ_succ, mul_sub, mul_left_comm (u _), ← Finset.mul_sum,
      ← Finset.sum_mul, ← sq] at e
    have hC := sq_sum_le_card_mul_sum_sq (s := .univ) (f := fun j : Fin (2*m) => u j.succ.succ)
    simp at hC
    have hN := dotProduct_self_star_pos_iff.2 hu
    simp [dotProduct, Fin.sum_univ_succ, ← sq] at hN
    refine le_of_mul_le_mul_right ?_ hN
    nlinarith [mul_nonneg hm0.le (sq_nonneg (u 0 + 2 * u 1)), sq_nonneg (u 0 + 2 * u 1),
      sq_nonneg (u 0 + 2 * ∑ j : Fin (2*m), u j.succ.succ)]
