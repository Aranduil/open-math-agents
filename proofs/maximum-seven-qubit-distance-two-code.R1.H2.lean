import OMAReductions.R_maximum_seven_qubit_distance_two_code_R1

-- Step maximum-seven-qubit-distance-two-code.R1.H2: hypothesis H2 of reduction maximum-seven-qubit-distance-two-code.R1
-- Credit: @huurou
-- H2 := IsCompact {P : CodeOp | P.conjTranspose = P ∧ P * P = P ∧ P.trace = 25}

open OMA.S_maximum_seven_qubit_distance_two_code

theorem OMA.solution : OMA.R_maximum_seven_qubit_distance_two_code_R1.H2 := by
  unfold OMA.R_maximum_seven_qubit_distance_two_code_R1.H2
  let B : Set CodeOp :=
    Set.univ.pi fun _ : Bits => Set.univ.pi fun _ : Bits => Metric.closedBall (0 : ℂ) 5
  have hB : IsCompact B :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 5
  have hconj : Continuous (fun P : CodeOp => P.conjTranspose) := by
    refine continuous_pi fun u => continuous_pi fun v => ?_
    have hvu : Continuous (fun P : CodeOp => P v u) :=
      (continuous_apply u).comp (continuous_apply v : Continuous fun P : Bits → Bits → ℂ => P v)
    exact continuous_star.comp hvu
  have hmul : Continuous (fun P : CodeOp => P * P) := by
    fun_prop
  have htr : Continuous (fun P : CodeOp => P.trace) := by
    fun_prop
  have hclosed : IsClosed {P : CodeOp | P.conjTranspose = P ∧ P * P = P ∧ P.trace = 25} := by
    rw [Set.ofPred_and, Set.ofPred_and]
    exact (isClosed_eq hconj continuous_id).inter
      ((isClosed_eq hmul continuous_id).inter (isClosed_eq htr continuous_const))
  refine hB.of_isClosed_subset hclosed ?_
  intro P ⟨hH, hPmul, hPtr⟩ u _ v _
  change P u v ∈ Metric.closedBall (0 : ℂ) 5
  rw [Metric.mem_closedBall, dist_zero_right]
  have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := by
    intro z
    rw [Complex.sq_norm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hdiag : ∀ a : Bits, (P a a).re = ∑ k : Bits, ‖P a k‖ ^ 2 := by
    intro a
    have ha : P a a = ∑ k : Bits, P a k * star (P a k) := by
      have h1 : (P * P) a a = P a a := congr_fun (congr_fun hPmul a) a
      rw [← h1, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : P k a = star (P a k) := by
        have := congr_fun (congr_fun hH k) a
        simpa [Matrix.conjTranspose_apply] using this.symm
      rw [hk]
    rw [ha, Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ => (hnorm_sq (P a k)).symm
  have hsum : ∑ a : Bits, ∑ k : Bits, ‖P a k‖ ^ 2 = (25 : ℝ) := by
    calc
      ∑ a : Bits, ∑ k : Bits, ‖P a k‖ ^ 2 = ∑ a : Bits, (P a a).re :=
        Finset.sum_congr rfl fun a _ => (hdiag a).symm
      _ = (∑ a : Bits, P a a).re := (Complex.re_sum _ _).symm
      _ = P.trace.re := by simp [Matrix.trace, Matrix.diag]
      _ = (25 : ℂ).re := by rw [hPtr]
      _ = 25 := by norm_num
  have hle1 : ‖P u v‖ ^ 2 ≤ ∑ k : Bits, ‖P u k‖ ^ 2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg ‖P u k‖) (Finset.mem_univ v)
  have hle2 : ∑ k : Bits, ‖P u k‖ ^ 2 ≤ ∑ a : Bits, ∑ k : Bits, ‖P a k‖ ^ 2 :=
    Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun k _ => sq_nonneg ‖P a k‖)
      (Finset.mem_univ u)
  have hsq : ‖P u v‖ ^ 2 ≤ 25 := (hle1.trans hle2).trans hsum.le
  have hnn : 0 ≤ ‖P u v‖ := norm_nonneg _
  nlinarith
