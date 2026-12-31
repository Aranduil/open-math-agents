import FormalConjectures.OpenQuantumProblems.«23»

/-! Compute each overlap by expanding the three coordinates and normalizing the real polynomial.
The original proof is by @HudZah, with prior coordinate computations by @joshuadc11. -/

open OpenQuantumProblem23 Complex Real Fin

set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OpenQuantumProblem23.hesseFamily_pairwise := by
  intro i j
  fin_cases i, j <;>
    simp only [overlapSq, hesseFamily, vec3, sum_univ_three] <;>
    simp [normSq_apply, ω, sicOverlapSq, sq] <;>
    ring_nf <;> norm_num [hesseS, sqrt_eq_rpow, ← rpow_mul_natCast]
