import OMAStatements.S_mo_382731
import Mathlib.Geometry.Euclidean.Triangle

-- Credit: @Aranduil
open EuclideanGeometry

private abbrev E := EuclideanSpace ℝ (Fin 3)
private def A : E := 0
private def B : E := WithLp.toLp 2 ![1, 1, 0]
private def C : E := WithLp.toLp 2 ![1, 0, 2]
private def D : E := WithLp.toLp 2 ![0, 1, 2]

private theorem independent : AffineIndependent ℝ ![A, B, C, D] := by
  rw [affineIndependent_iff_of_fintype]
  intro w hsum he i
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hsum (0 : E),
    Finset.weightedVSubOfPoint_apply] at he
  simp [Fin.sum_univ_succ, vsub_eq_sub, A] at he hsum
  have x := congrArg (fun v : E => v 0) he
  have y := congrArg (fun v : E => v 1) he
  have z := congrArg (fun v : E => v 2) he
  norm_num [B, C, D, PiLp.add_apply, PiLp.smul_apply] at x y z
  change w 1 * 0 + (w 2 * 2 + w 3 * 2) = 0 at z
  fin_cases i <;> dsimp <;> linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_382731.main) := by
  intro h
  have hBA : B ≠ A := by
    intro he
    have := congrArg (fun v : E => v 0) he
    norm_num [A, B] at this
  have hsum := angle_add_angle_add_angle_eq_pi C hBA
  have hf :
      (∠ B A C + ∠ C A D + ∠ D A B = Real.pi) ∧
      (∠ A B C + ∠ C B D + ∠ D B A = Real.pi) ∧
      (∠ A C B + ∠ B C D + ∠ D C A = Real.pi) ∧
      (∠ A D B + ∠ B D C + ∠ C D A = Real.pi) := by
    revert hsum
    norm_num [A, B, C, D, EuclideanGeometry.angle, InnerProductGeometry.angle, vsub_eq_sub,
      PiLp.inner_apply, EuclideanSpace.norm_eq, Real.inner_apply, Fin.sum_univ_succ,
      PiLp.sub_apply, mul_comm, dist_eq_norm]
    intro ht
    exact ⟨ht, by linarith⟩
  have he := (h A B C D independent hf.1 hf.2.1 hf.2.2.1 hf.2.2.2).1
  revert he
  norm_num [A, B, C, D, EuclideanGeometry.angle, InnerProductGeometry.angle, vsub_eq_sub,
      PiLp.inner_apply, EuclideanSpace.norm_eq, Real.inner_apply, Fin.sum_univ_succ,
      PiLp.sub_apply, mul_comm, dist_eq_norm]
