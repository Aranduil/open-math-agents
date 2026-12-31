import OMAStatements.S_mo_309522

open OMA.S_mo_309522

theorem OMA.solution : type_of% @OMA.S_mo_309522.main := by
  intro d W hW k f hf x V
  let A : EuclideanSpace ℝ (Fin d) → ℝ := fun y => ∑ i, (W y i) ^ 2
  let B : EuclideanSpace ℝ (Fin d) → ℝ := fun y => ∑ i, pd i (fun z => W z i) y
  have hcoord (i : Fin d) : ContDiff ℝ 2 (fun y => W y i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hW
  have hcoord1 (i : Fin d) : ContDiff ℝ 1 (fun y => W y i) :=
    (hcoord i).of_le (by norm_num)
  have hpart (i : Fin d) : ContDiff ℝ 1 (fun y => pd i (fun z => W z i) y) := by
    unfold pd
    exact ((hcoord i).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hA : ContDiff ℝ 1 A := by
    exact ContDiff.sum (fun i _ => (hcoord1 i).pow 2)
  have hB : ContDiff ℝ 1 B := by
    exact ContDiff.sum (fun i _ => hpart i)
  have hw := (hcoord1 k).differentiable_one x
  have hfx := hf.differentiable_one x
  have hv : DifferentiableAt ℝ V x := (hA.sub hB).differentiable_one x
  unfold pd
  rw [fderiv_fun_mul hw hfx,fderiv_fun_mul hw (hv.fun_mul hfx),
    fderiv_fun_mul hv hfx]
  unfold V
  rw [fderiv_fun_sub (hA.differentiable_one x) (hB.differentiable_one x),
    fderiv_fun_sum (fun i _ => (hpart i).differentiable_one x)]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,ContinuousLinearMap.sum_apply]
  ring!
