import OMAStatements.S_mo_316629
import Mathlib

-- Problem: mo-316629
-- Upstream: https://mathoverflow.net/questions/316629
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_316629

open Matrix OMA.S_mo_316629
open scoped MatrixOrder Matrix.Norms.L2Operator

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

variable {n : ℕ}

private theorem cfc_conj (f : ℝ → ℝ) {Q A : Mat n}
    (hQ : Q * Qᵀ = 1) (hA : A.IsHermitian) :
    cfc f (Q * A * Qᵀ) = Q * cfc f A * Qᵀ := by
  let F := Unitary.conjStarAlgAut ℝ (Mat n)
    ⟨Q, Unitary.mem_iff.mpr ⟨mul_eq_one_comm.mp hQ, hQ⟩⟩
  exact (StarAlgHomClass.map_cfc (S := ℝ) F f A (A.finite_real_spectrum.continuousOn f)
    (show Continuous fun B : Mat n => Q * B * Qᵀ by fun_prop)
    hA.isSelfAdjoint (hA.isSelfAdjoint.map F)).symm

private theorem frob_conj {Q : Mat n} (hQ : Q * Qᵀ = 1) (M : Mat n) :
    frobNorm (Q * M * Qᵀ) = frobNorm M := by
  have hQt : Qᵀ * Q = 1 := mul_eq_one_comm.mp hQ
  have h : (Q * M * Qᵀ)ᵀ * (Q * M * Qᵀ) = Q * (Mᵀ * M) * Qᵀ := by
    simp only [transpose_mul, transpose_transpose, mul_assoc]
    rw [← mul_assoc Qᵀ Q, hQt, one_mul]
  unfold frobNorm
  rw [h, trace_mul_cycle, hQt, one_mul]

private theorem invSqrt_conj_self {Y : Mat n} (hY : Y.PosDef) :
    spdInvSqrt Y * Y * spdInvSqrt Y = 1 := by
  have hc (f : ℝ → ℝ) := Y.finite_real_spectrum.continuousOn f
  have hs := hY.isHermitian.isSelfAdjoint
  nth_rw 2 [← cfc_id' ℝ Y]
  unfold spdInvSqrt
  rw [← cfc_mul _ _ Y (hc _) (hc _), ← cfc_mul _ _ Y (hc _) (hc _), ← cfc_one ℝ Y]
  refine cfc_congr fun t ht => ?_
  have h := hY.isStrictlyPositive.spectrum_pos ht
  have := Real.sqrt_pos.2 h
  show _ = (1 : ℝ)
  field_simp
  exact (Real.sq_sqrt h.le).symm

private theorem posDef_conj {L X : Mat n} (hL : IsUnit L) (hX : X.PosDef) :
    (L * X * Lᵀ).PosDef :=
  hL.posDef_star_right_conjugate_iff.mpr hX

private theorem dr_congr (X Y L : Mat n) (hX : X.PosDef) (hY : Y.PosDef)
    (hL : IsUnit L.det) : dR (L * X * Lᵀ) (L * Y * Lᵀ) = dR X Y := by
  set B := spdInvSqrt Y
  set C := spdInvSqrt (L * Y * Lᵀ)
  have h : C * (L * Y * Lᵀ) * C = 1 :=
    invSqrt_conj_self (posDef_conj (L.isUnit_iff_isUnit_det.mpr hL) hY)
  have hB : Bᵀ = B := IsSelfAdjoint.cfc
  have hC : Cᵀ = C := IsSelfAdjoint.cfc
  have hS : Y * B * B = 1 :=
    mul_eq_one_comm.mp (by rw [← mul_assoc]; exact invSqrt_conj_self hY)
  set U := C * L * (Y * B) with hU
  have hUB : U * B = C * L := by rw [hU, mul_assoc, hS, mul_one]
  have hBU : B * Uᵀ = Lᵀ * C := by
    simpa only [transpose_mul, hB, hC] using congrArg transpose hUB
  have h1 : U * Uᵀ = 1 := by
    rw [← h, show U * Uᵀ = C * L * Y * (B * Uᵀ) by simp only [hU, mul_assoc], hBU]
    simp only [mul_assoc]
  have e : U * (B * X * B) * Uᵀ = C * (L * X * Lᵀ) * C := by
    rw [show U * (B * X * B) * Uᵀ = U * B * X * (B * Uᵀ) by simp only [mul_assoc], hUB, hBU]
    simp only [mul_assoc]
  have hW : (B * X * B).IsHermitian := by
    simpa [hB] using isHermitian_mul_mul_conjTranspose B hX.isHermitian
  show frobNorm (cfc Real.log (C * (L * X * Lᵀ) * C)) =
    frobNorm (cfc Real.log (B * X * B))
  rw [← e, cfc_conj _ h1 hW, frob_conj h1]

private theorem dle_congr (X Y Q : Mat n) (c : ℝ) (hX : X.PosDef) (hY : Y.PosDef)
    (hQ : Q * Qᵀ = 1) (hc : 0 < c) :
    dLE ((c • Q) * X * (c • Q)ᵀ) ((c • Q) * Y * (c • Q)ᵀ) = dLE X Y := by
  have hq : IsUnit Q := isUnit_iff_exists_inv.mpr ⟨Qᵀ, hQ⟩
  have key (Z : Mat n) (hZ : Z.PosDef) : spdLog ((c • Q) * Z * (c • Q)ᵀ) =
      algebraMap ℝ (Mat n) (Real.log (c * c)) + Q * spdLog Z * Qᵀ := by
    simp only [transpose_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
    exact (CFC.log_smul' _ (mul_pos hc hc) (posDef_conj hq hZ).isStrictlyPositive).trans
      (congrArg _ (cfc_conj Real.log hQ hZ.isHermitian))
  unfold dLE
  rw [key X hX, key Y hY, add_sub_add_left_eq_sub, ← sub_mul, ← mul_sub, frob_conj hQ]

private theorem dle_eq_dr (X Y : Mat n) (hX : X.PosDef) (hY : Y.PosDef)
    (hXY : Commute X Y) : dLE X Y = dR X Y := by
  set B := spdInvSqrt Y
  have hBX : Commute B X := hXY.symm.cfc_real _
  have hBY : Commute B Y := (Commute.refl Y).cfc_real _
  have hi : Y⁻¹ = B * B := inv_eq_left_inv
    (by rw [mul_assoc, hBY.eq, ← mul_assoc]; exact invSqrt_conj_self hY)
  have hc : Commute (CFC.log X) (-CFC.log Y) :=
    ((hXY.cfc_real _).symm.cfc_real _).symm.neg_right
  show frobNorm (CFC.log X - CFC.log Y) = frobNorm (CFC.log (B * X * B))
  rw [← CFC.log_exp (CFC.log X - CFC.log Y), sub_eq_add_neg, exp_add_of_commute _ _ hc, exp_neg,
    CFC.exp_log X hX.isStrictlyPositive, CFC.exp_log Y hY.isStrictlyPositive, hi, ← mul_assoc,
    ← hBX.eq]

private theorem two_eig (Z : Mat 2) (hZ : Z.IsHermitian) (ht : Z.trace = 17 / 4) (hd : Z.det = 1) :
    Z.PosDef ∧ spdLog Z = (8 * (Real.log 4 / 15)) • Z + (-17 * (Real.log 4 / 15)) • 1 := by
  have hs : ∀ t ∈ spectrum ℝ Z, t = 4 ∨ t = 4⁻¹ := fun t h => by
    rw [mem_spectrum_iff_isRoot_charpoly, charpoly_fin_two, ht, hd] at h
    simp at h
    have : (t - 4) * (t - 4⁻¹) = 0 := by linear_combination h
    simpa [sub_eq_zero] using this
  refine ⟨hZ.posDef_iff_eigenvalues_pos.2 fun i => ?_, ?_⟩
  · rcases hs _ (hZ.eigenvalues_mem_spectrum_real i) with e | e <;> rw [e] <;> norm_num
  · have := hZ.isSelfAdjoint
    rw [← Algebra.algebraMap_eq_smul_one, ← cfc_const_mul_id (R := ℝ) _ Z, ← cfc_add_const ..]
    refine cfc_congr fun t h => ?_
    rcases hs t h with rfl | rfl <;> simp <;> ring

private theorem example_ne :
    ∃ (X Y L : Mat 2), X.PosDef ∧ Y.PosDef ∧ IsUnit L.det ∧
      dLE X Y ≠ dR X Y ∧ dLE (L * X * Lᵀ) (L * Y * Lᵀ) ≠ dLE X Y := by
  let b := Real.sqrt (189 / 100)
  have hb : b * b = 189 / 100 := Real.mul_self_sqrt (by norm_num)
  let X : Mat 2 := !![17 / 5, b; b, 17 / 20]
  let Y : Mat 2 := !![4, 0; 0, 4⁻¹]
  let M : Mat 2 := !![17 / 20, b; b, 17 / 5]
  let L : Mat 2 := !![2⁻¹, 0; 0, 2]
  have key (a c d : ℝ) (h : a + d = 17 / 4) (h' : a * d - c * c = 1) :=
    two_eig !![a, c; c, d] (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
      (by simpa [trace_fin_two]) (by simpa [det_fin_two_of])
  obtain ⟨hX, eX⟩ := key (17 / 5) b (17 / 20) (by norm_num) (by rw [hb]; norm_num)
  obtain ⟨hY, eY⟩ := key 4 0 4⁻¹ (by norm_num) (by norm_num)
  obtain ⟨hM, eM⟩ := key (17 / 20) b (17 / 5) (by norm_num) (by rw [hb]; norm_num)
  have hL : IsUnit L.det := by simp [L, det_fin_two_of]
  have h1 : L * Y * Lᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [L, Y, mul_apply, Fin.sum_univ_two]
  have h2 : L * X * Lᵀ = M := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [L, X, M, mul_apply, Fin.sum_univ_two] <;> ring
  have h : dLE (L * X * Lᵀ) (L * Y * Lᵀ) = dR X Y := by
    rw [← dr_congr X Y L hX hY hL, h1, h2]
    exact dle_eq_dr M 1 hM .one (.one_right M)
  have hne : dLE X Y ≠ dR X Y := by
    rw [← h, h1, h2]
    unfold dLE
    rw [show spdLog X = _ from eX, show spdLog Y = _ from eY, show spdLog M = _ from eM,
      show spdLog (1 : Mat 2) = 0 from CFC.log_one, sub_zero]
    simp [frobNorm, trace_fin_two, mul_apply, Fin.sum_univ_two]
    have hs : 0 < Real.log 4 / 15 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
    refine (Real.sqrt_lt_sqrt (by ring_nf; positivity) ?_).ne
    nlinarith [mul_pos hs hs]
  exact ⟨X, Y, L, hX, hY, hL, hne, h.trans_ne hne.symm⟩

end OMA.Aux_mo_316629

open OMA.Aux_mo_316629 in
theorem OMA.solution : type_of% @OMA.S_mo_316629.main := by
  exact ⟨dle_eq_dr, dr_congr, dle_congr, example_ne⟩
