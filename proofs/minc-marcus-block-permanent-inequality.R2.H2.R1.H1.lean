import OMAReductions.R_minc_marcus_block_permanent_inequality_R2_H2_R1

-- Credit: @GusEllerm

open Matrix ComplexOrder in
open OMA.S_minc_marcus_block_permanent_inequality (IsHermitianPSD IsHermitianPD block) in
theorem OMA.solution : OMA.R_minc_marcus_block_permanent_inequality_R2_H2_R1.H1 :=
  by
  intro m k A hA hu ⟨i, j, hij, hblk⟩
  have hP : A.PosSemidef := .of_dotProduct_mulVec_nonneg hA.1 fun x =>
    Complex.nonneg_iff.2 ⟨hA.2 x, (hA.1.im_star_dotProduct_mulVec_self x).symm⟩
  have hPD := hP.posDef_iff_isUnit.2 hu
  have := hu.invertible
  have hM := hPD.inv
  have hMA := inv_mul_of_invertible A
  have hAM := mul_inv_of_invertible A
  obtain ⟨p, q, hq, hMq⟩ : ∃ p q : Fin m × Fin k, q.1 ≠ p.1 ∧ A⁻¹ q p ≠ 0 := by
    by_contra! h
    have hT : A⁻¹.BlockTriangular Prod.fst := fun r s hrs => h s r hrs.ne'
    have h' := blockTriangular_inv_of_blockTriangular hT
    rw [inv_inv_of_invertible] at h'
    refine hblk (by
      ext a b
      obtain hlt | hlt := hij.lt_or_gt
      · exact (hA.1.apply _ _).symm.trans (by rw [h' hlt, star_zero]; rfl)
      · exact h' hlt)
  have ht := RCLike.inv_pos_of_pos (K := ℂ) (hM.diag_pos (i := p))
  set t := (A⁻¹ p p)⁻¹ with htdef
  set E := single p p t with hE
  have hEME : E * A⁻¹ * E = E := by
    rw [hE, single_mul_mul_single, htdef, inv_mul_cancel₀ hM.diag_pos.ne', one_mul]
  have hEh : Eᴴ = E := by rw [hE, conjTranspose_single, (IsSelfAdjoint.of_nonneg ht.le).star_eq]
  have hB0 : (A - E) * (A⁻¹ * E) = 0 := by
    rw [sub_mul, ← mul_assoc, hAM, one_mul, ← mul_assoc, hEME, sub_self]
  have hBT : (1 - A⁻¹ * E)ᴴ * A * (1 - A⁻¹ * E) = A - E := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, hEh, hM.1.eq, sub_mul, one_mul,
      mul_assoc E, hMA, mul_one, mul_sub, mul_one, hB0, sub_zero]
  have hB := hP.conjTranspose_mul_mul_same (1 - A⁻¹ * E)
  rw [hBT] at hB
  refine ⟨p, t, ?_, ⟨hB.1, hB.re_dotProduct_nonneg⟩,
    ⟨(A⁻¹ * E) *ᵥ Pi.single p 1, fun h => ?_, by rw [mulVec_mulVec, hB0, zero_mulVec]⟩,
    fun i => ?_, ?_⟩
  · by_contra! h
    have h' := congrFun₂ hMA q p
    rw [mul_apply, Finset.sum_eq_single p, one_apply_ne (ne_of_apply_ne _ hq)] at h'
    · exact mul_ne_zero hMq hPD.diag_pos.ne' h'
    · intro u _ hup
      rw [← hA.1.apply, h u hup, star_zero, mul_zero]
    · simp
  · have h' := congrFun h q
    simp [E, hMq, ht.ne'] at h'
  · have hS : Function.Injective ((1 - A⁻¹ * E).submatrix id (Prod.mk i)).mulVec := fun u v h => by
      rw [← sub_eq_zero, ← mulVec_sub] at h
      rw [← sub_eq_zero]
      generalize u - v = w at h ⊢
      let z : Fin m × Fin k → ℂ := fun r => if r.1 = i then w r.2 else 0
      have hz : ∀ r, z r = A⁻¹ r p * (t * z p) := fun r => by
        have : (1 - A⁻¹ * E) *ᵥ z = 0 := by
          rw [← h]; ext r; simp [mulVec, dotProduct, z, Fintype.sum_prod_type]
        rw [sub_mulVec, one_mulVec, sub_eq_zero, ← mulVec_mulVec, hE, single_mulVec] at this
        exact (congrFun this r).trans (dotProduct_single _ _ _)
      have hzp : z p = 0 := by
        by_contra h0
        have h1 : z q ≠ 0 := by
          rw [hz]; exact mul_ne_zero hMq (mul_ne_zero ht.ne' h0)
        simp [z] at h0 h1
        exact hq (h1.1.trans h0.1.symm)
      ext a
      simpa [z] using (hz (i, a)).trans (by rw [hzp, mul_zero, mul_zero])
    have h : (block (A - E) i i).PosDef := by
      rw [← hBT]; exact hPD.conjTranspose_mul_mul_same hS
    exact ⟨h.1, fun x => h.re_dotProduct_pos⟩
  · have hE0 : E.PosSemidef := by
      rw [hE, ← diagonal_single]; exact .diagonal (Pi.single_nonneg.2 ht.le)
    have h := (hP.conjTranspose_mul_mul_same (diagonal (Function.update 1 p 0))).add hE0
    convert (show IsHermitianPSD _ from ⟨h.1, h.re_dotProduct_nonneg⟩) using 1
    ext r s
    simp [diagonal_conjTranspose, Function.update_apply, E, single_apply]
    split_ifs <;> grind
