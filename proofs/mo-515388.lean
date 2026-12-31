import OMAStatements.S_mo_515388

namespace OMA.S_mo_515388

open Matrix

private noncomputable def contract : M →ₗ[ℂ] Tri :=
  LinearMap.lcomp ℂ (V →ₗ[ℂ] V →ₗ[ℂ] ℂ) crossProduct ∘ₗ LinearMap.llcomp ℂ V V (V →ₗ[ℂ] ℂ) ∘ₗ (toLinearMap₂' ℂ).toLinearMap

private theorem value (H : M) (x y z : V) : contract H x y z = (H *ᵥ z) ⬝ᵥ (x ⨯₃ y) := by
  simp [contract, toLinearMap₂'_apply', dotProduct_comm]

-- 提取三个有向坐标平面上的系数。
private def coeff : Tri →ₗ[ℂ] M where
  toFun F := of fun i j => F (Pi.single (i+1) 1) (Pi.single (i+2) 1) (Pi.single j 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem coeff_contract (H : M) : coeff (contract H) = H := by
  ext i j
  change contract H (Pi.single (i+1) 1) (Pi.single (i+2) 1) (Pi.single j 1) = H i j
  fin_cases i <;> simp [value, cross_apply] <;> rfl

private theorem reconstruct (F : Tri) (hf : ∀ x z : V, F x x z = 0) :
    contract (coeff F) = F := by
  have skew (a b z : V) : F a b z = - F b a z := by
    simpa [hf, eq_neg_iff_add_eq_zero] using hf (a + b) z
  let e := Pi.basisFun ℂ (Fin 3)
  refine e.ext fun i => e.ext fun j => e.ext fun k => ?_
  fin_cases i <;> fin_cases j <;> simp [e, value, cross_apply, hf] <;> first | rfl | exact (skew _ _ _).symm

private theorem rotate_form {R : M} (hr : IsRotation R) (H : M) (x y z : V) :
    contract (R * H * Rᵀ) (R *ᵥ x) (R *ᵥ y) (R *ᵥ z) = contract H x y z := by
  have h (a b c : V) : (R *ᵥ a) ⬝ᵥ ((R *ᵥ b) ⨯₃ (R *ᵥ c)) = R.det * (a ⬝ᵥ (b ⨯₃ c)) := by
    simp only [mulVec, vec3_dotProduct, cross_apply, det_fin_three, cons_val]
    ring
  rw [value, value, mulVec_mulVec, Matrix.mul_assoc, hr.1, mul_one, ← mulVec_mulVec, h, hr.2.1, one_mul]

private theorem rotate_spin {R H : M} (hr : IsRotation R) (hh : SpinTwo H) :
    SpinTwo (R * H * Rᵀ) :=
  ⟨by simp [hh.1, Matrix.mul_assoc], by rw [trace_mul_cycle, hr.1, one_mul, hh.2]⟩

private def D : M := diagonal ![1,-1,0]
private def A : M := !![1,0,0; 0,-1,0; 0,0,-1]
private def J : M := !![0,-1,0; 1,0,0; 0,0,1]
private def C : M := !![0,0,1; 1,0,0; 0,1,0]
private noncomputable def Q : M := !![3/5,-4/5,0; 4/5,3/5,0; 0,0,1]

private theorem rots : IsRotation A ∧ IsRotation J ∧ IsRotation C ∧ IsRotation Q := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine ⟨Matrix.ext fun i j => ?_, (det_fin_three _).trans ?_, fun i j => ?_⟩ <;> (try fin_cases i) <;> (try fin_cases j) <;>
    norm_num [A, J, C, Q, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, star_div₀, cons_val_two, vecHead, vecTail]

private theorem scalar {T : M →ₗ[ℂ] M}
    (ht : ∀ R, IsRotation R → ∀ H, SpinTwo H → T (R * H * Rᵀ) = R * T H * Rᵀ) :
    ∃! c : ℂ, ∀ H : M, SpinTwo H → T H = c • H := by
  have sD : SpinTwo D := ⟨diagonal_transpose _, by simp [D, trace_diagonal, Fin.sum_univ_three]⟩
  let c := T D 0 0
  have d : T D = c • D := by
    have ha := ht A rots.1 D sD
    have hb := ht J rots.2.1 D sD
    have e : A * D * Aᵀ = D ∧ J * D * Jᵀ = -D := by
      refine ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp only [Matrix.neg_apply, Matrix.mul_apply, transpose_apply, Fin.sum_univ_three] <;> simp [A, J, D]
    rw [e.1] at ha
    rw [e.2, map_neg] at hb
    rw [← Matrix.ext_iff] at ha hb ⊢
    simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_three] at ha hb
    simp [A, J, D, c, Fin.forall_fin_succ, CharZero.eq_neg_self_iff] at ha hb ⊢
    grind
  have conj : ∀ P, IsRotation P → ∀ X, SpinTwo X ∧ T X = c • X →
      SpinTwo (P * X * Pᵀ) ∧ T (P * X * Pᵀ) = c • (P * X * Pᵀ) := fun P hp X h =>
    ⟨rotate_spin hp h.1, by rw [ht P hp X h.1, h.2, mul_smul_comm, smul_mul_assoc]⟩
  refine ⟨c, fun H hh => ?_, fun b hb => by simpa [c, D] using (congrFun₂ (hb D sD) 0 0).symm⟩
  have ex : H = (H 0 0 + 7/24 * (H 0 1 - H 0 2)) • D + (7/24 * (H 1 2 - H 0 2) - H 2 2) • (C * D * Cᵀ)
      + (25/24 * H 0 1) • (Q * D * Qᵀ) + (25/24 * H 1 2) • (C * (Q * D * Qᵀ) * Cᵀ)
      + (25/24 * H 0 2) • (C * (C * (Q * D * Qᵀ) * Cᵀ) * Cᵀ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, transpose_apply, Fin.sum_univ_three] <;>
      simp [C, Q, D, show H 1 1 = -H 0 0 - H 2 2 by linear_combination (trace_fin_three H).symm.trans hh.2] <;> ring_nf <;> apply congrFun₂ hh.1
  have f := conj Q rots.2.2.2 D ⟨sD, d⟩
  have f' := conj C rots.2.2.1 _ f
  rw [ex]
  simp only [map_add, map_smul, d, (conj C rots.2.2.1 D ⟨sD, d⟩).2, f.2, f'.2, (conj C rots.2.2.1 _ f').2]
  module

end OMA.S_mo_515388

open OMA.S_mo_515388 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_515388.main := by
  have inj := Function.LeftInverse.injective coeff_contract
  refine ⟨contract, value, inj, fun F => ⟨?_, fun h => ⟨_, reconstruct F h⟩⟩,
    fun _ => rotate_form, fun H x y z => ?_, fun T => ⟨?_, ?_⟩⟩
  · rintro ⟨H, rfl⟩ x z
    simp [value]
  · simp only [value, trace_fin_three, mulVec, vec3_dotProduct, cross_apply, Matrix.cons_val]
    ring
  · rintro ⟨ha, ht⟩
    have hu (H : M) (hh : SpinTwo H) := reconstruct (T H) (ha H hh)
    obtain ⟨c, hc, huniq⟩ := scalar (T := coeff ∘ₗ T) fun R hr H hh => by
      apply inj
      refine LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => ?_
      have h := ht R hr H hh (Rᵀ *ᵥ x) (Rᵀ *ᵥ y) (Rᵀ *ᵥ z)
      rw [← hu H hh, ← hu _ (rotate_spin hr hh), ← rotate_form hr (coeff (T H))] at h
      simp only [mulVec_mulVec, mul_eq_one_comm.mp hr.1, one_mulVec] at h
      exact h
    refine ⟨c, fun H hh => ?_, fun b hb => huniq b fun H hh => by simp [hb H hh, coeff_contract]⟩
    rw [← hu H hh, ← map_smul, ← hc H hh]
    rfl
  · rintro ⟨c, hc, _⟩
    refine ⟨fun H hh x z => by simp [hc H hh, value], fun R hr H hh x y z => ?_⟩
    simp [hc _ (rotate_spin hr hh), hc H hh, rotate_form hr]
