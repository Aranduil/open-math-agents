import OMAStatements.S_mo_438543_c2

namespace OMA.P_mo_438543_c2
open Matrix OMA.S_mo_438543_c2

variable {m : ℕ}

lemma row_dot {L : Matrix (Fin m) (Fin m) ℝ} (hL : L * Lᵀ = 1) (i j : Fin m) :
    L.row i ⬝ᵥ L.row j = if i = j then 1 else 0 :=
  (congrFun₂ hL i j).trans one_apply

lemma row_eig {L G : Matrix (Fin m) (Fin m) ℝ} {d : Fin m → ℝ} (hL : L * Lᵀ = 1)
    (hG : G = Lᵀ * diagonal d * L) (i : Fin m) : G *ᵥ L.row i = d i • L.row i := by
  have h : G * Lᵀ = Lᵀ * diagonal d := by rw [hG, Matrix.mul_assoc, hL, Matrix.mul_one]
  ext k
  exact (congrFun₂ h k i).trans ((mul_diagonal ..).trans (mul_comm ..))

lemma eq_zero_of_rows {L : Matrix (Fin m) (Fin m) ℝ} (hL : Lᵀ * L = 1) (x : Fin m → ℝ)
    (h : ∀ i, L.row i ⬝ᵥ x = 0) : x = 0 := by
  rw [← one_mulVec x, ← hL, ← mulVec_mulVec, show L *ᵥ x = 0 from funext h, mulVec_zero]

lemma dot_tr (X : Matrix (Fin m) (Fin m) ℝ) (a b : Fin m → ℝ) :
    (Xᵀ *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (X *ᵥ b) := by
  rw [mulVec_transpose, dotProduct_mulVec]

end OMA.P_mo_438543_c2

open Matrix OMA.S_mo_438543_c2 OMA.P_mo_438543_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_438543_c2.main := by
  intro m G H X L M d e Γ d3 hL hM _ hG hH _ hE
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at hE
  obtain ⟨e1, -, e3, e4⟩ := hE
  have gv := row_eig hL.2 hG
  have hw := row_eig hM.2 hH
  have vv := row_dot hL.2
  have ww := row_dot hM.2
  have xx : ∀ i, X *ᵥ (Xᵀ *ᵥ L.row i) = (1 - d i ^ 2) • L.row i := fun i => by
    have h := congrArg (· *ᵥ L.row i) e1
    simp only [add_mulVec, ← mulVec_mulVec, gv, mulVec_smul, one_mulVec, smul_smul] at h
    rw [sub_smul, one_smul, pow_two]
    exact eq_sub_of_add_eq' h
  have hx : ∀ i, H *ᵥ (Xᵀ *ᵥ L.row i) = -(d i) • (Xᵀ *ᵥ L.row i) := fun i => by
    have h := congrArg (· *ᵥ L.row i) e3
    simp only [add_mulVec, ← mulVec_mulVec, gv, mulVec_smul, zero_mulVec] at h
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_right h
  have xtx : ∀ y, Xᵀ *ᵥ (X *ᵥ y) + H *ᵥ (H *ᵥ y) = y := fun y => by
    simpa [add_mulVec] using congrArg (· *ᵥ y) e4
  have xw : ∀ j, e j ^ 2 = 1 → X *ᵥ M.row j = 0 := fun j hj => by
    have h : Xᵀ *ᵥ (X *ᵥ M.row j) = 0 := by
      simpa [hw, mulVec_smul, smul_smul, ← pow_two, hj] using xtx (M.row j)
    exact dotProduct_self_eq_zero.mp (by rw [← dot_tr, h, zero_dotProduct])
  have xvxv : ∀ i j, (Xᵀ *ᵥ L.row i) ⬝ᵥ (Xᵀ *ᵥ L.row j) = if i = j then 1 - d j ^ 2 else 0 :=
    fun i j => by rw [dot_tr, xx, dotProduct_smul, vv]; split_ifs <;> simp
  have xv0 : ∀ i, d i ^ 2 = 1 → Xᵀ *ᵥ L.row i = 0 := fun i hi =>
    dotProduct_self_eq_zero.mp (by simp [xvxv, hi])
  have xvw : ∀ i j, e j ^ 2 = 1 → (Xᵀ *ᵥ L.row i) ⬝ᵥ M.row j = 0 := fun i j hj => by
    rw [dot_tr, xw j hj, dotProduct_zero]
  have horth : ∀ k l, k ≠ l → blockVec X L M d e k ⬝ᵥ blockVec X L M d e l = 0 := by
    rintro (⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩) (⟨j, hj⟩ | ⟨j, hj⟩ | ⟨j, hj⟩) hne <;>
    rcases eq_or_ne i j with rfl | h <;>
    simp [blockVec, vv, ww, xvxv, xvw, dotProduct_comm (M.row _), *] <;>
    first | ring1 | cases hne rfl
  have hself : ∀ k, blockVec X L M d e k ⬝ᵥ blockVec X L M d e k ≠ 0 := by
    rintro (⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩) h <;>
    simp [blockVec, vv, ww, xvxv] at h <;>
    exact hi (by linarith)
  have hli : LinearIndependent ℝ (blockVec X L M d e) :=
    LinearMap.linearIndependent_of_isOrthoᵢ (B := dotProductBilin ℝ ℝ) (by exact horth) hself
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range (blockVec X L M d e)) := by
    rw [top_le_iff]
    by_contra h
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (Ne.lt_top h)
    obtain ⟨z, rfl⟩ := (dotProductEquiv ℝ _).surjective f
    have h0 : ∀ k, blockVec X L M d e k ⬝ᵥ z = 0 := fun k =>
      (dotProduct_comm ..).trans (hle (Submodule.subset_span ⟨k, rfl⟩))
    obtain ⟨x, y, rfl⟩ : ∃ x y, z = Sum.elim x y := ⟨_, _, (Sum.elim_comp_inl_inr z).symm⟩
    have hp : ∀ i, (1 + d i) * (L.row i ⬝ᵥ x) + (Xᵀ *ᵥ L.row i) ⬝ᵥ y = 0 := fun i => by
      by_cases hi : d i = -1
      · simp [xv0 i (by simp [hi]), hi]
      · simpa [blockVec] using h0 (.inl ⟨i, hi⟩)
    have hq : ∀ i, (1 - d i) * (L.row i ⬝ᵥ x) - (Xᵀ *ᵥ L.row i) ⬝ᵥ y = 0 := fun i => by
      by_cases hi : d i = 1
      · simp [xv0 i (by simp [hi]), hi]
      · simpa [blockVec, ← sub_eq_add_neg] using h0 (.inr (.inl ⟨i, hi⟩))
    have hvx : ∀ i, L.row i ⬝ᵥ x = 0 := fun i => by linarith [hp i, hq i]
    have hx0 := eq_zero_of_rows hL.1 x hvx
    have hXy : X *ᵥ y = 0 := eq_zero_of_rows hL.1 _ fun i => by simpa [hvx, dot_tr] using hp i
    have hy0 : y = 0 := eq_zero_of_rows hM.1 y fun j => by
      by_cases hj : e j ^ 2 = 1
      · simpa [blockVec] using h0 (.inr (.inr ⟨j, hj⟩))
      · have h := congrArg (· ⬝ᵥ y) (xtx (M.row j))
        rw [add_dotProduct, dot_tr, hXy, dotProduct_zero, zero_add, hw, mulVec_smul, hw, smul_smul,
          ← pow_two, smul_dotProduct] at h
        exact (mul_left_eq_self₀.mp h).resolve_left hj
    exact hf (by simp [hx0, hy0])
  refine ⟨.mk hli hspan, ?_⟩
  rw [Module.Basis.coe_mk]
  refine ⟨fun _ => rfl, fun k => ?_, horth⟩
  rcases k with ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ <;>
  ext (k | k) <;>
  simp [-mulVec_mulVec, blockVec, eigenvalue, fromBlocks_mulVec, mulVec_smul, mulVec_neg,
    gv, hw, xx, hx, xw, h] <;>
  ring
