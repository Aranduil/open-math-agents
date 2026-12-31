import OMAStatements.S_mo_281853
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

open OMA.S_mo_281853

namespace OMA.P_mo_281853

lemma dot_comm (u v : Fin 3 → ℝ) : dot3 u v = dot3 v u := by
  unfold dot3
  ring

lemma dot_combination (u v w : Fin 3 → ℝ) (a b : ℝ) :
    dot3 (a • u + b • v) w = a * dot3 u w + b * dot3 v w := by
  simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma projection_identity (T N v : Fin 3 → ℝ) (i : Fin 3) :
    dot3 v (cross3 T N) * cross3 T N i =
      (dot3 T T * dot3 N N - dot3 T N ^ 2) * v i
      - dot3 N N * dot3 v T * T i - dot3 T T * dot3 v N * N i
      + dot3 T N * (dot3 v N * T i + dot3 v T * N i) := by
  fin_cases i <;> simp [dot3, cross3] <;> ring

lemma plane_equiv (T N B : Fin 3 → ℝ)
    (hTN : dot3 T N = 0) (hTB : dot3 T B = 0)
    (hNN : dot3 N N = 1) (hBB : dot3 B B = 1) (hNB : dot3 N B = 0)
    (expand : ∀ v : Fin 3 → ℝ, dot3 T v = 0 →
      v = dot3 v N • N + dot3 v B • B) :
    Nonempty (normalPlane T ≃ₗ[ℝ] (Fin 2 → ℝ)) := by
  have hBN : dot3 B N = 0 := (dot_comm B N).trans hNB
  refine ⟨{
    toFun := fun v => ![dot3 v.val N, dot3 v.val B]
    invFun := fun c => ⟨c 0 • N + c 1 • B, ?_⟩
    left_inv := ?_
    right_inv := ?_
    map_add' := ?_
    map_smul' := ?_ }⟩
  · intro u v
    funext i
    fin_cases i <;>
      simp [dot3, Pi.add_apply, Submodule.coe_add] <;> ring
  · intro c v
    funext i
    fin_cases i <;>
      simp [dot3, Pi.smul_apply, Submodule.coe_smul, smul_eq_mul] <;> ring
  · change dot3 T (c 0 • N + c 1 • B) = 0
    rw [dot_comm T, dot_combination, dot_comm N T, dot_comm B T, hTN, hTB]
    ring
  · intro v
    apply Subtype.ext
    exact (expand v.val v.property).symm
  · intro c
    funext i
    fin_cases i <;> simp [dot_combination, hNN, hBN, hNB, hBB]

end OMA.P_mo_281853

open OMA.P_mo_281853

theorem OMA.solution : type_of% @OMA.S_mo_281853.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n k L hk
    constructor
    · exact ⟨LinearEquiv.congrRight (L.quotientEquivOfIsCompl Lᗮ L.isCompl_orthogonal)⟩
    · have h := L.finrank_add_finrank_orthogonal
      rw [hk, finrank_euclideanSpace_fin] at h
      have hd : Module.finrank ℝ Lᗮ = n - k := by omega
      rw [Module.finrank_linearMap, hk, hd]
  · intro K _ n τ τ_dual ν₁ ν₂ h₁ h₂
    have e₁ : ν₁ = (n : K) - τ := by linear_combination h₁
    have e₂ : ν₂ = (n : K) - τ := by linear_combination h₂
    rw [e₁, e₂]
    refine ⟨rfl, rfl, ?_⟩
    push_cast
    ring
  · intro T N hTT hNN hTN
    let B := cross3 T N
    change dot3 B B = 1 ∧ dot3 T B = 0 ∧ dot3 N B = 0 ∧ _ ∧ _
    have hBB : dot3 B B = 1 := by
      have h : dot3 B B = dot3 T T * dot3 N N - dot3 T N ^ 2 := by
        simp [B, dot3, cross3]
        ring
      simpa [hTT, hNN, hTN] using h
    have hTB : dot3 T B = 0 := by
      simp [B, dot3, cross3]
      ring
    have hNB : dot3 N B = 0 := by
      simp [B, dot3, cross3]
      ring
    have expand (v : Fin 3 → ℝ) (hv : dot3 T v = 0) :
        v = dot3 v N • N + dot3 v B • B := by
      funext i
      have h := projection_identity T N v i
      rw [← show B = cross3 T N from rfl, hTT, hNN, hTN, dot_comm v T, hv] at h
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    exact ⟨hBB, hTB, hNB, expand, plane_equiv T N B hTN hTB hNN hBB hNB expand⟩
