import OMAReductions.R_wpc_lang_trotter_conjecture_R2_H1_R2
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

open Matrix OMA.S_wpc_lang_trotter_conjecture

theorem OMA.solution : OMA.R_wpc_lang_trotter_conjecture_R2_H1_R2.H4 := by
  classical
  intro E n _ c r hu hl
  have one : (1 : Matrix (Fin 2) (Fin 2) (ZMod n)) ∈ galoisImage c := by
    refine ⟨1, fun P => ?_⟩
    have eq : torsionAction 1 P = P := by
      apply Subtype.ext
      exact WeierstrassCurve.Affine.Point.map_id (W' := E.toAffine) P.val
    rw [eq, Matrix.one_mulVec]
  have mul : ∀ X ∈ galoisImage c, ∀ Y ∈ galoisImage c, X * Y ∈ galoisImage c := by
    rintro X ⟨g, hg⟩ Y ⟨h, hh⟩
    refine ⟨g * h, fun P => ?_⟩
    have eq : torsionAction (g * h) P = torsionAction g (torsionAction h P) := by
      apply Subtype.ext
      let G : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := g
      let H : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := h
      exact (WeierstrassCurve.Affine.Point.map_map (W' := E.toAffine)
        H.toAlgHom G.toAlgHom P.val).symm
    rw [eq, hg, hh, Matrix.mulVec_mulVec]
  refine ⟨mul, fun t => ?_⟩
  have lines (k : ℕ) :
      !![1, r * k; 0, 1] ∈ galoisImage c ∧ !![1, 0; r * k, 1] ∈ galoisImage c := by
    induction k with
    | zero =>
        have h : !![(1 : ZMod n), 0; 0, 1] = 1 := by
          ext i j
          fin_cases i <;> fin_cases j <;> rfl
        simp only [Nat.cast_zero, mul_zero, h]
        exact ⟨one, one⟩
    | succ k ih =>
        obtain ⟨a, b⟩ := ih
        have e := mul _ a _ hu
        have f := mul _ b _ hl
        simp [mul_add, add_comm] at e f ⊢
        exact ⟨e, f⟩
  simpa only [ZMod.natCast_zmod_val] using lines t.val
