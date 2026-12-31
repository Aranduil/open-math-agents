import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @charlesbreeze
-- Credit: @drdedge (parent reduction), @William7743 (finite tests), @Hennyrick (statement)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/405050

open Finset MvPolynomial Module

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.H3 := by
  classical
  intro n e m N B Q
  let coord (q : MvPolynomial (Fin (n+1)) ℂ) (k : Fin m) : ℂ :=
    if h : q.IsHomogeneous e then B.repr ⟨q,h⟩ k else 0
  let L : ℝ := 1 + ∑ q ∈ Q, ∑ k, ‖coord q k‖
  have hL : 0 < L := by unfold L; positivity
  let δ : ℝ := 1 / ((N : ℝ) + 1)^2
  refine ⟨δ / L, div_pos (by unfold δ; positivity) hL, ?_⟩
  intro z p hp t ht a b herror
  let D : Fin m → Fin N → ℂ := fun k l => coord (p l) k
  have hD (k : Fin m) (l : Fin N) : ‖D k l‖ ≤ L := by
    calc
      _ ≤ ∑ r, ‖coord (p l) r‖ :=
        Finset.single_le_sum (f := fun r => ‖coord (p l) r‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
      _ ≤ ∑ q ∈ Q, ∑ r, ‖coord q r‖ :=
        Finset.single_le_sum (f := fun q => ∑ r, ‖coord q r‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (hp l).1
      _ ≤ L := le_add_of_nonneg_left zero_le_one
  have hexp (i l : Fin N) :
      eval (z i) (p l) = ∑ k, D k l * eval (z i) (B k).val := by
    let P : homogeneousSubmodule (Fin (n+1)) ℂ e := ⟨p l, (hp l).2⟩
    have hu := congrArg (fun w : homogeneousSubmodule (Fin (n+1)) ℂ e =>
      eval (z i) w.val) (B.sum_repr P)
    simpa [-Module.Basis.sum_repr, D, coord, (hp l).2, P, Submodule.coe_sum, MvPolynomial.smul_eq_C_mul] using hu.symm
  let C : Matrix (Fin t) (Fin N) ℂ := Matrix.of fun h l => ∑ k, b h k * D k l
  let M : Matrix (Fin N) (Fin N) ℂ := (Matrix.of a) * C
  have hker : LinearMap.ker C.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa using ht)
  obtain ⟨u, hu, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hCu : C.mulVec u = 0 := LinearMap.mem_ker.mp hu
  refine ⟨M, u, hne, ?_, ?_⟩
  · intro i
    change (M.mulVec u) i = 0
    rw [show M = Matrix.of a * C from rfl, ← Matrix.mulVec_mulVec, hCu, Matrix.mulVec_zero]
    rfl
  intro i l
  have hm : M i l = ∑ k, D k l * (∑ h, a i h * b h k) := by
    simp only [M, C, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun h _ => by ring
  rw [dist_eq_norm, hexp, hm, ← Finset.sum_sub_distrib]
  refine le_trans (norm_sum_le _ _) ?_
  calc
    _ ≤ ∑ k, L * ‖eval (z i) (B k).val - ∑ h, a i h * b h k‖ := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← mul_sub, norm_mul, norm_sub_rev]
      exact mul_le_mul_of_nonneg_right (hD k l) (norm_nonneg _)
    _ ≤ δ := by
      rw [← Finset.mul_sum, mul_comm]
      exact ((lt_div_iff₀ hL).mp (herror i)).le
