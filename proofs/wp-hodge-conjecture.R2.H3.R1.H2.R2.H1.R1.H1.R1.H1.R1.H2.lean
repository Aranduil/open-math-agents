import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @charlesbreeze
-- Credit: @drdedge (parent reduction), @William7743 (finite tests), @Hennyrick (statement)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/405050

namespace WeightedPivot
open Matrix Finset
variable {I J : Type} [Fintype I] [Fintype J]

private lemma splitSum {T : Type} [Fintype T] {n : ℕ}
    (f : (Fin (n+1) → T) → ℝ) :
    (∑ x, f x) = ∑ t : T, ∑ y : Fin n → T, f (Fin.cons t y) := by
  classical
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => T)).sum_comp f, Fintype.sum_prod_type]
  rfl

private noncomputable def res (V : I → J → ℂ) (i : I) (j : J) (x : I) (y : J) : ℂ :=
  V x y - (V x j / V i j) * V i y

omit [Fintype I] [Fintype J] in
private lemma pivot {n : ℕ} (V : I → J → ℂ) (i : I) (j : J)
    (x : Fin n → I) (y : Fin n → J) :
    ‖V i j‖ * ‖(Matrix.of fun r s => res V i j (x r) (y s)).det‖ ≤
      ‖(Matrix.of fun r s : Fin (n+1) => V ((Fin.cons i x : Fin (n+1) → I) r) ((Fin.cons j y : Fin (n+1) → J) s)).det‖ := by
  by_cases h : V i j = 0
  · rw [h, norm_zero, zero_mul]
    exact norm_nonneg _
  let A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
    Matrix.of fun r s => V ((Fin.cons i x : Fin (n+1) → I) r) ((Fin.cons j y : Fin (n+1) → J) s)
  let c : Fin (n+1) → ℂ := Fin.cons 0 fun r => -(V (x r) j / V i j)
  let B : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
    Matrix.of fun r s => A r s + c r * A 0 s
  have hb : B.det = A.det :=
    Matrix.det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [c]) (fun _ _ => rfl)
  have first (r : Fin n) : B r.succ 0 = 0 := by
    simp [B, A, c, div_mul_cancel₀ _ h]
  have rest : B.submatrix Fin.succ Fin.succ =
      Matrix.of fun r s => res V i j (x r) (y s) := by
    ext r s
    simp [B, A, c, res, sub_eq_add_neg]
  have val : B 0 0 = V i j := by simp [A, B, c]
  change _ ≤ ‖A.det‖
  rw [← hb, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [first, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
    Fin.val_zero, pow_zero, one_mul, val, Fin.succAbove_zero, rest, norm_mul, le_refl]

private noncomputable def mass (w : I → ℝ) (V : I → J → ℂ) (n : ℕ) : ℝ :=
  ∑ x : Fin n → I, (∏ r, w (x r)) *
    ∑ y : Fin n → J, ‖(Matrix.of fun r s => V (x r) (y s)).det‖

private lemma increase (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (V : I → J → ℂ) (n : ℕ) :
    (∑ i, w i * ∑ j, ‖V i j‖ * mass w (res V i j) n) ≤ mass w V (n+1) := by
  classical
  unfold mass
  rw [splitSum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := univ (α := J)) (t := univ (α := Fin n → I))]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Fin.prod_univ_succ, splitSum (T := J)]
  simp only [Fin.cons_zero, Fin.cons_succ]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun y _ => ?_
  have hp := mul_le_mul_of_nonneg_left (pivot V i j x y)
    (mul_nonneg (hw i) (Finset.prod_nonneg (s := Finset.univ) fun r _ => hw (x r)))
  exact le_trans (le_of_eq (by ring)) hp

end WeightedPivot
open WeightedPivot

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  intro I J _ _ N V w hw ε hε
  induction N generalizing V with
  | zero =>
    intro h
    simp at h
  | succ n ih =>
    intro h
    by_cases small : (∑ i, w i * ∑ j, ‖V i j‖) < ε
    · refine ⟨0, Nat.succ_pos _, fun _ _ => 0, fun _ _ => 0, ?_⟩
      simpa using small
    have pick : ∃ i j, mass w (res V i j) n < ε ^ n := by
      by_contra! hno
      apply not_le_of_gt h
      rw [pow_succ']
      calc
        _ ≤ (∑ i, w i * ∑ j, ‖V i j‖) * ε ^ n :=
          mul_le_mul_of_nonneg_right (le_of_not_gt small) (pow_nonneg hε.le _)
        _ ≤ ∑ i, w i * ∑ j, ‖V i j‖ * mass w (res V i j) n := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [mul_assoc, Finset.sum_mul]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hno i j) (norm_nonneg _)) (hw i)
        _ ≤ _ := increase w hw V n
    obtain ⟨i, j, hp⟩ := pick
    obtain ⟨t, ht, a, b, herr⟩ := ih (res V i j) hp
    refine ⟨t+1, Nat.succ_lt_succ ht, fun x => Fin.cons (V x j / V i j) (a x),
      Fin.cons (V i) b, ?_⟩
    simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ← sub_sub, res] using herr
