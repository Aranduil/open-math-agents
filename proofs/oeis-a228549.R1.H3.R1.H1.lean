import OMAReductions.R_oeis_a228549_R1_H3_R1
import Mathlib

-- Credit: @Zihanbubu for the adjugate proof of H1 in the parent reduction.
-- Use column replacement instead, over any commutative ring.
open Matrix Finset OMA.S_oeis_a228549

private lemma principalMinor {R : Type} [CommRing R] {k : ℕ}
    (A : Matrix (Fin (k+1)) (Fin (k+1)) R) (x : Fin (k+1) → R) (j : Fin (k+1))
    (h : A *ᵥ x = Pi.single j 1) :
    A.det * x j = (A.submatrix j.succAbove j.succAbove).det := by
  have e := det_updateCol_sum A j x
  have col : (fun r => ∑ i, x i • A r i) = Pi.single j 1 := by
    rw [← h]
    funext r
    simp only [smul_eq_mul, mulVec, dotProduct, mul_comm]
  rw [col, smul_eq_mul, mul_comm (x j)] at e
  rw [← e, det_succ_column _ j, sum_eq_single j]
  · rw [updateCol_self, Pi.single_eq_same, pow_add, ← mul_pow]
    simp only [neg_one_mul, neg_neg, one_pow, one_mul]
    congr 1
    ext r c
    simp [Fin.succAbove_ne]
  · intro i _ hij
    simp [updateCol_self, Pi.single_eq_of_ne hij]
  · simp

theorem OMA.solution : OMA.R_oeis_a228549_R1_H3_R1.H1 := by
  intro k x hx
  let A (n : ℕ) := Matrix.of fun i j : Fin n =>
    if Squarefree (i.val + j.val + 2) then (1 : ℝ) else 0
  have castA (n : ℕ) : (a n : ℝ) = (A n).det := by
    unfold a
    rw [Int.cast_det]
    congr 1
    ext i j
    simp [A]
  rw [castA, castA, principalMinor _ _ _ hx, Fin.succAbove_last]
  rfl

