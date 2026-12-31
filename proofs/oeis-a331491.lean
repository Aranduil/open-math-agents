import OMAStatements.S_oeis_a331491

open Matrix
open scoped Matrix

private abbrev Ix (n : ℕ) := Fin n ⊕ Fin n
private def pidx (n : ℕ) : Ix n ≃ Fin (2 * n) where
  toFun := Sum.elim (fun i => ⟨2 * i.val, by omega⟩) (fun i => ⟨2 * i.val + 1, by omega⟩)
  invFun j := if j.val % 2 = 0 then Sum.inl ⟨j.val / 2, by omega⟩ else Sum.inr ⟨j.val / 2, by omega⟩
  left_inv i := by rcases i with i | i; simp; simp; apply Fin.ext; dsimp; omega
  right_inv j := by dsimp only; split <;> apply Fin.ext <;> dsimp <;> omega

private def ht {n : ℕ} : Ix n → ℤ := Sum.elim (fun i => i.val) (fun i => i.val)
private def up (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i j => if i ≤ j then 1 else 0
private def frm (n : ℕ) : Matrix (Ix n) (Ix n) ℤ := fromBlocks 0 (up n) (-(up n)ᵀ) 0

theorem OMA.solution : type_of% @OMA.S_oeis_a331491.main := by
  refine ⟨Matrix.det_isEmpty, fun n hn => ?_⟩
  rcases n with _ | m; · omega
  let B := frm (m + 1)
  let v := @ht (m + 1)
  let w : Ix (m + 1) → ℤ := Pi.single (.inr (Fin.last m)) 1 - Pi.single (.inl 0) 1
  let u : Ix (m + 1) → ℤ := fun _ => 1
  let P := (1 : Matrix (Ix (m + 1)) (Ix (m + 1)) ℤ) + vecMulVec w v
  have dB : B.det = 1 := by
    let I : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := 1
    have hU : (up (m + 1)).det = 1 := by
      rw [Matrix.det_of_isUpperTriangular (by intro i j hij; simp [up]; exact hij)]; simp [up]
    let E := fromBlocks I I 0 I; let F := fromBlocks I 0 (-I) I; let D := fromBlocks (up (m + 1)) 0 0 I
    have fac : B = D * (E * F * E) * Dᵀ := by simp [B, frm, D, E, F, I, fromBlocks_transpose, fromBlocks_multiply]
    rw [fac, det_mul, det_mul, det_mul, det_mul, det_transpose]; simp [D, E, F, I, hU]
  have ent (i j : Ix (m + 1)) : OMA.S_oeis_a331491.toeplitz _ (pidx (m + 1) i) (pidx (m + 1) j) = B i j + ht j - ht i := by
    let t (x y : ℕ) : ℤ := if x < y then (((y - x + 1) / 2 : ℕ) : ℤ) else -(((x - y + 1) / 2 : ℕ) : ℤ)
    rcases i with i | i <;> rcases j with j | j
    · change t (2 * i.val) (2 * j.val) = 0 + (j.val : ℤ) - i.val; unfold t; split_ifs <;> omega
    · change t (2 * i.val) (2 * j.val + 1) = (if i.val ≤ j.val then 1 else 0) + (j.val : ℤ) - i.val; unfold t; split_ifs <;> omega
    · change t (2 * i.val + 1) (2 * j.val) = -(if j.val ≤ i.val then 1 else 0) + (j.val : ℤ) - i.val; unfold t; split_ifs <;> omega
    · change t (2 * i.val + 1) (2 * j.val + 1) = 0 + (j.val : ℤ) - i.val; unfold t; split_ifs <;> omega
  have bw : B *ᵥ w = u := by
    rw [show w = _ from rfl, mulVec_sub, mulVec_single_one, mulVec_single_one]
    funext i; cases i <;> simp [B, frm, Matrix.col, up, u, Fin.le_last]
  have skew : Bᵀ = -B := by ext i j; cases i <;> cases j <;> simp [B, frm, transpose_apply]
  have wb : w ᵥ* B = -u := by rw [← mulVec_transpose, skew, neg_mulVec, bw]
  have wu : w ⬝ᵥ u = 0 := by simp [w, sub_dotProduct, single_dotProduct, u]
  have detP : P.det = ((m + 1 : ℕ) : ℤ) := by
    rw [show P = 1 + _ from rfl, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]
    simp [v, ht, w, dotProduct_sub, dotProduct_single, add_comm]
  have cong : (OMA.S_oeis_a331491.toeplitz _).submatrix (pidx (m + 1)) (pidx (m + 1)) = Pᵀ * (B * P) := by
    dsimp only [P]
    conv_rhs => rw [transpose_add, transpose_one, transpose_vecMulVec, mul_add, mul_one, mul_vecMulVec, bw,
      add_mul, one_mul, mul_add, vecMulVec_mul, wb, vecMulVec_mul_vecMulVec, wu]
    ext i j; rw [submatrix_apply, ent]; simp [B, u, v, vecMulVec_apply]; ring
  rw [← det_submatrix_equiv_self (pidx (m + 1)), cong, det_mul, det_mul, det_transpose, detP, dB]; ring
