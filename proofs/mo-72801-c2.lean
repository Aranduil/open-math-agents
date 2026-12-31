import OMAStatements.S_mo_72801_c2

open OMA.S_mo_72801_c2 Polynomial
open scoped BigOperators

private theorem interp {F : Type*} [Field F] {k : ℕ} {x : Fin k → F}
    (hx : Function.Injective x) (y : Fin k → F) (P : F[X]) (hP : P.natDegree < k) :
    (lagrangeMat x y).mulVec (fun j => P.eval (x j)) = fun i => P.eval (y i) := by
  classical
  let B : Fin k → F[X] := fun j =>
    C ((∏ l ∈ Finset.univ.erase j, (x j - x l))⁻¹) *
      ∏ l ∈ Finset.univ.erase j, (X - C (x l))
  have hB (j : Fin k) (t : F) :
      (B j).eval t = (∏ l ∈ Finset.univ.erase j, (t - x l)) /
        (∏ l ∈ Finset.univ.erase j, (x j - x l)) := by
    simp [B, eval_prod, div_eq_mul_inv, mul_comm]
  have hnode (i j : Fin k) : (B j).eval (x i) = if i = j then 1 else 0 := by
    rw [hB]
    split_ifs with e
    · subst j
      apply div_self
      exact Finset.prod_ne_zero_iff.mpr fun l hl =>
        sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hl).1 (hx he).symm)
    · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨e, Finset.mem_univ i⟩) (sub_self _),
        zero_div]
  let Q : F[X] := ∑ j, B j * C (P.eval (x j))
  have hQ (i : Fin k) : Q.eval (x i) = P.eval (x i) := by
    simp [Q, eval_finset_sum, hnode]
  have hd : Q.natDegree < k := by
    apply lt_of_le_of_lt (natDegree_sum_le _ _)
    apply (Finset.sup_lt_iff (show (⊥ : ℕ) < k from Nat.zero_lt_of_lt hP)).mpr
    intro j _
    calc
      (B j * C (P.eval (x j))).natDegree ≤ (B j).natDegree :=
        natDegree_mul_C_le _ _
      _ ≤ k - 1 := by
        dsimp [B]
        apply (natDegree_C_mul_le _ _).trans
        apply (natDegree_prod_le _ _).trans
        simp [natDegree_X_sub_C, Finset.card_erase_of_mem]
      _ < k := by omega
  have eq : Q = P := by
    by_contra he
    have hn : Q - P ≠ 0 := sub_ne_zero.mpr he
    have hs : (Finset.univ.image x) ⊆ (Q - P).roots.toFinset := by
      intro t ht
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
      simpa [Multiset.mem_toFinset, mem_roots hn, IsRoot, hQ]
    have hc := Finset.card_le_card hs
    rw [Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin] at hc
    have hr := Multiset.toFinset_card_le (Q - P).roots
    have hn' := card_roots' (Q - P)
    have hh := natDegree_sub_le Q P
    omega
  ext i
  simp only [Matrix.mulVec, dotProduct, lagrangeMat, Matrix.of_apply]
  calc
    _ = Q.eval (y i) := by simp [Q, eval_finset_sum, hB]
    _ = P.eval (y i) := congrArg (eval (y i)) eq

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_72801_c2.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F _ k hk x y
    have hm : typoMat x y = Matrix.vecMulVec (typoU x y) (typoV x) := by
      ext i j
      simp [typoMat, typoU, typoV, Matrix.vecMulVec, div_eq_mul_inv]
    refine ⟨hm, ?_, ?_, ?_⟩
    · rw [hm]
      ext i
      simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec, Matrix.trace,
        Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
    · intro w hw
      rw [hm]
      ext i
      simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec, mul_assoc, ← Finset.mul_sum, hw]
    · rw [hm]
      rw [Matrix.charpoly_vecMulVec, Matrix.trace_vecMulVec, Fintype.card_fin,
        mul_sub, ← pow_succ, Nat.sub_add_cancel hk, Polynomial.smul_eq_C_mul, mul_comm (X ^ (k - 1))]
  · intro F _ k x y hx
    have hi := interp hx y
    have hv : lagrangeMat x y * Matrix.vandermonde x = Matrix.vandermonde y := by
      ext i j
      simpa [Matrix.mul_apply, Matrix.vandermonde, Matrix.mulVec, dotProduct] using
        congrFun (hi (X ^ j.val) (by simpa using j.isLt)) i
    refine ⟨hi, hv, ?_, ?_⟩
    · have h := congrArg Matrix.det hv
      rw [Matrix.det_mul] at h
      have hn := Matrix.det_vandermonde_ne_zero_iff.mpr hx
      rw [← Matrix.det_vandermonde, ← Matrix.det_vandermonde, eq_div_iff hn]
      exact h
    · by_cases hk : 0 < k
      · simpa using hi 1 (by simpa using hk)
      · funext i
        exact False.elim (hk (Nat.zero_lt_of_lt i.isLt))
  · intro F _ k x a b hx ha y w
    let z : Fin k → F := fun i => x i + b / (a - 1)
    have hz : Function.Injective z := fun i j h => hx (add_right_cancel h)
    have he (i : Fin k) : y i + b / (a - 1) = a * z i := by
      dsimp [y, z]
      field_simp [sub_ne_zero.mpr ha] <;> ring
    have hw (d : Fin k) : (lagrangeMat x y).mulVec (w d) = a ^ d.val • w d := by
      have hd : ((X + C (b / (a - 1))) ^ d.val : F[X]).natDegree < k := by
        simpa [natDegree_pow, natDegree_X_add_C] using d.isLt
      funext i
      simpa [w, z, he, mul_pow, Pi.smul_apply, smul_eq_mul] using
        congrFun (interp hx y _ hd) i
    let V := Matrix.vandermonde z
    let D := Matrix.diagonal (fun d : Fin k => a ^ d.val)
    have hV : IsUnit V.det := by
      apply isUnit_iff_ne_zero.mpr
      exact Matrix.det_vandermonde_ne_zero_iff.mpr hz
    have hmul : lagrangeMat x y * V = V * D := by
      ext i j
      dsimp only [D]
      rw [Matrix.mul_diagonal]
      simpa [V, w, z, Matrix.vandermonde, Matrix.mul_apply, Matrix.mulVec,
        dotProduct, mul_comm] using congrFun (hw j) i
    refine ⟨hw, ?_, ?_⟩
    · exact Matrix.linearIndependent_cols_of_det_ne_zero (isUnit_iff_ne_zero.mp hV)
    · have hconj : lagrangeMat x y = V * (D * V⁻¹) := by
        rw [← Matrix.mul_assoc, ← hmul, Matrix.mul_assoc,
          Matrix.mul_nonsing_inv _ hV, Matrix.mul_one]
      rw [hconj, Matrix.charpoly_mul_comm, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hV,
        Matrix.mul_one, Matrix.charpoly_diagonal]
  · intro F _ x₁ x₂ y₁ y₂ h hx
    have h₁ := sub_ne_zero.mpr h
    have h₂ := sub_ne_zero.mpr h.symm
    refine ⟨?_, ?_, ?_, ?_, sub_ne_zero.mpr hx⟩ <;>
      field_simp [h₁, h₂] <;> ring
