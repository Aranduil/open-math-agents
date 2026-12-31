import OMAStatements.S_mo_147416

open Polynomial Matrix OMA.S_mo_147416

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cba4988e2d02ef84c53a0880f53a85db91f22d53/proofs/mo-147416.lean
namespace Spec147416

theorem charpoly_neg_eq {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℤ) :
    (-M).charpoly = (-1 : ℤ[X]) ^ Fintype.card n * (M.charpoly.comp (-X)) := by
  have hmap : (charmatrix M).map (Polynomial.compRingHom (-X)) = -charmatrix (-M) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [charmatrix_apply_eq]; ring
    · simp [charmatrix_apply_ne _ _ _ h]
  have h1 : M.charpoly.comp (-X) = (-1 : ℤ[X]) ^ Fintype.card n * (-M).charpoly := by
    have := RingHom.map_det (Polynomial.compRingHom (-X)) (charmatrix M)
    rw [RingHom.mapMatrix_apply, hmap, Matrix.det_neg] at this
    simpa [Matrix.charpoly] using this
  rw [h1, ← mul_assoc, ← mul_pow]
  simp

theorem charpoly_mul_neg {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℤ) :
    M.charpoly * (-M).charpoly = Polynomial.expand ℤ 2 (M * M).charpoly := by
  have h : charmatrix M * charmatrix (-M) =
      (charmatrix (M * M)).map (Polynomial.expand ℤ 2) := by
    have e1 : charmatrix (-M) = Matrix.scalar n (X : ℤ[X]) + (C : ℤ →+* ℤ[X]).mapMatrix M := by
      simp [charmatrix, map_neg, sub_neg_eq_add]
    have hc : Commute (Matrix.scalar n (X : ℤ[X])) ((C : ℤ →+* ℤ[X]).mapMatrix M) :=
      Matrix.scalar_commute _ (fun r => Commute.all _ _) _
    have e2 : charmatrix M * charmatrix (-M) =
        Matrix.scalar n (X * X : ℤ[X]) - (C : ℤ →+* ℤ[X]).mapMatrix (M * M) := by
      rw [e1, charmatrix, sub_mul, mul_add, mul_add, hc.eq, map_mul, map_mul]
      abel
    rw [e2]
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j
    · subst hij
      simp [charmatrix_apply_eq, Matrix.scalar_apply, pow_two]
      rw [← Matrix.map_mul]; simp
    · simp [charmatrix_apply_ne _ _ _ hij, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij]
      rw [← Matrix.map_mul]; simp
  unfold Matrix.charpoly
  rw [← Matrix.det_mul, h]
  have := RingHom.map_det (Polynomial.expand ℤ 2).toRingHom (charmatrix (M * M))
  simpa [RingHom.mapMatrix_apply] using this.symm

theorem trace_sq_eq {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] {A B : Matrix n n ℤ}
    (h : A.charpoly = B.charpoly) : (A * A).trace = (B * B).trace := by
  have hA := charpoly_mul_neg A
  have hB := charpoly_mul_neg B
  rw [charpoly_neg_eq A] at hA
  rw [charpoly_neg_eq B] at hB
  rw [h] at hA
  have h2 := Polynomial.expand_injective (by norm_num : 0 < 2) (hA.symm.trans hB)
  rw [Matrix.trace_eq_neg_charpoly_coeff, Matrix.trace_eq_neg_charpoly_coeff, h2]

def Pm : Matrix V V ℚ :=
  !![-3, 0, -2, -2, -2, -1; -3, -3, -1, -1, -1, -1; -3, -1, -1, -3, -3, -1;
    -3, -3, -3, -1, -1, -1; -1, 0, 0, 0, -2, -1; -1, -1, -1, -1, 1, -1]

def Qm : Matrix V V ℚ :=
  !![-3/4, -3/4, 1/2, 1/2, 1/4, 1/4; 1/2, 0, -1/4, -1/4, 0, 0; 0, 1/2, 0, -1/2, 0, 0;
    1/4, 1/4, -1/2, 0, 1/4, -1/4; 1/4, 1/4, -1/4, -1/4, -1/4, 1/4;
    1/4, 1/4, 0, 0, -3/4, -3/4]

theorem PQ : Pm * Qm = 1 := by decide +kernel
theorem QP : Qm * Pm = 1 := by decide +kernel
theorem conj : Pm * (original first).map (Int.castRingHom ℚ) * Qm =
    (original second).map (Int.castRingHom ℚ) := by decide +kernel

theorem orig_charpoly : (original first).charpoly = (original second).charpoly := by
  let U : (Matrix V V ℚ)ˣ := ⟨Pm, Qm, PQ, QP⟩
  have h := Matrix.charpoly_units_conj U ((original first).map (Int.castRingHom ℚ))
  have hinv : (Pm)⁻¹ = Qm := Matrix.inv_eq_right_inv PQ
  have hU : (U : Matrix V V ℚ) * (original first).map (Int.castRingHom ℚ) * (U : Matrix V V ℚ)⁻¹ =
      (original second).map (Int.castRingHom ℚ) := by
    change Pm * _ * Pm⁻¹ = _
    rw [hinv]; exact conj
  rw [hU, Matrix.charpoly_map, Matrix.charpoly_map] at h
  exact Polynomial.map_injective _ (Int.castRingHom ℚ).injective_int h.symm

/-- Two steps from a center suffice, allowing either step to stay put. -/
theorem connected_of_center (es : Edges) (c : V)
    (h : ∀ v : V, ∃ u : V, (u = c ∨ edge es c u = true) ∧ (v = u ∨ edge es u v = true)) :
    (graph es).Connected := by
  have reach {x y : V} (hxy : y = x ∨ edge es x y = true) : (graph es).Reachable x y := by
    rcases hxy with rfl | hxy
    · rfl
    · exact SimpleGraph.Adj.reachable hxy
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨c, fun v => ?_⟩
  obtain ⟨u, hcu, huv⟩ := h v
  exact (reach hcu).trans (reach huv)

theorem tr1 : (firstConstruction first * firstConstruction first).trace ≠
    (firstConstruction second * firstConstruction second).trace := by decide +kernel

theorem tr2 : (secondConstruction first * secondConstruction first).trace ≠
    (secondConstruction second * secondConstruction second).trace := by decide +kernel

end Spec147416

open Spec147416

theorem OMA.solution : type_of% @OMA.S_mo_147416.main :=
  ⟨connected_of_center first 0 (by decide), connected_of_center second 2 (by decide),
    by decide, orig_charpoly,
    fun h => tr1 (trace_sq_eq h), fun h => tr2 (trace_sq_eq h)⟩
