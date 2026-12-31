import OMAStatements.S_mo_514650

-- Credit: @yhay81 (original formalization and proof).
-- Source: https://lefttosolve.com/r/109192#proofs/mo-514650.lean
-- Source: https://mathoverflow.net/questions/514650
-- Use one numerator identity for each adjacent pair throughout the braid calculation.
-- Both products are cleared against the same three variable differences.
variable {n : ℕ} {i j k l : Fin n}

open MvPolynomial OMA.S_mo_514650

private lemma X_sub_X_ne_zero (hij : i ≠ j) :
    (X i - X j : Poly n) ≠ 0 :=
  sub_ne_zero.2 (X_injective.ne hij)

@[simp] private lemma swapPoly_invol (i j : Fin n) (f : Poly n) :
    swapPoly i j (swapPoly i j f) = f := by
  simp [swapPoly, ← Equiv.Perm.coe_mul]

@[simp] private lemma swapPoly_X (i j k : Fin n) :
    swapPoly i j (X k) = X (Equiv.swap i j k) :=
  rename_X _ _

private lemma mul_isobOp (i j : Fin n) (f : Poly n) :
    (X i - X j) * isobOp i j f =
      (1 + C Polynomial.X * X j) * f - (1 + C Polynomial.X * X i) * swapPoly i j f := by
  unfold isobOp divDiff
  generalize_proofs h
  rw [Classical.choose_spec h]
  simp

private lemma isobOp_symm (hij : i ≠ j) (f : Poly n) :
    swapPoly i j (isobOp i j f) = isobOp i j f := by
  apply mul_left_cancel₀ (X_sub_X_ne_zero hij)
  have h := congrArg (swapPoly i j) (mul_isobOp i j f)
  simp at h
  linear_combination -h - mul_isobOp i j f

private lemma isobOp_quad (hij : i ≠ j) (f : Poly n) :
    isobOp i j (isobOp i j f) = -(C Polynomial.X) * isobOp i j f := by
  apply mul_left_cancel₀ (X_sub_X_ne_zero hij)
  rw [mul_isobOp, isobOp_symm hij f]
  ring

private lemma swapPoly_comm
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (f : Poly n) :
    swapPoly i j (swapPoly k l f) = swapPoly k l (swapPoly i j f) := by
  simp only [swapPoly, rename_rename]
  congr 2
  funext x
  simp only [Function.comp_apply]
  grind

private lemma isobOp_comm
    (hij : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (f : Poly n) :
    isobOp i j (isobOp k l f) = isobOp k l (isobOp i j f) := by
  apply mul_left_cancel₀ (mul_ne_zero (X_sub_X_ne_zero hij) (X_sub_X_ne_zero hkl))
  have e3 := congrArg (swapPoly i j) (mul_isobOp k l f)
  have e6 := congrArg (swapPoly k l) (mul_isobOp i j f)
  simp [Equiv.swap_apply_of_ne_of_ne, hik, hil, hjk, hjl, hik.symm, hil.symm, hjk.symm, hjl.symm,
    swapPoly_comm hik hil hjk hjl] at e3 e6
  linear_combination (X k - X l) * mul_isobOp i j (isobOp k l f)
    + (1 + C Polynomial.X * X j) * mul_isobOp k l f - (1 + C Polynomial.X * X i) * e3
    - (X i - X j) * mul_isobOp k l (isobOp i j f)
    - (1 + C Polynomial.X * X l) * mul_isobOp i j f + (1 + C Polynomial.X * X k) * e6

private lemma swap_braid
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (f : Poly n) :
    swapPoly i j (swapPoly j k (swapPoly i j f)) =
      swapPoly j k (swapPoly i j (swapPoly j k f)) := by
  simp only [swapPoly, rename_rename]
  congr 2
  funext x
  simp only [Function.comp_apply]
  grind

private lemma isobOp_braid
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (f : Poly n) :
    isobOp i j (isobOp j k (isobOp i j f)) = isobOp j k (isobOp i j (isobOp j k f)) := by
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (X_sub_X_ne_zero hij) (X_sub_X_ne_zero hik))
    (X_sub_X_ne_zero hjk))
  have E := mul_isobOp i j
  have F := mul_isobOp j k
  have tE1 := congrArg (swapPoly j k) (E f)
  have stE1 := congrArg (swapPoly i j) tE1
  have sE2 := congrArg (swapPoly i j) (F (isobOp i j f))
  have sF1 := congrArg (swapPoly i j) (F f)
  have tsF1 := congrArg (swapPoly j k) sF1
  have tF2 := congrArg (swapPoly j k) (E (isobOp j k f))
  simp [Equiv.swap_apply_of_ne_of_ne, hij, hik, hik.symm, hjk.symm,
    isobOp_symm hij, isobOp_symm hjk, swap_braid hij hjk hik] at tE1 stE1 sE2 sF1 tsF1 tF2
  generalize (C Polynomial.X : Poly n) = β at *
  let P := isobOp i j
  let Q := isobOp j k
  linear_combination (X i - X k) * (X j - X k) * E (Q (P f))
    + (X i - X k) * (1 + β * X j) * F (P f)
    - (X j - X k) * (1 + β * X i) * sE2 + (1 + β * X k) ^ 2 * E f
    - (1 + β * X j) ^ 2 * tE1 + (1 + β * X i) ^ 2 * stE1
    - (X i - X j) * (X i - X k) * F (P (Q f))
    - (X i - X k) * (1 + β * X k) * E (Q f)
    + (X i - X j) * (1 + β * X j) * tF2 - (1 + β * X j) * (1 + β * X k) * F f
    + (1 + β * X i) * (1 + β * X k) * sF1 - (1 + β * X i) * (1 + β * X j) * tsF1

theorem OMA.solution : type_of% @OMA.S_mo_514650.main := by
  refine fun n => ⟨fun i hi f => isobOp_quad ?_ f,
    fun i j hi hj hij f => isobOp_comm ?_ ?_ ?_ ?_ ?_ ?_ f,
    fun i hi f => isobOp_braid ?_ ?_ ?_ f⟩ <;> simp <;> omega
