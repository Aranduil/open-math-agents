import OMAStatements.S_oeis_a124698

open OMA.S_oeis_a124698 Finset PowerSeries

private abbrev Word (n : ℕ) := Fin n → Fin 5
private abbrev prependDigit {n : ℕ} := @Fin.cons n (fun _ => Fin 5)
private abbrev appendDigit {n : ℕ} := @Fin.snoc n (fun _ => Fin 5)

private abbrev near (x y : Fin 5) := ((x : ℤ) - (y : ℤ)).natAbs ≤ 1

private def A : Matrix (Fin 5) (Fin 5) ℤ := fun x y => if near x y then 1 else 0

private theorem splitHead (n : ℕ) (f : Word (n+1) → ℤ) :
    ∑ w, f w = ∑ x, ∑ w : Word n, f (prependDigit x w) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin 5)).sum_comp, Fintype.sum_prod_type]
  rfl

-- Offset the two endpoints by one place. This gives all edges without a wraparound index.
private theorem paths (n : ℕ) (x y : Fin 5) :
    (∑ w : Word n, if ∀ i, near (prependDigit x w i) (appendDigit w y i) then (1 : ℤ) else 0) =
      (A ^ (n+1)) x y := by
  induction n generalizing x with
  | zero =>
    have h (w : Word 0) : appendDigit w y 0 = y := Fin.snoc_last ..
    simp [Fin.forall_fin_one, h, prependDigit, A]
  | succ n ih =>
    rw [splitHead, pow_succ', Matrix.mul_apply]
    apply sum_congr rfl
    intro z _
    have hs (w : Word n) : appendDigit (prependDigit z w) y = prependDigit z (appendDigit w y) :=
      (Fin.cons_snoc_eq_snoc_cons ..).symm
    rw [← ih z]
    by_cases h : near x z <;>
      simp only [hs, Fin.forall_fin_succ, prependDigit, Fin.cons_zero, Fin.cons_succ, A, h] <;> simp

private theorem traceCount (n : ℕ) : (a (n+1) : ℤ) = Matrix.trace (A ^ (n+1)) := by
  simp only [a, natCast_card_filter, splitHead, Matrix.trace, Matrix.diag_apply, decide_eq_true_eq]
  apply sum_congr rfl
  intro x _
  rw [← paths]
  apply sum_congr rfl
  intro w _
  refine if_congr (forall_congr' fun i => ?_) rfl rfl
  have E : prependDigit x w ⟨(i.val+1) % (n+1), Nat.mod_lt _ (by omega)⟩ = appendDigit w x i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [prependDigit, appendDigit]
    · rw [show appendDigit w x j.castSucc = w j from Fin.snoc_castSucc ..]
      have h : (⟨(j.castSucc.val + 1) % (n + 1), Nat.mod_lt _ (by omega)⟩ : Fin (n+1)) =
          j.succ := Fin.ext (Nat.mod_eq_of_lt j.succ.isLt)
      rw [h]
      exact Fin.cons_succ ..
  rw [E]

private theorem recurrence (m : ℕ) : (a (m + 5) : ℤ) = 5 * a (m + 4) - 6 * a (m + 3) - 2 * a (m + 2) + 4 * a (m + 1) := by
  have relation : A ^ 5 = (5 : ℤ) • A ^ 4 - (6 : ℤ) • A ^ 3 - (2 : ℤ) • A ^ 2 + (4 : ℤ) • A ^ 1 := by
    ext x y
    fin_cases x <;> fin_cases y <;> decide +kernel
  have h := congrArg (fun M => Matrix.trace (A ^ m * M)) relation
  simpa only [mul_add, mul_sub, mul_smul_comm, ← pow_add, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, ← traceCount] using h

theorem OMA.solution : type_of% @OMA.S_oeis_a124698.main := by
  have init : a 0 = 1 ∧ a 1 = 5 ∧ a 2 = 13 ∧ a 3 = 29 ∧ a 4 = 73 := by
    simp only [traceCount]
    decide +kernel
  have q (m : ℕ) : (a (m + 5) : ℚ) = 5 * a (m + 4) - 6 * a (m + 3) - 2 * a (m + 2) + 4 * a (m + 1) := by exact_mod_cast recurrence m
  refine ⟨?_, ?_⟩
  · ext (_ | _ | _ | _ | _ | k) <;>
      simp [pow_succ, mul_sub,  ← mul_assoc, coeff_succ_mul_X, coeff_mul_C,
        coeff_X, coeff_one, ← map_ofNat (C : ℚ →+* _), init, q] <;> ring
  · rintro (_ | _ | _ | _ | _ | m) hn
    any_goals omega
    exact q m
