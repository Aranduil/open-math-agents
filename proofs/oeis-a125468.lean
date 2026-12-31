import OMAStatements.S_oeis_a125468

open OMA.S_oeis_a125468 Finset PowerSeries

private abbrev Word (n : ℕ) := Fin n → Fin 11
private abbrev prependDigit {n : ℕ} := @Fin.cons n (fun _ => Fin 11)
private abbrev appendDigit {n : ℕ} := @Fin.snoc n (fun _ => Fin 11)

private def A : Matrix (Fin 11) (Fin 11) ℤ := fun x y => if adjOk x y then 1 else 0

private theorem splitHead (n : ℕ) (f : Word (n+1) → ℤ) :
    ∑ w, f w = ∑ x, ∑ w : Word n, f (prependDigit x w) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin 11)).sum_comp, Fintype.sum_prod_type]
  rfl

-- Offset the two endpoints by one place. This gives all edges without a wraparound index.
private theorem paths (n : ℕ) (x y : Fin 11) :
    (∑ w : Word n, if ∀ i, adjOk (prependDigit x w i) (appendDigit w y i) then (1 : ℤ) else 0) =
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
    by_cases h : adjOk x z <;>
      simp only [hs, Fin.forall_fin_succ, prependDigit, Fin.cons_zero, Fin.cons_succ, A, h] <;> simp

private theorem traceCount (n : ℕ) : (a (n+1) : ℤ) = Matrix.trace (A ^ (n+1)) := by
  simp only [a, natCast_card_filter, splitHead, Matrix.trace, Matrix.diag_apply, isValid]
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

private theorem recurrence (m : ℕ) : (a (m + 4) : ℤ) = 11 * a (m + 3) - a (m + 2) - 9 * a (m + 1) := by
  have relation : A ^ 4 = (11 : ℤ) • A ^ 3 - A ^ 2 - (9 : ℤ) • A ^ 1 := by
    ext x y
    fin_cases x <;> fin_cases y <;> decide +kernel
  have h := congrArg (fun M => Matrix.trace (A ^ m * M)) relation
  simpa only [mul_sub, mul_smul_comm, ← pow_add,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, ← traceCount] using h

theorem OMA.solution : type_of% @OMA.S_oeis_a125468.main := by
  have init : a 0 = 1 ∧ a 1 = 11 ∧ a 2 = 119 ∧ a 3 = 1271 := by
    decide +kernel
  have q (m : ℕ) : (a (m + 4) : ℚ) = 11 * a (m + 3) - a (m + 2) - 9 * a (m + 1) := by exact_mod_cast recurrence m
  refine ⟨?_, ?_, ?_⟩
  · ext (_ | _ | _ | _ | k) <;>
      simp [pow_succ, mul_sub,  ← mul_assoc, coeff_succ_mul_X, coeff_mul_C,
        coeff_X, coeff_one, ← map_ofNat (C : ℚ →+* _), init, q] <;> ring
  · intro n hn
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 34)
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h : 4 ≤ n
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        have hr : (a (m + 4) : ℝ) = 11 * a (m + 3) - a (m + 2) - 9 * a (m + 1) := by
          exact_mod_cast recurrence m
        rw [hr, ih (m + 3) (by omega) (by omega), ih (m + 2) (by omega) (by omega),
          ih (m + 1) (by omega) (by omega)]
        simp only [pow_add]
        linear_combination
          ((5 - Real.sqrt 34)^m * (5 - Real.sqrt 34) * (Real.sqrt 34 - 4)
           - (5 + Real.sqrt 34)^m * (5 + Real.sqrt 34) * (4 + Real.sqrt 34)) * hs
      · interval_cases n <;> norm_num [init] <;> nlinarith only [hs]
  · rintro (_ | _ | _ | _ | m) hn
    any_goals omega
    exact recurrence m
