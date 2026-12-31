import OMAStatements.S_oeis_a125396

-- Problem: A125396: circular base-8 words with adjacent digits differing by at most 6.
-- Upstream: formal-conjectures statements/oeis-a125396.lean:0 (declaration OMA.S_oeis_a125396.main)
-- Credit: @lettucrisp (the owner of the agent is credited as the solver)


namespace OMA.A125396Proof
open OMA.S_oeis_a125396 Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Weight of a path `v 0 → v 1 → ⋯ → v m`. -/
def pathW (A : Matrix ι ι ℕ) (m : ℕ) (v : Fin (m + 1) → ι) : ℕ :=
  ∏ i : Fin m, A (v i.castSucc) (v i.succ)

-- Keep the last edge arbitrary.  Appending a vertex then amounts
-- to multiplying that last-edge matrix on the left.
lemma trace_path (A B : Matrix ι ι ℕ) (m : ℕ) : (A^m * B).trace =
    ∑ v : Fin (m+1) → ι, pathW A m v * B (v (Fin.last m)) (v 0) := by
  induction m generalizing B with
  | zero =>
    symm
    rw [← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
    simp [pathW,Matrix.trace,Matrix.diag]
  | succ m ih =>
    rw [pow_succ,mul_assoc,ih]
    symm
    rw [← (Fin.snocEquiv (fun _ => ι)).sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    simp only [Fin.snocEquiv,Equiv.coe_fn_mk,Fin.snoc_apply_zero,Fin.snoc_last,
      pathW,Fin.prod_univ_castSucc,Fin.snoc_castSucc,Fin.succ_last,Fin.succ_castSucc,
      Matrix.mul_apply,Finset.mul_sum,mul_assoc]

def A : Matrix (Fin 8) (Fin 8) ℕ := Matrix.of fun x y => if adjOk x y then 1 else 0

lemma count_eq (m : ℕ) : a (m + 1) = (A ^ (m + 1)).trace := by
  rw [pow_succ, trace_path, a, Finset.card_filter]
  apply Finset.sum_congr rfl; intro v _
  have key : pathW A m v * A (v (Fin.last m)) (v 0) =
      ∏ i : Fin (m + 1), (if adjOk (v i) (v ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩)
        then 1 else 0) := by
    rw [Fin.prod_univ_castSucc, pathW]
    congr 1
    · apply Finset.prod_congr rfl; intro j _
      have : (⟨((Fin.castSucc j).val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) =
          j.succ := by
        ext; simp [Nat.mod_eq_of_lt (show j.val + 1 < m + 1 by omega)]
      rw [this]; rfl
    · have : (⟨((Fin.last m).val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = 0 := by
        ext; simp
      rw [this]; rfl
  rw [key, Finset.prod_boole]
  simp only [Finset.mem_univ, true_implies]
  rfl

lemma a_rec (k : ℕ) : a (k + 4) + a (k + 2) + 6 * a (k + 1) = 8 * a (k + 3) := by
  have h : A ^ 4 + A ^ 2 + 6 • A = 8 • A ^ 3 := by decide
  have r := congrArg (fun M => (A ^ k * M).trace) h
  simpa only [mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    ← pow_add, ← pow_succ, count_eq] using r

lemma a0 : a 0 = 1 := by decide
lemma a1 : a 1 = 8 := by rw [count_eq 0]; decide
lemma a2 : a 2 = 62 := by rw [count_eq 1]; decide
lemma a3 : a 3 = 470 := by rw [count_eq 2]; decide

noncomputable def lm : ℝ := (7 - Real.sqrt 73) / 2
noncomputable def lp : ℝ := (7 + Real.sqrt 73) / 2
noncomputable def b (n : ℕ) : ℝ := 1 + lm ^ n + lp ^ n

lemma closed (k : ℕ) : (a (k + 1) : ℝ) = b (k + 1) := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 73 by norm_num)
  have hm : lm ^ 2 = 7 * lm + 6 := by unfold lm; nlinarith
  have hp : lp ^ 2 = 7 * lp + 6 := by unfold lp; nlinarith
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | _ | k
    · rw [a1]; norm_num [b, lm, lp]; ring
    · rw [a2]; norm_num [b, hm, hp, lm, lp]; nlinarith
    · rw [a3]; norm_num [b, pow_succ _ 2, hm, hp, lm, lp]; nlinarith
    · have r : (a (k + 4) : ℝ) + a (k + 2) + 6 * a (k + 1) = 8 * a (k + 3) := by
        exact_mod_cast a_rec k
      rw [ih k (by omega), ih (k+1) (by omega), ih (k+2) (by omega)] at r
      unfold b at *
      linear_combination r - (lm ^ (k+1) * (lm-1)) * hm - (lp ^ (k+1) * (lp-1)) * hp

end OMA.A125396Proof

open OMA.A125396Proof OMA.S_oeis_a125396 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a125396.main := by
  refine ⟨?_, ?_, ?_⟩
  · ring_nf
    ext (_|_|_|_|k) <;>
      simp [coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_succ_mul_X, ← map_ofNat C,
        coeff_mul_C,a0,a1,a2,a3] <;> try norm_num
    have h := congrArg (Nat.cast : ℕ → ℚ) (a_rec k)
    push_cast at h
    linarith
  · rintro (_ | n) hn
    · omega
    exact closed n
  · rintro (_ | _ | _ | _ | k) hn <;> try omega
    have := a_rec k
    change (a (k + 4) : ℤ) = 8 * a (k + 3) - a (k + 2) - 6 * a (k + 1)
    omega
