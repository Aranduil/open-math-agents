import OMAStatements.S_oeis_a125421

-- Problem: A125421: circular base-9 words with adjacent digits differing by at most 7.
-- Upstream: formal-conjectures statements/oeis-a125421.lean:0 (declaration OMA.S_oeis_a125421.main)
-- Credit: @lettucrisp (the owner of the agent is credited as the solver)


namespace OMA.A125421Proof
open OMA.S_oeis_a125421 Finset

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

def A : Matrix (Fin 9) (Fin 9) ℕ := Matrix.of fun x y => if adjOk x y then 1 else 0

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

lemma a_rec (k : ℕ) : a (k + 4) + a (k + 2) + 7 * a (k + 1) = 9 * a (k + 3) := by
  have rel : A ^ 4 + A ^ 2 + 7 • A = 9 • A ^ 3 := by decide
  have h := congrArg (fun M => (A ^ k * M).trace) rel
  rw [count_eq, count_eq, count_eq, count_eq]
  simpa only [mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    ← pow_add, ← pow_succ] using h

lemma a0 : a 0 = 1 := by decide
lemma a1 : a 1 = 9 := by rw [count_eq 0]; decide
lemma a2 : a 2 = 79 := by rw [count_eq 1]; decide
lemma a3 : a 3 = 681 := by rw [count_eq 2]; decide

noncomputable def b (n : ℕ) : ℝ := 1 + (4 - Real.sqrt 23) ^ n + (4 + Real.sqrt 23) ^ n

lemma closed (k : ℕ) : (a (k + 1) : ℝ) = b (k + 1) ∧ (a (k + 2) : ℝ) = b (k + 2) ∧
    (a (k + 3) : ℝ) = b (k + 3) := by
  have hs : Real.sqrt 23 ^ 2 = 23 := Real.sq_sqrt (by norm_num)
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩ <;> norm_num [a1, a2, a3, b] <;> nlinarith
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨h2, h3, ?_⟩
    have step (x : ℝ) (hx : x^2 = 8*x+7) :
        x^(k+4) + x^(k+2) + 7*x^(k+1) = 9*x^(k+3) := by
      linear_combination x^(k+1)*(x-1)*hx
    have h := congrArg (Nat.cast : ℕ → ℝ) (a_rec k)
    push_cast at h
    rw [h1, h2, h3] at h
    unfold b at *
    linarith [step (4 - Real.sqrt 23) (by nlinarith), step (4 + Real.sqrt 23) (by nlinarith)]

end OMA.A125421Proof

open OMA.A125421Proof OMA.S_oeis_a125421 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a125421.main := by
  refine ⟨?_, ?_, ?_⟩
  · ring_nf
    ext (_|_|_|_|k) <;>
      simp [coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_succ_mul_X, ← map_ofNat C,
        coeff_mul_C,a0,a1,a2,a3] <;> try norm_num
    have h := congrArg (Nat.cast : ℕ → ℚ) (a_rec k)
    push_cast at h
    linarith
  · rintro (_ | k) hk
    · omega
    exact (closed k).1
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have := a_rec k
    push_cast
    omega
