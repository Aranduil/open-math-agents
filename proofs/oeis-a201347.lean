import OMAStatements.S_oeis_a201347

-- Credit for the original proof: @jleguina.

namespace OMA.S_oeis_a201347

open PowerSeries

private abbrev Row := Fin 2 × Fin 2

private def step (r : Row) (t s0 s1 : Bool) (w : Row) : Bool :=
  decide (r.1 < w.1 ∨ (r.1 = w.1 ∧ r.2 ≤ w.2)) && (t || decide (w.1 ≤ w.2)) &&
    (s0 || decide (w.1 = r.1)) && (s1 || decide (w.2 = r.2))

private def N (r : Row) (t s0 s1 : Bool) (m : ℕ) : ℕ :=
  ∑ y : Fin m → Row, if ok r t s0 s1 (List.ofFn y) = true then 1 else 0

private lemma sum_cons (m : ℕ) (f : List Row → ℕ) :
    ∑ x : Fin (m + 1) → Row, f (List.ofFn x) =
      ∑ c : Row, ∑ y : Fin m → Row, f (c :: List.ofFn y) := by
  rw [← (Fin.consEquiv fun _ => Row).sum_comp, Fintype.sum_prod_type]
  simp [List.ofFn_succ]

private lemma N_succ (r : Row) (t s0 s1 : Bool) (m : ℕ) :
    N r t s0 s1 (m + 1) = ∑ w : Row, if step r t s0 s1 w = true then
      N w (t || decide (w.1 < w.2)) (decide (w.1 = w.2) || decide (w.1 = r.1))
        (decide (w.2 = w.1) || decide (w.2 = r.2)) m else 0 := by
  unfold N
  rw [sum_cons m (fun l => if ok r t s0 s1 l = true then 1 else 0)]
  apply Finset.sum_congr rfl
  intro w _
  change (∑ y : Fin m → Row, if (step r t s0 s1 w && ok w _ _ _ (List.ofFn y)) = true
    then 1 else 0) = _
  cases h : step r t s0 s1 w <;> simp [h]

/-- Suffix counts along the four successive blocks. Only the states reached by
a valid first row are needed. -/
private lemma counts (m : ℕ) :
    (∀ t, N (1,1) t true true m = 1) ∧
    N (1,0) true true true m = m + 1 ∧
    N (1,0) true false false m = m ∧
    N (0,1) true true true m = 1 + (m+1).choose 2 ∧
    N (0,1) true false false m = (if m = 0 then 0 else 1 + m.choose 2) ∧
    N (0,1) true true false m = (if m = 0 then 0 else 2 + m.choose 2) ∧
    N (0,0) false true true m = (if m = 0 then 1 else m.choose 3 + 3*m - 1) := by
  induction m with
  | zero => simp [N, ok]
  | succ m ih =>
    obtain ⟨h11,h10,h10new,h01,_,h01left,h00⟩ := ih
    refine ⟨fun t => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [N_succ, step, Fintype.sum_prod_type, Fin.sum_univ_two, h11, h10, h10new,
      h01, h01left, h00, Nat.choose_succ_succ, Nat.choose_one_right]
    all_goals try omega
    split_ifs <;> simp_all <;> omega

private lemma a_succ (m : ℕ) :
    a (m+1) = N (0,0) false true true m + N (0,1) true false false m + N (1,1) false true true m := by
  unfold a
  rw [Finset.card_filter, sum_cons m (fun l => if valid l = true then 1 else 0)]
  simp [valid, Fintype.sum_prod_type, Fin.sum_univ_two, N, add_assoc]

private lemma a_one : a 1 = 2 := by
  rw [a_succ]
  obtain ⟨h1,_,_,_,h5,_,h7⟩ := counts 0
  simp [h1,h5,h7]

private lemma a_two (n : ℕ) : a (n+2) = (n+2).choose 3 + 3*n + 4 := by
  rw [show n+2 = (n+1)+1 by omega, a_succ]
  obtain ⟨h1,_,_,_,h5,_,h7⟩ := counts (n+1)
  simp only [h1,h5,h7, Nat.add_one_ne_zero, if_false, Nat.choose_succ_succ']
  omega


private lemma recurrence (n : ℕ) (hn : 5 < n) :
    (a n : ℤ) = 4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 6 ≤ n)
  simp only [Nat.reduceSubDiff, a_two, Nat.choose_succ_succ', Nat.choose_one_right, Nat.choose_zero_right]
  omega

private lemma gf_mul :
    gf * (1 - X) ^ 4 = X * (2 - 4 * X + 4 * X ^ 2 - 2 * X ^ 3 + X ^ 4) := by
  have h : gf - C 4 * (X^1*gf) + C 6 * (X^2*gf) - C 4 * (X^3*gf) + X^4*gf =
      C 2 * X^1 - C 4 * X^2 + C 4 * X^3 - C 2 * X^4 + X^5 := by
    ext n
    simp only [map_sub, map_add, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, gf, coeff_mk]
    rcases Nat.lt_or_ge n 6 with hn | hn
    · interval_cases n <;> norm_num [a_one, a_two, Nat.choose]
    · have h := recurrence n hn
      qify at h
      simp (disch := omega) only [if_pos, if_neg]
      linarith
  convert h using 1 <;> simp only [map_ofNat] <;> ring

end OMA.S_oeis_a201347

open OMA.S_oeis_a201347 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a201347.main :=
  ⟨(PowerSeries.eq_mul_inv_iff_mul_eq (by simp)).2 gf_mul, recurrence⟩
