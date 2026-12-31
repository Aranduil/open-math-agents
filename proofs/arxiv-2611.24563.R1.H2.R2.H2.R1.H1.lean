import OMAReductions.R_arxiv_2611_24563_R1_H2_R2_H2_R1

-- Credit: @GusEllerm

/-
Proof of `arxiv-2611.24563.R1.H2.R2.H2.R1.H1`.
The recurrence telescopes to `(X + n + 1) * A n (X+1) = (X + 1) * ∑_{j ≤ n} A j`. With
`F(t) = ∑ t^k / (k + 1) = -log(1 - t) / t` this gives `A n m = [t^n] F^m`, hence the shift
convolution `A n (X+1) = ∑_{k ≤ n} A (n - k) / (k + 1)`. Then both `(n+1) * A (n+1)` and the
target difference are positive combinations `∑ (a_k X + b_k) A (n - k)`.
-/

namespace Arxiv261124563H1Proof

open Polynomial Finset

/-- Positivity of the coefficients of `∑ (a_k X + b_k) A (n - k)`. -/
private lemma key {A : ℕ → Polynomial ℚ} {n : ℕ} (h0 : A 0 = 1)
    (hA : ∀ j ≤ n, (∀ r, 0 ≤ (A j).coeff r) ∧ ∀ r, 0 < r → r ≤ j → 0 < (A j).coeff r)
    (a b : ℕ → ℚ) (ha : ∀ k, 0 < a k) (hb : ∀ k ≤ n, 0 ≤ b k) (r : ℕ) :
    let S := ∑ k ∈ range (n+1), (C (a k) * X + C (b k)) * A (n-k)
    0 ≤ S.coeff r ∧ (r ≤ n+1 → (r = 0 → 0 < b n) → 0 < S.coeff r) := by
  intro S
  have e : ∀ k s, ((C (a k) * X + C (b k)) * A (n-k)).coeff s
      = a k * (X * A (n-k)).coeff s + b k * (A (n-k)).coeff s := fun k s => by
    rw [add_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_C_mul]
  have ht : ∀ k ∈ range (n+1), ∀ s, 0 ≤ ((C (a k) * X + C (b k)) * A (n-k)).coeff s := by
    intro k hk s
    have hP := (hA (n-k) (by omega)).1
    have hX : 0 ≤ (X * A (n-k)).coeff s := by
      cases s <;> simp [hP]
    rw [e]
    exact add_nonneg (mul_nonneg (ha k).le hX) (mul_nonneg (hb k (mem_range_succ_iff.1 hk)) (hP s))
  simp only [S, finsetSum_coeff]
  refine ⟨sum_nonneg fun k hk => ht k hk r, fun hr hr0 => sum_pos' (fun k hk => ht k hk r) ?_⟩
  match r with
  | 0 => exact ⟨n, self_mem_range_succ n, by simp [h0, hr0 rfl]⟩
  | 1 => exact ⟨n, self_mem_range_succ n, by simp [h0, ha]⟩
  | s+2 =>
    refine ⟨0, by simp, ?_⟩
    rw [e, coeff_X_mul, Nat.sub_zero]
    exact add_pos_of_pos_of_nonneg (mul_pos (ha 0) ((hA n le_rfl).2 (s+1) (by omega) (by omega)))
      (mul_nonneg (hb 0 (by omega)) ((hA n le_rfl).1 _))

end Arxiv261124563H1Proof

section

open Polynomial Finset Arxiv261124563H1Proof

theorem OMA.solution : OMA.R_arxiv_2611_24563_R1_H2_R2_H2_R1.H1 :=
by
  intro A h0 hrec n hn r hr
  have tel : ∀ n : ℕ, (X + C ((n:ℚ)+1)) * taylor 1 (A n) = (X+1) * ∑ j ∈ range (n+1), A j := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [sum_range_succ, mul_add, ← ih, Nat.cast_add_one, add_assoc (n:ℚ), one_add_one_eq_two,
        hrec, add_comm]
  set F : PowerSeries ℚ := PowerSeries.mk fun k => 1 / ((k:ℚ)+1)
  have hFm : ∀ m n : ℕ, ((n:ℚ)+m+1) * PowerSeries.coeff n (F^(m+1)) =
      (m+1) * ∑ j ∈ range (n+1), PowerSeries.coeff j (F^m) := by
    intro m n
    have hd : PowerSeries.derivative ℚ (PowerSeries.X * F) = PowerSeries.mk 1 := by
      ext k
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_succ_X_mul]
      simp [F]
      field_simp
    have h := congrArg (PowerSeries.coeff (n+m))
      (PowerSeries.derivative_pow (PowerSeries.X * F) (m+1))
    rw [PowerSeries.coeff_derivative, hd, mul_pow, mul_pow, add_assoc, PowerSeries.coeff_X_pow_mul,
      Nat.add_sub_cancel, ← map_natCast PowerSeries.C, mul_assoc, mul_assoc,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    simp at h
    linear_combination h
  have heval : ∀ m n : ℕ, (A n).eval (m:ℚ) = PowerSeries.coeff n (F^m) := by
    intro m
    induction m with
    | zero =>
      intro n
      cases n with
      | zero => simp [h0]
      | succ n =>
        have h := congrArg (eval (-1:ℚ)) (tel (n+1))
        simp [taylor_eval] at h
        simp
        exact h.resolve_left (by positivity)
    | succ m ih =>
      intro n
      have h := congrArg (eval (m:ℚ)) (tel n)
      simp only [eval_mul, eval_add, eval_X, eval_C, eval_one, taylor_eval, eval_finsetSum, ih] at h
      rw [Nat.cast_add_one]
      apply mul_left_cancel₀ (show (n:ℚ)+m+1 ≠ 0 by positivity)
      rw [hFm, ← h]
      ring
  have conv : ∀ n, taylor 1 (A n) = ∑ k ∈ range (n+1), C (1/((k:ℚ)+1)) * A (n-k) := fun n =>
    eq_of_infinite_eval_eq _ _ <| (Set.infinite_range_of_injective Nat.cast_injective).mono <| by
      rintro _ ⟨m, rfl⟩
      show eval _ _ = eval _ _
      rw [taylor_eval, eval_finsetSum, ← Nat.cast_add_one, heval, pow_succ', PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp [F, heval]
  have prec : ∀ n : ℕ, C ((n:ℚ)+1) * A (n+1) = ∑ k ∈ range (n+1),
      (C (1/(((k:ℚ)+1)*(k+2))) * X + C (((n:ℚ)-k)/(((k:ℚ)+1)*(k+2)))) * A (n-k) := by
    intro n
    refine Polynomial.funext fun x => ?_
    have h := hrec n
    rw [conv (n+1), conv n, sum_range_succ'] at h
    replace h := congrArg (eval x) h
    simp only [eval_mul, eval_add, eval_X, eval_C, eval_one, eval_finsetSum, Nat.cast_add,
      Nat.cast_one, Nat.cast_zero, zero_add, div_one, one_mul, Nat.sub_zero,
      Nat.add_sub_add_right] at h ⊢
    have e : ∀ k ∈ range (n+1),
        (1/(((k:ℚ)+1)*(k+2)) * x + ((n:ℚ)-k)/(((k:ℚ)+1)*(k+2))) * (A (n-k)).eval x
          = (x+(n+1)) * (1/((k:ℚ)+1) * (A (n-k)).eval x)
            - (x+(n+2)) * (1/((k:ℚ)+1+1) * (A (n-k)).eval x) := fun k _ => by
      field_simp
      ring
    rw [sum_congr rfl e, sum_sub_distrib, ← mul_sum, ← mul_sum]
    linear_combination h
  have pos : ∀ n, (∀ r, 0 ≤ (A n).coeff r) ∧ ∀ r, 0 < r → r ≤ n → 0 < (A n).coeff r := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero =>
        refine ⟨fun r => ?_, fun r _ _ => by omega⟩
        rw [h0, coeff_one]
        split_ifs <;> norm_num
      | succ n =>
        have hk := fun r => key h0 (fun j hj => ih j (by omega)) (fun k => 1/(((k:ℚ)+1)*(k+2)))
          (fun k => ((n:ℚ)-k)/(((k:ℚ)+1)*(k+2))) (fun k => by positivity)
          (fun k hk => div_nonneg (sub_nonneg.2 (Nat.cast_le.2 hk)) (by positivity)) r
        simp only [← prec, coeff_C_mul] at hk
        have hn : (0:ℚ) < n+1 := by positivity
        exact ⟨fun r => nonneg_of_mul_nonneg_right (hk r).1 hn,
          fun r hr hr' => pos_of_mul_pos_right ((hk r).2 hr' (by omega)) hn.le⟩
  have hn' : (0:ℚ) < n := by exact_mod_cast hn
  have D : C ((n:ℚ)+1) * ((X + C (n:ℚ)) * taylor 1 (A n) - C ((n:ℚ)+2) * A (n+1)) =
      ∑ k ∈ range (n+1), (C (((n:ℚ)*k+n+k)/(((k:ℚ)+1)*(k+2))) * X +
        C (((n:ℚ)^2*k+n^2+2*n*k+2*k)/(((k:ℚ)+1)*(k+2)))) * A (n-k) := by
    refine Polynomial.funext fun x => ?_
    have h1 := congrArg (eval x) (conv n)
    have h2 := congrArg (eval x) (prec n)
    simp only [eval_mul, eval_add, eval_sub, eval_X, eval_C, eval_finsetSum] at h1 h2 ⊢
    rw [h1, mul_sub, mul_left_comm ((n:ℚ)+1) ((n:ℚ)+2), h2, mul_sum, mul_sum, mul_sum,
      ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    field_simp
    ring
  have h := (key h0 (fun j _ => pos j) (fun k => ((n:ℚ)*k+n+k)/(((k:ℚ)+1)*(k+2)))
    (fun k => ((n:ℚ)^2*k+n^2+2*n*k+2*k)/(((k:ℚ)+1)*(k+2))) (fun k => by positivity)
    (fun k _ => by positivity) r).2 hr (fun _ => by positivity)
  rw [← D, coeff_C_mul, coeff_sub, coeff_C_mul] at h
  exact sub_pos.1 (pos_of_mul_pos_right h (by positivity))

end
