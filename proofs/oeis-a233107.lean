import OMAStatements.S_oeis_a233107

namespace OMA.S_oeis_a233107

open PowerSeries





/-- The continuations by m rows of the scan from the state (pu, pv, s1, s2). -/
def N (pu pv : Fin 6) (s1 s2 : Bool) (m : ℕ) : ℕ :=
  ∑ y : Fin m → Fin 6 × Fin 6, if ok pu pv s1 s2 (List.ofFn y) = true then 1 else 0

theorem sum_cons (m : ℕ) (f : List (Fin 6 × Fin 6) → ℕ) :
    ∑ x : Fin (m + 1) → Fin 6 × Fin 6, f (List.ofFn x) =
      ∑ c : Fin 6 × Fin 6, ∑ y : Fin m → Fin 6 × Fin 6, f (c :: List.ofFn y) := by
  rw [← (Fin.consEquiv _).sum_comp,Fintype.sum_prod_type]
  simp [List.ofFn_succ]

theorem N_zero (pu pv : Fin 6) (s1 s2 : Bool) : N pu pv s1 s2 0 = 1 := by
  simp [N, ok]

/-- The condition on one row c below the row (pu, pv), without the rest of the scan. -/
def row (pu pv : Fin 6) (s1 s2 : Bool) (c : Fin 6 × Fin 6) : Bool :=
  decide (c.1.val + pu.val ≠ 5) && decide (c.2.val + pv.val ≠ 5) &&
    decide (c.1.val + c.2.val ≠ 5) && cellOk c.1 s1 s2 &&
    cellOk c.2 (s1 || decide (c.1.val = 1)) (s2 || decide (c.1.val = 2))

theorem N_succ (pu pv : Fin 6) (s1 s2 : Bool) (m : ℕ) :
    N pu pv s1 s2 (m + 1) = ∑ c : Fin 6 × Fin 6,
      if row pu pv s1 s2 c = true then
        N c.1 c.2 (s1 || decide (c.1.val = 1) || decide (c.2.val = 1))
          (s2 || decide (c.1.val = 2) || decide (c.2.val = 2)) m else 0 := by
  have h := sum_cons m (fun l => if ok pu pv s1 s2 l = true then 1 else 0)
  unfold N
  rw [h]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc : row pu pv s1 s2 c = true
  · rw [if_pos hc]
    apply Finset.sum_congr rfl
    intro y _
    simp only [row] at hc
    simp only [ok, hc, Bool.true_and]
  · rw [if_neg hc]
    apply Finset.sum_eq_zero
    intro y _
    have hc' := Bool.eq_false_iff.mpr hc
    simp only [row] at hc'
    have hk : ok pu pv s1 s2 (c :: List.ofFn y) = false := by
      simp only [ok, hc', Bool.false_and]
    simp [hk]

-- Reachability only needs the letters allowed by the two flags and
-- the restriction on a single horizontal pair.
def reach (x y : Fin 6) (s t : Bool) := decide (x.val + y.val ≠ 5) &&
  if s then t || decide (x ≠ 2 ∧ x ≠ 3 ∧ y ≠ 2 ∧ y ≠ 3)
  else !t && decide (x = 0 ∧ y = 0)

/-- An admissible row leads from a reachable state to a reachable state. -/
lemma reach_step : ∀ (pu pv : Fin 6) (s1 s2 : Bool) (c : Fin 6 × Fin 6), reach pu pv s1 s2 = true →
    row pu pv s1 s2 c = true →
    reach c.1 c.2 (s1 || decide (c.1.val = 1) || decide (c.2.val = 1))
      (s2 || decide (c.1.val = 2) || decide (c.2.val = 2)) = true := by
  decide +kernel

def W : ℕ → Fin 6 → Fin 6 → Bool → Bool → ℕ
  | 0 => fun _ _ _ _ => 1
  | m+1 => fun x y s t => ∑ c : Fin 6 × Fin 6, if row x y s t c then
      W m c.1 c.2 (s || decide (c.1.val = 1) || decide (c.2.val = 1))
        (t || decide (c.1.val = 2) || decide (c.2.val = 2)) else 0

lemma NW (x y : Fin 6) (s t : Bool) (m : ℕ) : N x y s t m = W m x y s t := by
  induction m generalizing x y s t with
  | zero => rw [N_zero];rfl
  | succ m ih => rw [N_succ,W];simp only [ih]

set_option maxHeartbeats 1500000 in
theorem N_rec (m : ℕ) : ∀ (pu pv : Fin 6) (s1 s2 : Bool), reach pu pv s1 s2 = true →
    (N pu pv s1 s2 (m + 3) : ℤ) =
      29 * N pu pv s1 s2 (m + 2) - 175 * N pu pv s1 s2 (m + 1) + 147 * N pu pv s1 s2 m := by
  induction m with
  | zero =>
    simp only [NW]
    decide +kernel
  | succ m ih =>
    intro pu pv s1 s2 hr
    rw [N_succ pu pv s1 s2 (m + 3), N_succ pu pv s1 s2 (m + 2), N_succ pu pv s1 s2 (m + 1),
      N_succ pu pv s1 s2 m]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    split_ifs with hc
    · exact ih _ _ _ _ (reach_step pu pv s1 s2 c hr hc)
    · simp

/-- The first row, without the rest of the scan. -/
def first (c : Fin 6 × Fin 6) : Bool :=
  decide (c.1 = 0) && decide (c.1.val + c.2.val ≠ 5) && cellOk c.1 false false &&
    cellOk c.2 (decide (c.1.val = 1)) (decide (c.1.val = 2))

theorem a_succ (n : ℕ) : a (n + 1) = ∑ c : Fin 6 × Fin 6,
    if first c = true then
      N c.1 c.2 (decide (c.1.val = 1) || decide (c.2.val = 1))
        (decide (c.1.val = 2) || decide (c.2.val = 2)) n else 0 := by
  have h := sum_cons n (fun l => if valid l = true then 1 else 0)
  unfold a
  rw [Finset.card_filter, h]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc : first c = true
  · rw [if_pos hc]
    unfold N
    apply Finset.sum_congr rfl
    intro y _
    simp only [first] at hc
    simp only [valid, hc, Bool.true_and]
  · rw [if_neg hc]
    apply Finset.sum_eq_zero
    intro y _
    have hc' := Bool.eq_false_iff.mpr hc
    simp only [first] at hc'
    have hk : valid (c :: List.ofFn y) = false := by
      simp only [valid, hc', Bool.false_and]
    simp [hk]

/-- An admissible first row leads to a reachable state. -/
lemma reach_first : ∀ c : Fin 6 × Fin 6, first c = true →
    reach c.1 c.2 (decide (c.1.val = 1) || decide (c.2.val = 1))
      (decide (c.1.val = 2) || decide (c.2.val = 2)) = true := by
  decide +kernel

/-- The recurrence of a, for n >= 4. -/
theorem a_rec (m : ℕ) : (a (m + 4) : ℤ) = 29 * a (m + 3) - 175 * a (m + 2) + 147 * a (m + 1) := by
  rw [a_succ (m + 3), a_succ (m + 2), a_succ (m + 1), a_succ m]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  split_ifs with hc
  · exact N_rec m _ _ _ _ (reach_first c hc)
  · simp

lemma values : a 1 = 2 ∧ a 2 = 19 ∧ a 3 = 313 := by
  refine ⟨?_,?_,?_⟩ <;> rw [a_succ] <;> simp only [NW] <;> decide +kernel

/-- Barker's closed form, for n >= 1. -/
theorem closed (n : ℕ) (hn : 1 ≤ n) : (a n : ℚ) = (105 + 18 * 7 ^ n + 5 * 21 ^ n) / 168 := by
  obtain ⟨v1, v2, v3⟩ := values
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 4 with h4 | h4
    · interval_cases n
      · rw [v1]; norm_num
      · rw [v2]; norm_num
      · rw [v3]; norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      have h := a_rec m
      have h' : (a (m + 4) : ℚ) = 29 * a (m + 3) - 175 * a (m + 2) + 147 * a (m + 1) := by
        exact_mod_cast h
      rw [h', ih (m + 3) (by omega) (by omega), ih (m + 2) (by omega) (by omega),
        ih (m + 1) (by omega) (by omega)]
      ring

/-- Barker's g.f., as A(x) (1 - x)(1 - 7x)(1 - 21x) = x(2 - 7x)(1 - 16x) in Z[[x]]. -/
theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * ((1 - X) * (1 - 7 * X) * (1 - 21 * X)) =
    X * (2 - 7 * X) * (1 - 16 * X) := by
  obtain ⟨a1, a2, a3⟩ := values
  ring_nf
  ext (_|_|_|_|m) <;>
    simp [← map_ofNat C, -eq_intCast, coeff_mul_X_pow', coeff_X_pow, coeff_X,
      Nat.add_assoc, a1, a2, a3] <;> norm_num
  have h := a_rec m
  omega

end OMA.S_oeis_a233107

open OMA.S_oeis_a233107 in
theorem OMA.solution : type_of% @OMA.S_oeis_a233107.main := ⟨closed,gf⟩
