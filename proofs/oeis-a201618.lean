import OMAStatements.S_oeis_a201618

namespace OMA.S_oeis_a201618

open PowerSeries

/-- Number of columns of length m that pass the scan from the state (p, s). -/
def N (p : Fin 4) (s : Bool) (m : ℕ) : ℕ :=
  ∑ y : Fin m → Fin 4, if ok p s (List.ofFn y) = true then 1 else 0

theorem sum_cons (m : ℕ) (f : List (Fin 4) → ℕ) :
    ∑ x : Fin (m + 1) → Fin 4, f (List.ofFn x) =
      ∑ c : Fin 4, ∑ y : Fin m → Fin 4, f (c :: List.ofFn y) := by
  rw [← (Fin.consEquiv fun _ => Fin 4).sum_comp, Fintype.sum_prod_type]
  simp [List.ofFn_succ]

theorem N_zero (p : Fin 4) (s : Bool) : N p s 0 = if s = true then 1 else 0 := by
  cases s <;> simp [N, ok]

theorem N_succ (p : Fin 4) (s : Bool) (m : ℕ) :
    N p s (m + 1) = ∑ c : Fin 4, if p ≤ c then (if c = p then N c true m else
      (if s = true then N c false m else 0)) else 0 := by
  have h := sum_cons m (fun l => if ok p s l = true then 1 else 0)
  unfold N
  rw [h]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hpc : p ≤ c
  · by_cases hc : c = p
    · subst hc
      simp [ok]
    · cases s <;> simp [ok, hpc, hc]
  · simp [ok, hpc]

/-- Evaluate suffix counts directly on the eight scan states. -/
def step (m : ℕ) : Fin 4 → Bool → ℕ :=
  m.rec (fun _ s => if s then 1 else 0) fun _ f p s =>
    ∑ c : Fin 4, if p ≤ c then (if c = p then f c true else
      (if s then f c false else 0)) else 0

theorem N_eq (m : ℕ) : ∀ p s, N p s m = step m p s := by
  induction m with
  | zero => exact N_zero
  | succ m ih => intro p s; rw [N_succ]; simp only [ih]; rfl

/-- The order-four recurrence holds at every scan state and propagates through the sum. -/
theorem N_rec (m : ℕ) : ∀ p s, (N p s (m + 8) : ℤ) =
    4 * N p s (m + 7) - 6 * N p s (m + 6) + 4 * N p s (m + 5) - N p s (m + 4) := by
  induction m with
  | zero =>
    simp only [N_eq]
    decide +kernel
  | succ m ih =>
    intro p s
    simp only [N_succ p s, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    split_ifs <;> first | exact ih _ _ | simp

theorem a_succ (n : ℕ) : a (n + 1) = ∑ c, N c false n := by
  unfold a
  rw [Finset.card_filter, sum_cons n (fun l => if valid l = true then 1 else 0)]
  rfl

theorem recurrence (n : ℕ) (hn : 8 < n) :
    (a n : ℤ) = 4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 9 ≤ n)
  simp only [Nat.reduceSubDiff, a_succ, Nat.cast_sum, N_rec m, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum]

theorem a_vals : a 1 = 0 ∧ a 2 = 4 ∧ a 3 = 4 ∧ a 4 = 10 ∧ a 5 = 16 ∧ a 6 = 26 ∧ a 7 = 40 ∧
    a 8 = 59 := by
  simp only [a_succ, N_eq]
  decide +kernel

end OMA.S_oeis_a201618

open PowerSeries OMA.S_oeis_a201618 in
theorem OMA.solution : type_of% @OMA.S_oeis_a201618.main := by
  refine ⟨(PowerSeries.eq_mul_inv_iff_mul_eq (by simp)).2 ?_, recurrence⟩
  ring_nf
  ext (_|_|_|_|_|_|_|_|_|m) <;>
    simp [gf,← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,a_vals] <;> try norm_num
  have h := recurrence (m+9) (by omega)
  qify at h
  simp at h
  linear_combination h
