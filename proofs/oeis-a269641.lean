import OMAStatements.S_oeis_a269641

namespace A269641P
open OMA.S_oeis_a269641 Finset

theorem S (n : ℕ) (c : Fin (n + 1)) (u v : ℚ) : ∑ x, (if c = x then u else v) = u + n * v := by
  simp [sum_ite, filter_ne, filter_eq]

theorem notwo (n : ℕ) : ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), ∑ c : Fin (n + 1), ∑ d : Fin (n + 1),
    (if (a = b ∧ b = c) ∨ (b = c ∧ c = d) ∨ (a = b ∧ c = d) then (0 : ℚ) else 1) =
    (n + 1) * n ^ 2 * (n + 3) := by
  have h4 : ∀ a b c d : Fin (n + 1), (if (a = b ∧ b = c) ∨ (b = c ∧ c = d) ∨ (a = b ∧ c = d) then (0 : ℚ) else 1) = if c = d then (if a = b ∨ b = c then 0 else 1) else if a = b ∧ b = c then 0 else 1 := by
    intros; split_ifs <;> simp_all
  have h3 : ∀ a b c : Fin (n + 1), ((if a = b ∨ b = c then (0 : ℚ) else 1) + n * if a = b ∧ b = c then 0 else 1) = if b = c then (if a = b then 0 else (n : ℚ)) else if a = b then n else n + 1 := by
    intros; split_ifs <;> simp_all [add_comm]
  have h2 : ∀ a b : Fin (n + 1), ((if a = b then 0 else (n : ℚ)) + n * if a = b then (n : ℚ) else n + 1) = if a = b then (n : ℚ) * n else n + n * (n + 1) := by
    intros; split_ifs <;> simp_all [add_comm]
  simp only [h4, S, h3, h2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

theorem pairs (n : ℕ) (hn : 1 ≤ n) : ∑ a ∈ range (n + 1), ∑ c ∈ range (n + 1),
    (if c = a + 2 ∨ a = c + 1 then (1 : ℚ) else 0) = 2 * n - 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  | succ k hk ih =>
    have e1 : ∀ a ∈ range (k + 1), ∑ c ∈ range (k + 1 + 1),
        (if c = a + 2 ∨ a = c + 1 then (1 : ℚ) else 0) =
        ∑ c ∈ range (k + 1), (if c = a + 2 ∨ a = c + 1 then (1 : ℚ) else 0) +
          (if a = k - 1 then 1 else 0) := by
      intro a ha
      have := mem_range.1 ha
      rw [sum_range_succ]
      congr 1
      by_cases h : a = k - 1
      · rw [if_pos (Or.inl (by omega)), if_pos h]
      · rw [if_neg (by omega), if_neg h]
    rw [sum_range_succ, Finset.sum_congr rfl e1, sum_add_distrib, ih,
      Finset.sum_ite_eq' (range (k + 1)) (k - 1) (fun _ => (1 : ℚ)), if_pos (mem_range.2 (by omega))]
    have e3 : ∑ c ∈ range (k + 1 + 1), (if c = k + 1 + 2 ∨ k + 1 = c + 1 then (1 : ℚ) else 0) = 1 := by
      have : ∀ c ∈ range (k + 1 + 1), (if c = k + 1 + 2 ∨ k + 1 = c + 1 then (1 : ℚ) else 0) =
          if c = k then 1 else 0 := by
        intro c hc
        have := mem_range.1 hc
        by_cases h : c = k
        · rw [if_pos (Or.inr (by omega)), if_pos h]
        · rw [if_neg (by omega), if_neg h]
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' (range (k + 1 + 1)) k (fun _ => (1 : ℚ)),
        if_pos (mem_range.2 (by omega))]
    rw [e3]; push_cast; ring

theorem fin_to_range (n : ℕ) (g : ℕ → ℕ → ℚ) :
    ∑ a : Fin (n + 1), ∑ c : Fin (n + 1), g a.val c.val =
      ∑ a ∈ range (n + 1), ∑ c ∈ range (n + 1), g a c := by
  rw [Fin.sum_univ_eq_sum_range (fun a => ∑ c : Fin (n + 1), g a c.val)]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact Fin.sum_univ_eq_sum_range (fun c => g a c) (n + 1)

theorem ap_total (n : ℕ) (hn : 1 ≤ n) : ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), ∑ c : Fin (n + 1),
    ∑ d : Fin (n + 1),
      (if a = b ∧ c = d ∧ (c.val = a.val + 2 ∨ a.val = c.val + 1) then (1 : ℚ) else 0) = 2 * n - 1 := by
  rw [← pairs n hn, ← fin_to_range n (fun a c => if c = a + 2 ∨ a = c + 1 then (1 : ℚ) else 0)]
  simp [ite_and]

theorem count_eq (n : ℕ) (hn : 1 ≤ n) :
    (count n : ℚ) = (n : ℚ) ^ 2 * (n + 1) * (n + 3) + 2 * n - 1 := by
  classical
  unfold count
  rw [Finset.card_filter]
  push_cast
  have split : ∀ w : Word n, (if ¬ two w ∨ allowedPair w then (1 : ℚ) else 0) =
      (if two w then 0 else 1) + (if allowedPair w then 1 else 0) := by
    rintro ⟨a, b, c, d⟩
    simp only [two, allowedPair]
    by_cases h1 : (a = b ∧ b = c) ∨ (b = c ∧ c = d) ∨ (a = b ∧ c = d) <;>
      by_cases h2 : a = b ∧ c = d ∧ (c.val = a.val + 2 ∨ a.val = c.val + 1) <;>
      simp only [h1, h2, not_true_eq_false, not_false_eq_true, or_false, if_true,
        if_false] <;> norm_num
  rw [Finset.sum_congr rfl (fun w _ => split w), sum_add_distrib]
  simp only [Fintype.sum_prod_type, two, allowedPair]
  have A := notwo n
  have B := ap_total n hn
  convert congrArg₂ (· + ·) A B using 12
  all_goals first | ring1 | congr

theorem terms_eq (j : ℕ) (hj : 1 ≤ j) :
    terms j = (j : ℤ) ^ 4 + 4 * j ^ 3 + 3 * j ^ 2 + 2 * j - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have h := count_eq (k + 1) hj
  have : ((count (k + 1) : ℤ) : ℚ) =
      ((((k + 1 : ℕ) : ℤ) ^ 4 + 4 * ((k + 1 : ℕ) : ℤ) ^ 3 + 3 * ((k + 1 : ℕ) : ℤ) ^ 2 +
        2 * ((k + 1 : ℕ) : ℤ) - 1 : ℤ) : ℚ) := by
    rw [Int.cast_natCast, h]; push_cast; ring
  rw [terms]; exact_mod_cast this

theorem terms_succ (n : ℕ) :
    terms (n + 1) = ((n : ℤ) + 1) ^ 4 + 4 * (n + 1) ^ 3 + 3 * (n + 1) ^ 2 + 2 * (n + 1) - 1 := by
  rw [terms_eq (n + 1) (by omega)]; push_cast; ring

theorem recur (n : ℕ) : terms (n + 6) = 5 * terms (n + 5) - 10 * terms (n + 4) +
    10 * terms (n + 3) - 5 * terms (n + 2) + terms (n + 1) := by
  rw [terms_eq (n + 6) (by omega), terms_eq (n + 5) (by omega), terms_eq (n + 4) (by omega),
    terms_eq (n + 3) (by omega), terms_eq (n + 2) (by omega), terms_eq (n + 1) (by omega)]
  push_cast; ring

open PowerSeries in
theorem gf : ((1 : PowerSeries ℤ) - X) ^ 5 * PowerSeries.mk terms =
    (X * (3 - X) * (3 + 7 * X + X ^ 2 + X ^ 3) : PowerSeries ℤ) := by
  have e1 : ((1 - X) ^ 5 : PowerSeries ℤ) =
      1 - C 5 * X ^ 1 + C 10 * X ^ 2 - C 10 * X ^ 3 + C 5 * X ^ 4 - X ^ 5 := by
    simp only [map_ofNat, pow_one]; ring
  have e2 : (X * (3 - X) * (3 + 7 * X + X ^ 2 + X ^ 3) : PowerSeries ℤ) =
      C 9 * X ^ 1 + C 18 * X ^ 2 - C 4 * X ^ 3 + C 2 * X ^ 4 - X ^ 5 := by
    simp only [map_ofNat, pow_one]; ring
  rw [e1, e2]
  ext k
  simp only [sub_mul, add_mul, one_mul, mul_assoc, map_sub, map_add, coeff_C_mul, coeff_X_pow_mul',
    coeff_mk, coeff_X_pow]
  have t0 : terms 0 = 0 := rfl
  rcases Nat.lt_or_ge k 6 with h | h
  · interval_cases k <;>
      simp [t0, terms_eq 1 (by norm_num), terms_eq 2 (by norm_num), terms_eq 3 (by norm_num),
        terms_eq 4 (by norm_num), terms_eq 5 (by norm_num)]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 6 := ⟨k - 6, by omega⟩
    have := recur j
    simp
    linarith

end A269641P

theorem OMA.solution : type_of% @OMA.S_oeis_a269641.main :=
  ⟨A269641P.terms_succ, A269641P.recur, A269641P.gf⟩
