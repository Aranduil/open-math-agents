import OMAStatements.S_oeis_a132113

-- Credit: @julianibarz
open OMA.S_oeis_a132113 Filter Topology

private lemma inv_step {m k : ℕ} (hl : 4 * 10 ^ k ≤ m) (hu : m < 5 * 10 ^ k) (hm : m % 10 = 3) :
    4 * 10 ^ (k + 1) ≤ rev (8 * m) ∧ rev (8 * m) < 5 * 10 ^ (k + 1) ∧ rev (8 * m) % 10 = 3 := by
  have hp : 0 < 10 ^ k := by positivity
  have hne : 8 * m ≠ 0 := by nlinarith
  have hl' : 3 * 10 ^ (k + 1) ≤ 8 * m := by rw [pow_succ]; nlinarith
  have hu' : 8 * m < 4 * 10 ^ (k + 1) := by rw [pow_succ]; nlinarith
  have hlen : (Nat.digits 10 (8 * m)).length = (k + 1) + 1 := Nat.le_antisymm
    ((Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr (by rw [pow_succ]; nlinarith))
    ((Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr (by nlinarith))
  have he := Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hne
  have ht : (Nat.digits 10 (8 * m / 10)).length = k + 1 := by rw [he, List.length_cons] at hlen; omega
  have hb : Nat.ofDigits 10 (Nat.digits 10 (8 * m / 10)).reverse < 10 ^ (k + 1) := by
    simpa only [List.length_reverse, ht] using Nat.ofDigits_lt_base_pow_length (l := (Nat.digits 10 (8 * m / 10)).reverse)
      (by decide : 1 < 10) fun _ hx => Nat.digits_lt_base (by decide : 1 < 10) (List.mem_reverse.mp hx)
  have hrb : 4 * 10 ^ (k + 1) ≤ rev (8 * m) ∧ rev (8 * m) < 5 * 10 ^ (k + 1) := by
    simp only [rev, he, show 8 * m % 10 = 4 by omega, Nat.ofDigits_reverse_cons, ht]
    rw [Nat.mul_comm (10 ^ (k + 1)) 4]; constructor <;> omega
  refine ⟨hrb.1, hrb.2, ?_⟩
  have hn : Nat.digits 10 (8 * m) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hne
  have hh := List.drop_length_sub_one hn; rw [hlen, Nat.add_sub_cancel] at hh
  have hrm : rev (8 * m) % 10 = 8 * m / 10 ^ (k + 1) := by
    rw [Nat.self_div_pow_eq_ofDigits_drop (k + 1) (8 * m) (by decide : 2 ≤ 10), hh, Nat.ofDigits_singleton,
      rev, Nat.ofDigits_mod_eq_head!,
      show (Nat.digits 10 (8 * m)).reverse.head! = (Nat.digits 10 (8 * m)).getLast hn by
        conv_lhs => rw [← List.dropLast_append_getLast hn]; simp,
      Nat.mod_eq_of_lt (Nat.digits_lt_base (by decide : 1 < 10) (List.getLast_mem hn))]
  rw [hrm]; apply Nat.div_eq_of_lt_le <;> nlinarith

set_option maxRecDepth 4000 in
private lemma inv (n : ℕ) :
    4 * 10 ^ (n + 18) ≤ a (n + 26) ∧ a (n + 26) < 5 * 10 ^ (n + 18) ∧ a (n + 26) % 10 = 3 := by
  induction n with
  | zero => decide
  | succ n ih => simpa [a, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using inv_step ih.1 ih.2.1 ih.2.2

theorem OMA.solution : type_of% @OMA.S_oeis_a132113.main := by
  have rlim (c : ℕ) : Tendsto (fun n : ℕ => ((10 : ℝ) ^ (n + c)) ^ (1 / ((n + 26 : ℕ) : ℝ))) atTop (nhds 10) := by
    have el : Tendsto (fun n : ℕ => ((n + c : ℕ) : ℝ) * (1 / ((n + 26 : ℕ) : ℝ))) atTop (nhds 1) := by
      simpa [Nat.cast_add, Nat.cast_ofNat, mul_one_div, add_comm, div_eq_mul_inv] using
        tendsto_add_mul_div_add_mul_atTop_nhds (c : ℝ) 26 1 (d := 1) (by norm_num)
    simpa only [Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 10), Real.rpow_one] using
      (tendsto_const_nhds (x := (10 : ℝ))).rpow el (Or.inl (by norm_num : (10 : ℝ) ≠ 0))
  refine (tendsto_add_atTop_iff_nat 26).mp <| tendsto_of_tendsto_of_tendsto_of_le_of_le (rlim 18) (rlim 19)
    (fun n => Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show 10 ^ (n + 18) ≤ a (n + 26) by have := (inv n).1; omega)) (by positivity))
    (fun n => Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show a (n + 26) ≤ 10 ^ (n + 19) by have := (inv n).2.1; rw [show n + 19 = n + 18 + 1 by omega, pow_succ]; omega)) (by positivity))
