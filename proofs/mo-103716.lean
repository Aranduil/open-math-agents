import OMAStatements.S_mo_103716
import Mathlib

open Filter Topology

namespace OMA.S_mo_103716.Aux

lemma poly_le (m : ℕ) (hm : 11 ≤ m) : 5 * (2 * m + 1) ^ 2 ≤ 2 ^ (m + 1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ 2 (m + 1)]; nlinarith

lemma poly_p (p : ℕ) (hp : 22 ≤ p) : 5 * p ^ 2 ≤ 2 * 2 ^ (p / 2) := by
  have h := poly_le (p / 2) (by omega)
  have h2 : p ≤ 2 * (p / 2) + 1 := by omega
  calc 5 * p ^ 2 ≤ 5 * (2 * (p / 2) + 1) ^ 2 := by gcongr
    _ ≤ 2 ^ (p / 2 + 1) := h
    _ = 2 * 2 ^ (p / 2) := by ring

lemma sum_bound (p : ℕ) (hp : 22 ≤ p) :
    (∑ d ∈ p.divisors, (Nat.totient d : ℝ) * (2 : ℝ) ^ (p / d)) * 5 ≤ 7 * 2 ^ p := by
  have hp0 : 0 < p := by omega
  have h1 : (1 : ℕ) ∈ p.divisors := by simp [hp0.ne']
  rw [← Finset.add_sum_erase _ _ h1]
  have hrest : ∑ d ∈ p.divisors.erase 1, (Nat.totient d : ℝ) * (2 : ℝ) ^ (p / d)
      ≤ (p * p : ℕ) * (2 : ℝ) ^ (p / 2) := by
    calc _ ≤ ∑ d ∈ p.divisors.erase 1, ((p : ℕ) : ℝ) * (2 : ℝ) ^ (p / 2) := by
          apply Finset.sum_le_sum
          intro d hd
          have hd1 := Finset.ne_of_mem_erase hd
          have hdd := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd)
          have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdd hp0
          have hd2 : 2 ≤ d := by omega
          have ht : (Nat.totient d : ℝ) ≤ p := by
            exact_mod_cast (Nat.totient_le d).trans (Nat.le_of_dvd hp0 hdd)
          have hpw : (2 : ℝ) ^ (p / d) ≤ 2 ^ (p / 2) :=
            pow_le_pow_right₀ (by norm_num) (Nat.div_le_div_left hd2 (by norm_num))
          exact mul_le_mul ht hpw (by positivity) (by positivity)
      _ = ((p.divisors.erase 1).card : ℝ) * (p * 2 ^ (p / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (p : ℝ) * (p * 2 ^ (p / 2)) := by
          gcongr
          exact_mod_cast (Finset.card_erase_le).trans (Nat.card_divisors_le_self p)
      _ = _ := by push_cast; ring
  have hq : (5 : ℝ) * p ^ 2 ≤ 2 * 2 ^ (p / 2) := by exact_mod_cast poly_p p hp
  have hpow : (2 : ℝ) ^ (p / 2) * 2 ^ (p / 2) ≤ 2 ^ p := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  simp only [Nat.totient_one, Nat.div_one, Nat.cast_one, one_mul]
  have hpos : (0 : ℝ) < 2 ^ (p / 2) := by positivity
  push_cast at hrest
  nlinarith [mul_le_mul_of_nonneg_left hq hpos.le]

end OMA.S_mo_103716.Aux

namespace OMA.S_mo_103716.Aux

lemma N_pos (p : ℕ) (hp : 0 < p) : 0 < OMA.S_mo_103716.N p 2 := by
  unfold OMA.S_mo_103716.N
  apply mul_pos (by positivity)
  apply Finset.sum_pos
  · intro d hd
    have : 0 < d := Nat.pos_of_mem_divisors hd
    have := Nat.totient_pos.2 this
    positivity
  · exact ⟨1, by simp [hp.ne']⟩

lemma ratio_step (n : ℕ) (hn : 21 ≤ n) :
    OMA.S_mo_103716.N (n + 1) 2 * (n + 1) ≤ 7 / 5 * 2 ^ (n + 1) := by
  have h := sum_bound (n + 1) (by omega)
  unfold OMA.S_mo_103716.N
  have : (0:ℝ) < n + 1 := by positivity
  push_cast at h ⊢
  rw [one_div, inv_mul_eq_div, div_mul_cancel₀ _ this.ne']
  linarith

end OMA.S_mo_103716.Aux

open OMA.S_mo_103716 OMA.S_mo_103716.Aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_103716.main) := by
  intro H
  have H2 := H 2 le_rfl
  set r : ℕ → ℝ := fun n => (∏ p ∈ Finset.Icc 1 n, N p 2) /
        (((2:ℕ) : ℝ) ^ n / (n.factorial : ℝ) *
          ∏ p ∈ Finset.Icc 1 n, (1 - ((2:ℕ) : ℝ) ^ p) / (1 - ((2:ℕ) : ℝ))) with hr
  have rpos : ∀ n, 0 < r n := by
    intro n
    simp only [hr]
    apply div_pos
    · exact Finset.prod_pos fun p hp => N_pos p (Finset.mem_Icc.1 hp).1
    · apply mul_pos (by positivity)
      apply Finset.prod_pos
      intro p hp
      have : (1:ℝ) < 2 ^ p := one_lt_pow₀ (by norm_num) (Nat.one_le_iff_ne_zero.1 (Finset.mem_Icc.1 hp).1)
      push_cast
      apply div_pos_of_neg_of_neg <;> linarith
  have rstep : ∀ n, r (n + 1) = r n * (N (n + 1) 2 * (n + 1) / (2 * (2 ^ (n + 1) - 1))) := by
    intro n
    simp only [hr]
    rw [Finset.prod_Icc_succ_top (by omega), Finset.prod_Icc_succ_top (by omega), Nat.factorial_succ]
    have h1 : (0:ℝ) < 2 ^ (n + 1) - 1 := by
      have : (1:ℝ) < 2 ^ (n + 1) := one_lt_pow₀ (by norm_num) (by omega)
      linarith
    have h2 : (0:ℝ) < (n:ℝ) + 1 := by positivity
    have hf : (0:ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
    have hP : (0:ℝ) < ∏ p ∈ Finset.Icc 1 n, ((1:ℝ) - ((2:ℕ):ℝ) ^ p) / (1 - ((2:ℕ):ℝ)) := by
      apply Finset.prod_pos
      intro p hp
      have : (1:ℝ) < 2 ^ p := one_lt_pow₀ (by norm_num) (Nat.one_le_iff_ne_zero.1 (Finset.mem_Icc.1 hp).1)
      push_cast
      apply div_pos_of_neg_of_neg <;> linarith
    have hd : (1 - ((2:ℕ):ℝ) ^ (n + 1)) / (1 - ((2:ℕ):ℝ)) = 2 ^ (n + 1) - 1 := by
      push_cast; rw [div_eq_iff (by norm_num)]; ring
    rw [hd]
    push_cast
    have hP' : (0:ℝ) < ∏ p ∈ Finset.Icc 1 n, ((1:ℝ) - 2 ^ p) / (1 - 2) := by
      simpa using hP
    field_simp
    ring
  have rle : ∀ n, 21 ≤ n → r (n + 1) ≤ 4 / 5 * r n := by
    intro n hn
    rw [rstep]
    have h1 : (0:ℝ) < 2 ^ (n + 1) - 1 := by
      have : (1:ℝ) < 2 ^ (n + 1) := one_lt_pow₀ (by norm_num) (by omega)
      linarith
    have hs := ratio_step n hn
    have h32 : (32:ℝ) ≤ 2 ^ (n + 1) := by
      calc (32:ℝ) = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have : N (n + 1) 2 * (n + 1) / (2 * (2 ^ (n + 1) - 1)) ≤ 4 / 5 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    nlinarith [rpos n]
  have hbound : ∀ k, r (21 + k) ≤ r 21 * (4 / 5) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc r (21 + (k + 1)) = r (21 + k + 1) := by ring_nf
        _ ≤ 4 / 5 * r (21 + k) := rle _ (by omega)
        _ ≤ 4 / 5 * (r 21 * (4 / 5) ^ k) := by gcongr
        _ = _ := by ring
  have hlim : Tendsto (fun k : ℕ => r (21 + k)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ => r 21 * (4 / 5 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 4 / 5)
        (by norm_num)).const_mul (r 21)
    exact squeeze_zero (fun k => (rpos _).le) hbound h0
  have hlim2 : Tendsto (fun k : ℕ => r (21 + k)) atTop (𝓝 1) :=
    H2.comp (tendsto_atTop_mono (fun k => by simp only [id]; omega) tendsto_id)
  have := tendsto_nhds_unique hlim hlim2
  norm_num at this
