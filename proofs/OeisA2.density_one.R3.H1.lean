import OMAReductions.R_OeisA2_density_one_R3

/-!
# Prefix discrepancy bound for the Kolakoski sequence (`OeisA2.density_one.R3.H1`)
-/

-- Step OeisA2.density_one.R3.H1: hypothesis H1 of reduction OeisA2.density_one.R3
-- Credit: @emirhanbakir

namespace OMA_OeisA2_density_one_R3_H1

open Finset OeisA2

private lemma wordPrefix_prefix_of_le {m n : ℕ} (h : m ≤ n) :
    wordPrefix m <+: wordPrefix n := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (List.prefix_append _ _)

private lemma a_succ_eq_getElem {k n : ℕ} (hk : k < (wordPrefix n).length) :
    a (k + 1) = (wordPrefix n)[k] := by
  have hk' : k < (wordPrefix k).length := by linarith [prefix_length k]
  rw [a, List.getD_eq_getElem _ _ hk']
  rcases le_total k n with h | h
  · exact (wordPrefix_prefix_of_le h).getElem hk'
  · exact ((wordPrefix_prefix_of_le h).getElem hk).symm

private lemma wordPrefix_succ_eq (n : ℕ) :
    wordPrefix (n + 1) =
      wordPrefix n ++ List.replicate (a (n + 3)) (if n % 2 = 0 then 1 else 2) := by
  have h := cursor_lt_prefix_length n
  simp only [wordPrefix, List.getD_eq_getElem _ _ h, ← a_succ_eq_getElem h]
  rcases a_one_or_two (n + 2).succ_pos with h | h <;> simp [h]

/-- Total length of the first `m` runs of the Kolakoski sequence. -/
private def L (m : ℕ) : ℕ :=
  ∑ r ∈ range m, a (r + 1)

private lemma L_succ (m : ℕ) : L (m + 1) = L m + a (m + 1) :=
  sum_range_succ _ _

private lemma L_strict : StrictMono L := strictMono_nat_of_lt_succ fun n => by
  rcases a_one_or_two n.succ_pos with h | h <;> rw [L_succ, h] <;> omega

private lemma L_succ_le (m : ℕ) : L (m + 1) ≤ L m + 2 := by
  rcases a_one_or_two m.succ_pos with h | h <;> rw [L_succ, h] <;> omega

private lemma wordPrefix_length_eq_L (n : ℕ) :
    (wordPrefix n).length = L (n + 2) := by
  induction n with
  | zero => simp [wordPrefix, L, sum_range_succ, a_1, a_2]
  | succ n ih => simp [wordPrefix_succ_eq, ih, L_succ (n + 2)]

private lemma a_in_run (r t : ℕ) (ht : t < a (r + 1)) :
    a (L r + t + 1) = if r % 2 = 0 then 1 else 2 := by
  match r with
  | 0 =>
    obtain rfl : t = 0 := by simpa [a_1] using ht
    exact a_1
  | 1 =>
    rw [a_2] at ht
    interval_cases t <;> simp [L, a_1, a_2, a_3]
  | n + 2 =>
    have h := wordPrefix_length_eq_L n
    have ht' : L (n + 2) + t < (wordPrefix (n + 1)).length := by
      simpa [wordPrefix_succ_eq, h] using ht
    rw [a_succ_eq_getElem ht']
    simp [wordPrefix_succ_eq, ← h]

/-- Signed discrepancy `#1s - #2s` in `a 1, ..., a N`. -/
private def D (N : ℕ) : ℤ :=
  ∑ n ∈ range N, if a (n + 1) = 1 then (1 : ℤ) else -1

/-- Number of twos among `a 1, ..., a m`. -/
private def P (m : ℕ) : ℕ :=
  ((range m).filter (fun i => a (i + 1) = 2)).card

/-- Parity-signed prefix sum in `H1`. -/
private def R (m : ℕ) : ℤ :=
  ∑ j ∈ range m, (-1 : ℤ) ^ (P j)

private lemma P_succ (m : ℕ) : P (m + 1) = P m + if a (m + 1) = 2 then 1 else 0 := by
  simp only [P, card_filter, sum_range_succ]

private lemma L_eq_add_P (m : ℕ) : L m = m + P m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [L_succ, P_succ, ih]
    rcases a_one_or_two m.succ_pos with h | h <;> simp [h] <;> omega

private lemma D_L (k : ℕ) :
    D (L k) = ∑ r ∈ range k, (-1 : ℤ) ^ r * (a (r + 1) : ℤ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [L_succ, D, sum_range_add, ← D, ih, sum_range_succ]
    congr 1
    rw [sum_eq_card_nsmul (b := (-1 : ℤ) ^ k) fun t ht => ?_]
    · simp [mul_comm]
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;>
      rw [neg_one_pow_eq_pow_mod_two, a_in_run k t (mem_range.1 ht), h] <;> rfl

private lemma four_D_add_two_R (m : ℕ) :
    4 * D (L (L m)) + 2 * R m =
      3 * (1 - (-1 : ℤ) ^ (L m)) + (1 - (-1 : ℤ) ^ (P m)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h0 := a_in_run m 0
    have h1 := a_in_run m 1
    have hL : (-1 : ℤ) ^ L m = (-1) ^ (m % 2) * (-1) ^ P m := by
      rw [← neg_one_pow_eq_pow_mod_two, L_eq_add_P, pow_add]
    rw [D_L] at ih ⊢
    rw [L_succ, R, sum_range_succ, ← R, P_succ]
    rcases a_one_or_two m.succ_pos with h | h <;> rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
      simp [h, hm, sum_range_succ, pow_succ, h0, h1, hL] at ih ⊢ <;> linarith

private lemma abs_D_LL_le (m : ℕ) : |D (L (L m))| ≤ |R m| + 2 := by
  have h := four_D_add_two_R m
  have := abs_le.1 (le_refl |R m|)
  rw [abs_le]
  rcases neg_one_pow_eq_or ℤ (L m) with h1 | h1 <;>
    rcases neg_one_pow_eq_or ℤ (P m) with h2 | h2 <;> rw [h1, h2] at h <;> omega

private lemma abs_D_sub_le {N M : ℕ} (h : M ≤ N) : |D N - D M| ≤ (N - M : ℕ) := by
  rw [D, D, ← sum_Ico_eq_sub _ h]
  exact (abs_sum_le_sum_abs _ _).trans (by simp [apply_ite abs])

private lemma discrepancy_eq_D_sub_one (N : ℕ) :
    2 * ((({n : ℕ | a n = 1} ∩ Set.Iio (N + 1)).ncard : ℕ) : ℤ) - ((N + 1 : ℕ) : ℤ) =
      D N - 1 := by
  rw [show {n : ℕ | a n = 1} ∩ Set.Iio (N + 1) = (range (N + 1)).filter (a · = 1) by
    ext; simp [and_comm], Set.ncard_coe_finset, ← Nat.count_eq_card_filter_range]
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Nat.count_succ, D, sum_range_succ, ← D]
    split_ifs <;> omega

end OMA_OeisA2_density_one_R3_H1

open OMA_OeisA2_density_one_R3_H1 in
theorem OMA.solution : OMA.R_OeisA2_density_one_R3.H1 := by
  intro b
  cases b with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ N =>
    have hs := L_strict.comp L_strict
    obtain ⟨m, hm, hm'⟩ : ∃ m, L (L m) < N + 1 ∧ N + 1 ≤ L (L (m + 1)) :=
      hs.exists_between_of_tendsto_atTop hs.tendsto_atTop N.succ_pos
    refine ⟨m, (hs.id_le m).trans hm.le, ?_⟩
    rw [discrepancy_eq_D_sub_one N]
    show _ ≤ |R m| + 10
    have h1 := abs_D_sub_le (Nat.le_of_lt_succ hm)
    have h2 := abs_D_LL_le m
    have h3 := L_strict.monotone (L_succ_le m)
    have h4 := L_succ_le (L m)
    have h5 : L (L m + 2) ≤ _ := L_succ_le (L m + 1)
    have h6 := abs_sub_le (D N) (D (L (L m))) 1
    have h7 := abs_sub (D (L (L m))) 1
    rw [abs_one] at h7
    omega
