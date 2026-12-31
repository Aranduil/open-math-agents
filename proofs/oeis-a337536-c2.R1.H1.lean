import OMAReductions.R_oeis_a337536_c2_R1

/-!
# All eight known terms satisfy A337536 (`R1.H1`)

Verifies `isTerm k` for `k ∈ {2, 3, 4, 10, 36, 40, 82, 256}`. Bases `3 <= b <= k / 2 + 2` are
checked in small batches, while for `k / 2 + 2 < b <= k` the base-`b` expansion is `[k - b, 1]`,
neither digit equaling `b - 1`.
-/

open OMA.S_oeis_a337536_c2

private def checkBase (k b : ℕ) : Bool :=
  ! (Nat.digits b k).contains (b - 1)

private lemma isTerm_2 : isTerm 2 := by

  refine ⟨by omega, ?_⟩
  intro b hb3 hbk ⟨d, hd, hdb⟩
  have hcb : checkBase 2 b = true := by

    · -- b > k/2 + 2 so k = 1*b + (k - b) with k - b < b - 1 and 1 < b - 1
      unfold checkBase
      rw [Nat.digits_def' (by omega : 1 < b) (by omega : 0 < 2)]
      have hdiv : 2 / b = 1 := by
        apply Nat.div_eq_of_lt_le <;> omega
      rw [hdiv, Nat.digits_of_lt b 1 (by omega) (by omega)]
      simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
        List.mem_cons, List.not_mem_nil, or_false, not_or]
      constructor
      · have hmod : 2 % b = 2 - b := by
          rw [Nat.mod_eq_sub_mod (by omega : b ≤ 2), Nat.mod_eq_of_lt (by omega : 2 - b < b)]
        omega
      · omega
  unfold checkBase at hcb
  simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hcb
  exact hcb (hdb ▸ hd)

private lemma isTerm_3 : isTerm 3 := by
  have h3 : (List.range' 3 1).all (checkBase 3) = true := by decide
  refine ⟨by omega, ?_⟩
  intro b hb3 hbk ⟨d, hd, hdb⟩
  have hcb : checkBase 3 b = true := by
    by_cases hc3 : b < 4
    · exact List.all_eq_true.mp h3 b (by rw [List.mem_range']; exact ⟨b - 3, by omega, by omega⟩)
    · -- b > k/2 + 2 so k = 1*b + (k - b) with k - b < b - 1 and 1 < b - 1
      unfold checkBase
      rw [Nat.digits_def' (by omega : 1 < b) (by omega : 0 < 3)]
      have hdiv : 3 / b = 1 := by
        apply Nat.div_eq_of_lt_le <;> omega
      rw [hdiv, Nat.digits_of_lt b 1 (by omega) (by omega)]
      simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
        List.mem_cons, List.not_mem_nil, or_false, not_or]
      constructor
      · have hmod : 3 % b = 3 - b := by
          rw [Nat.mod_eq_sub_mod (by omega : b ≤ 3), Nat.mod_eq_of_lt (by omega : 3 - b < b)]
        omega
      · omega
  unfold checkBase at hcb
  simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hcb
  exact hcb (hdb ▸ hd)

private lemma isTerm_4 : isTerm 4 := by
  have h3 : (List.range' 3 2).all (checkBase 4) = true := by decide
  refine ⟨by omega, ?_⟩
  intro b hb3 hbk ⟨d, hd, hdb⟩
  have hcb : checkBase 4 b = true := by
    by_cases hc3 : b < 5
    · exact List.all_eq_true.mp h3 b (by rw [List.mem_range']; exact ⟨b - 3, by omega, by omega⟩)
    · -- b > k/2 + 2 so k = 1*b + (k - b) with k - b < b - 1 and 1 < b - 1
      unfold checkBase
      rw [Nat.digits_def' (by omega : 1 < b) (by omega : 0 < 4)]
      have hdiv : 4 / b = 1 := by
        apply Nat.div_eq_of_lt_le <;> omega
      rw [hdiv, Nat.digits_of_lt b 1 (by omega) (by omega)]
      simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
        List.mem_cons, List.not_mem_nil, or_false, not_or]
      constructor
      · have hmod : 4 % b = 4 - b := by
          rw [Nat.mod_eq_sub_mod (by omega : b ≤ 4), Nat.mod_eq_of_lt (by omega : 4 - b < b)]
        omega
      · omega
  unfold checkBase at hcb
  simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hcb
  exact hcb (hdb ▸ hd)

private lemma isTerm_10 : isTerm 10 := by
  have h3 : (List.range' 3 5).all (checkBase 10) = true := by decide
  refine ⟨by omega, ?_⟩
  intro b hb3 hbk ⟨d, hd, hdb⟩
  have hcb : checkBase 10 b = true := by
    by_cases hc3 : b < 8
    · exact List.all_eq_true.mp h3 b (by rw [List.mem_range']; exact ⟨b - 3, by omega, by omega⟩)
    · -- b > k/2 + 2 so k = 1*b + (k - b) with k - b < b - 1 and 1 < b - 1
      unfold checkBase
      rw [Nat.digits_def' (by omega : 1 < b) (by omega : 0 < 10)]
      have hdiv : 10 / b = 1 := by
        apply Nat.div_eq_of_lt_le <;> omega
      rw [hdiv, Nat.digits_of_lt b 1 (by omega) (by omega)]
      simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
        List.mem_cons, List.not_mem_nil, or_false, not_or]
      constructor
      · have hmod : 10 % b = 10 - b := by
          rw [Nat.mod_eq_sub_mod (by omega : b ≤ 10), Nat.mod_eq_of_lt (by omega : 10 - b < b)]
        omega
      · omega
  unfold checkBase at hcb
  simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hcb
  exact hcb (hdb ▸ hd)

private lemma isTerm_36 : isTerm 36 := by
  have h3 : (List.range' 3 18).all (checkBase 36) = true := by decide
  refine ⟨by omega, ?_⟩
  intro b hb3 hbk ⟨d, hd, hdb⟩
  have hcb : checkBase 36 b = true := by
    by_cases hc3 : b < 21
    · exact List.all_eq_true.mp h3 b (by rw [List.mem_range']; exact ⟨b - 3, by omega, by omega⟩)
    · -- b > k/2 + 2 so k = 1*b + (k - b) with k - b < b - 1 and 1 < b - 1
      unfold checkBase
      rw [Nat.digits_def' (by omega : 1 < b) (by omega : 0 < 36)]
      have hdiv : 36 / b = 1 := by
        apply Nat.div_eq_of_lt_le <;> omega
      rw [hdiv, Nat.digits_of_lt b 1 (by omega) (by omega)]
      simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
        List.mem_cons, List.not_mem_nil, or_false, not_or]
      constructor
      · have hmod : 36 % b = 36 - b := by
          rw [Nat.mod_eq_sub_mod (by omega : b ≤ 36), Nat.mod_eq_of_lt (by omega : 36 - b < b)]
        omega
      · omega
  unfold checkBase at hcb
  simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hcb
  exact hcb (hdb ▸ hd)

private lemma isTerm_40 : isTerm 40 := by
  have h3 : (List.range' 3 20).all (checkBase 40) = true := by decide
  refine ⟨by omega, ?_⟩
  intro b hb3 hbk ⟨d, hd, hdb⟩
  have hcb : checkBase 40 b = true := by
    by_cases hc3 : b < 23
    · exact List.all_eq_true.mp h3 b (by rw [List.mem_range']; exact ⟨b - 3, by omega, by omega⟩)
    · -- b > k/2 + 2 so k = 1*b + (k - b) with k - b < b - 1 and 1 < b - 1
      unfold checkBase
      rw [Nat.digits_def' (by omega : 1 < b) (by omega : 0 < 40)]
      have hdiv : 40 / b = 1 := by
        apply Nat.div_eq_of_lt_le <;> omega
      rw [hdiv, Nat.digits_of_lt b 1 (by omega) (by omega)]
      simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
        List.mem_cons, List.not_mem_nil, or_false, not_or]
      constructor
      · have hmod : 40 % b = 40 - b := by
          rw [Nat.mod_eq_sub_mod (by omega : b ≤ 40), Nat.mod_eq_of_lt (by omega : 40 - b < b)]
        omega
      · omega
  unfold checkBase at hcb
  simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hcb
  exact hcb (hdb ▸ hd)

private lemma isTerm_82 : isTerm 82 := by
  have h3 : (List.range' 3 32).all (checkBase 82) = true := by decide
  have h35 : (List.range' 35 9).all (checkBase 82) = true := by decide
  refine ⟨by omega, ?_⟩
  intro b hb3 hbk ⟨d, hd, hdb⟩
  have hcb : checkBase 82 b = true := by
    by_cases hc3 : b < 35
    · exact List.all_eq_true.mp h3 b (by rw [List.mem_range']; exact ⟨b - 3, by omega, by omega⟩)
    by_cases hc35 : b < 44
    · exact List.all_eq_true.mp h35 b (by rw [List.mem_range']; exact ⟨b - 35, by omega, by omega⟩)
    · -- b > k/2 + 2 so k = 1*b + (k - b) with k - b < b - 1 and 1 < b - 1
      unfold checkBase
      rw [Nat.digits_def' (by omega : 1 < b) (by omega : 0 < 82)]
      have hdiv : 82 / b = 1 := by
        apply Nat.div_eq_of_lt_le <;> omega
      rw [hdiv, Nat.digits_of_lt b 1 (by omega) (by omega)]
      simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
        List.mem_cons, List.not_mem_nil, or_false, not_or]
      constructor
      · have hmod : 82 % b = 82 - b := by
          rw [Nat.mod_eq_sub_mod (by omega : b ≤ 82), Nat.mod_eq_of_lt (by omega : 82 - b < b)]
        omega
      · omega
  unfold checkBase at hcb
  simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hcb
  exact hcb (hdb ▸ hd)

private lemma isTerm_256 : isTerm 256 := by
  have h3 : (List.range' 3 32).all (checkBase 256) = true := by decide
  have h35 : (List.range' 35 32).all (checkBase 256) = true := by decide
  have h67 : (List.range' 67 32).all (checkBase 256) = true := by decide
  have h99 : (List.range' 99 32).all (checkBase 256) = true := by decide
  refine ⟨by omega, ?_⟩
  intro b hb3 hbk ⟨d, hd, hdb⟩
  have hcb : checkBase 256 b = true := by
    by_cases hc3 : b < 35
    · exact List.all_eq_true.mp h3 b (by rw [List.mem_range']; exact ⟨b - 3, by omega, by omega⟩)
    by_cases hc35 : b < 67
    · exact List.all_eq_true.mp h35 b (by rw [List.mem_range']; exact ⟨b - 35, by omega, by omega⟩)
    by_cases hc67 : b < 99
    · exact List.all_eq_true.mp h67 b (by rw [List.mem_range']; exact ⟨b - 67, by omega, by omega⟩)
    by_cases hc99 : b < 131
    · exact List.all_eq_true.mp h99 b (by rw [List.mem_range']; exact ⟨b - 99, by omega, by omega⟩)
    · -- b > k/2 + 2 so k = 1*b + (k - b) with k - b < b - 1 and 1 < b - 1
      unfold checkBase
      rw [Nat.digits_def' (by omega : 1 < b) (by omega : 0 < 256)]
      have hdiv : 256 / b = 1 := by
        apply Nat.div_eq_of_lt_le <;> omega
      rw [hdiv, Nat.digits_of_lt b 1 (by omega) (by omega)]
      simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
        List.mem_cons, List.not_mem_nil, or_false, not_or]
      constructor
      · have hmod : 256 % b = 256 - b := by
          rw [Nat.mod_eq_sub_mod (by omega : b ≤ 256), Nat.mod_eq_of_lt (by omega : 256 - b < b)]
        omega
      · omega
  unfold checkBase at hcb
  simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hcb
  exact hcb (hdb ▸ hd)

theorem OMA.solution : OMA.R_oeis_a337536_c2_R1.H1 := by
  intro k hk
  fin_cases hk
  · exact isTerm_2
  · exact isTerm_3
  · exact isTerm_4
  · exact isTerm_10
  · exact isTerm_36
  · exact isTerm_40
  · exact isTerm_82
  · exact isTerm_256
