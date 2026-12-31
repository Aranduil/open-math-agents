import OMAReductions.R_OeisA250131_conjecture_1_R3_H3_R1_H2_R1

-- Step OeisA250131.conjecture_1.R3.H3.R1.H2.R1.H1: hypothesis H1 of reduction OeisA250131.conjecture_1.R3.H3.R1.H2.R1
-- Credit: @huurou

private lemma list_sum_le_nine_mul_length :
    ∀ l : List ℕ, (∀ d ∈ l, d ≤ 9) → l.sum ≤ 9 * l.length
  | [], _ => by simp
  | x :: xs, h => by
    have hx : x ≤ 9 := h x (by simp)
    have hxs : xs.sum ≤ 9 * xs.length :=
      list_sum_le_nine_mul_length xs (fun d hd => h d (by simp [hd]))
    simp only [List.sum_cons, List.length_cons]
    omega

theorem OMA.solution : OMA.R_OeisA250131_conjecture_1_R3_H3_R1_H2_R1.H1 := by
  intro m _ hm_hi h1 _ hmin _ _
  have h3ne : (3 : ℕ) ^ m ≠ 0 := by positivity
  have h3lt : (3 : ℕ) ^ m < 10 ^ 604 := calc
    (3 : ℕ) ^ m ≤ 3 ^ 604 := Nat.pow_le_pow_right (by norm_num) hm_hi
    _ < 10 ^ 604 := Nat.pow_lt_pow_left (by norm_num) (by norm_num)
  have hlog : Nat.log 10 (3 ^ m) < 604 := Nat.log_lt_of_lt_pow h3ne h3lt
  have hlen : (Nat.digits 10 (3 ^ m)).length ≤ 604 := by
    rw [Nat.digits_len 10 (3 ^ m) (by norm_num) h3ne]
    omega
  have hsum : (Nat.digits 10 (3 ^ m)).sum ≤ 9 * (Nat.digits 10 (3 ^ m)).length :=
    list_sum_le_nine_mul_length _ (fun d hd => by
      have hlt : d < 10 := Nat.digits_lt_base (by norm_num) hd
      omega)
  have ha_le : OeisA250131.a m ≤ (Nat.digits 10 (3 ^ m)).sum := by
    dsimp [OeisA250131.a]
    exact Nat.div_le_self _ _
  have hmin_le : (OeisA250131.a m).minFac ≤ OeisA250131.a m := Nat.minFac_le (by omega)
  omega
