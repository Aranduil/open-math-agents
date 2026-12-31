import OMAReductions.R_OeisA250131_conjecture_1_R3_H3_R1_H2_R1_H2_R1

-- Step OeisA250131.conjecture_1.R3.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA250131.conjecture_1.R3.H3.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ m : ℕ, 604 < m → m ≤ 1208 → 1 < a m → ¬ (a m).Prime → 29947 ≤ (a m).minFac →     (∀ j : ℕ, 1 ≤ j → j < m → a j ≠ a m) →     (∀ j : ℕ, 1 ≤ j → (3 : ℕ) ^ j < 10 ^ (a m - 1) →       ¬ ((a j).Prime ∧ a j ∣ a m)) →     ∃ j p u v : ℕ, 1 ≤ j ∧ j < m ∧ p.Prime ∧ 5 ≤ p ∧ p ∣ a m ∧       (Nat.digits 10 (3 ^ j)).sum = 2 ^ u * 3 ^ v * p

theorem OMA.solution : OMA.R_OeisA250131_conjecture_1_R3_H3_R1_H2_R1_H2_R1.H1 := by
  intro m hlo hhi ha _ hmin
  let ds := Nat.digits 10 (3 ^ m)
  have hlen : ds.length ≤ m :=
    (Nat.digits_length_le_iff (b := 10) (by decide) (3 ^ m)).mpr
      (pow_lt_pow_left₀ (by decide) (Nat.zero_le _) (by omega))
  have hsum : ds.sum ≤ ds.length * 9 := by
    have hd : ∀ d ∈ ds, d ≤ 9 := fun _ hd =>
      Nat.lt_succ_iff.mp (Nat.digits_lt_base (b := 10) (by decide) hd)
    simpa using List.sum_le_card_nsmul ds 9 hd
  have hnorm : OeisA250131.a m ≤ ds.sum := Nat.div_le_self _ _
  have hfac := Nat.minFac_le (show 0 < OeisA250131.a m by omega)
  omega
