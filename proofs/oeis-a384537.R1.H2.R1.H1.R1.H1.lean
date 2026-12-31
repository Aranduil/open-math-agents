import OMAReductions.R_oeis_a384537_R1_H2_R1_H1_R1

private def polyB (a q b : ℕ) : ℕ := 2 * b ^ 4 + a * b ^ 3 + q * b + 2

private lemma polyB_mono {a q b₁ b₂ : ℕ} (h : b₁ ≤ b₂) : polyB a q b₁ ≤ polyB a q b₂ := by
  unfold polyB
  gcongr

private def noRoot (a q target lo hi : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if hi < lo then true
    else
      let mid := (lo + hi) / 2
      let v := polyB a q mid
      if v == target then false
      else if v < target then noRoot a q target (mid + 1) hi fuel
      else if mid == 0 then true
      else noRoot a q target lo (mid - 1) fuel

private lemma noRoot_sound (a q target : ℕ) :
    ∀ fuel lo hi, noRoot a q target lo hi fuel = true →
      ∀ b, lo ≤ b → b ≤ hi → polyB a q b ≠ target
  | 0, _, _, h, _, _, _ => by simp [noRoot] at h
  | fuel + 1, lo, hi, h, b, hlo, hhi => by
    have h1 : ¬ hi < lo := by omega
    rw [noRoot, if_neg h1] at h
    dsimp only at h
    by_cases h2 : polyB a q ((lo + hi) / 2) = target
    · simp [h2] at h
    · have h2b : (polyB a q ((lo + hi) / 2) == target) = false := beq_false_of_ne h2
      rw [h2b] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases h3 : polyB a q ((lo + hi) / 2) < target
      · rw [if_pos h3] at h
        by_cases hb : b ≤ (lo + hi) / 2
        · have hle := polyB_mono (a := a) (q := q) hb
          omega
        · exact noRoot_sound a q target fuel ((lo + hi) / 2 + 1) hi h b (by omega) hhi
      · rw [if_neg h3] at h
        by_cases h4 : (lo + hi) / 2 = 0
        · have hge := polyB_mono (a := a) (q := q) (by omega : (lo + hi) / 2 ≤ b)
          omega
        · have h4b : ((lo + hi) / 2 == 0) = false := beq_false_of_ne h4
          rw [h4b] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          by_cases hb : (lo + hi) / 2 ≤ b
          · have hge := polyB_mono (a := a) (q := q) hb
            omega
          · exact noRoot_sound a q target fuel lo ((lo + hi) / 2 - 1) h b hlo (by omega)

private def checkQ (a : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let q := 2 * k + 1
    let ok :=
      if decide (3 ≤ q ∧ 2 ^ a < 3 * q ^ 2 ∧ q < 2 ^ (a - 1)) then
        noRoot a q (2 ^ a * q ^ 2) 0 q 10
      else true
    ok && checkQ a k

private lemma checkQ_sound (a : ℕ) :
    ∀ n, checkQ a n = true →
      ∀ k < n,
        let q := 2 * k + 1
        3 ≤ q → 2 ^ a < 3 * q ^ 2 → q < 2 ^ (a - 1) →
        ∀ b ≤ q, polyB a q b ≠ 2 ^ a * q ^ 2
  | 0, _, _, hk, _, _, _, _, _ => by omega
  | n + 1, h, k, hk, h3, hlt1, hlt2, b, hbq => by
    simp only [checkQ, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hklt | rfl
    · exact checkQ_sound a n h.2 k hklt h3 hlt1 hlt2 b hbq
    · have h1 := h.1
      have hcond : decide (3 ≤ 2 * k + 1 ∧ 2 ^ a < 3 * (2 * k + 1) ^ 2 ∧
          2 * k + 1 < 2 ^ (a - 1)) = true :=
        decide_eq_true ⟨h3, hlt1, hlt2⟩
      rw [if_pos hcond] at h1
      exact noRoot_sound a (2 * k + 1) (2 ^ a * (2 * k + 1) ^ 2) 10 0 (2 * k + 1) h1 b
        (Nat.zero_le b) hbq

private def checkAll : Bool :=
  [4, 6, 8, 10, 12, 14, 16, 18].all (fun a => checkQ a 150)

private theorem checkAll_true : checkAll = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a384537_R1_H2_R1_H1_R1.H1 := by
  intro q a b c hq300 hqPrime h2q ha2 haq haEven hnot hDb hDc hbc hmaxb hlenB hlenC hEqB hEqC hSize ha4 hqlt hb4 hc4
  have hbq : b ≤ q := by
    by_contra hlt
    have hqltb : q < b := by omega
    have hle : (Nat.digits b q).length ≤ 1 :=
      (Nat.digits_length_le_iff (by omega) q).mpr (by simpa using hqltb)
    omega
  have ha19 : a < 19 := by
    by_contra hge
    have hpow : 2 ^ 19 ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (by omega)
    have hbound : 3 * q ^ 2 < 2 ^ 19 := by nlinarith
    omega
  have haMod2 : a % 2 = 0 := Nat.even_iff.mp haEven
  have ha_mem : a ∈ ([4, 6, 8, 10, 12, 14, 16, 18] : List ℕ) := by
    simp
    omega
  have hcheckQ : checkQ a 150 = true := by
    have hall := List.all_eq_true.mp checkAll_true
    exact hall a ha_mem
  have hqOdd : q % 2 = 1 := by
    rcases hqPrime.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  have hq_eq : 2 * (q / 2) + 1 = q := by omega
  have hne := checkQ_sound a 150 hcheckQ (q / 2) (by omega)
    (by omega) (by rw [hq_eq]; omega) (by rw [hq_eq]; exact hqlt) b (by omega)
  rw [hq_eq] at hne
  exact hne hEqB.symm
