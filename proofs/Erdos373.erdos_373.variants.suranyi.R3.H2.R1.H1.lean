import OMAReductions.R_Erdos373_erdos_373_variants_suranyi_R3_H2_R1

open scoped Nat

private theorem exists_prime_close (n : ℕ) (hlo : 9 ≤ n) (hhi : n ≤ 300) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ n ≤ p + 13 := by
  by_cases h_7 : n ≤ 18
  · exact ⟨7, by norm_num, by omega, by omega⟩
  by_cases h_19 : n ≤ 30
  · exact ⟨19, by norm_num, by omega, by omega⟩
  by_cases h_31 : n ≤ 42
  · exact ⟨31, by norm_num, by omega, by omega⟩
  by_cases h_43 : n ≤ 52
  · exact ⟨43, by norm_num, by omega, by omega⟩
  by_cases h_53 : n ≤ 66
  · exact ⟨53, by norm_num, by omega, by omega⟩
  by_cases h_67 : n ≤ 78
  · exact ⟨67, by norm_num, by omega, by omega⟩
  by_cases h_79 : n ≤ 88
  · exact ⟨79, by norm_num, by omega, by omega⟩
  by_cases h_89 : n ≤ 102
  · exact ⟨89, by norm_num, by omega, by omega⟩
  by_cases h_103 : n ≤ 112
  · exact ⟨103, by norm_num, by omega, by omega⟩
  by_cases h_113 : n ≤ 126
  · exact ⟨113, by norm_num, by omega, by omega⟩
  by_cases h_127 : n ≤ 138
  · exact ⟨127, by norm_num, by omega, by omega⟩
  by_cases h_139 : n ≤ 150
  · exact ⟨139, by norm_num, by omega, by omega⟩
  by_cases h_151 : n ≤ 162
  · exact ⟨151, by norm_num, by omega, by omega⟩
  by_cases h_163 : n ≤ 172
  · exact ⟨163, by norm_num, by omega, by omega⟩
  by_cases h_173 : n ≤ 180
  · exact ⟨173, by norm_num, by omega, by omega⟩
  by_cases h_181 : n ≤ 192
  · exact ⟨181, by norm_num, by omega, by omega⟩
  by_cases h_193 : n ≤ 198
  · exact ⟨193, by norm_num, by omega, by omega⟩
  by_cases h_199 : n ≤ 210
  · exact ⟨199, by norm_num, by omega, by omega⟩
  by_cases h_211 : n ≤ 222
  · exact ⟨211, by norm_num, by omega, by omega⟩
  by_cases h_223 : n ≤ 232
  · exact ⟨223, by norm_num, by omega, by omega⟩
  by_cases h_233 : n ≤ 240
  · exact ⟨233, by norm_num, by omega, by omega⟩
  by_cases h_241 : n ≤ 250
  · exact ⟨241, by norm_num, by omega, by omega⟩
  by_cases h_251 : n ≤ 262
  · exact ⟨251, by norm_num, by omega, by omega⟩
  by_cases h_263 : n ≤ 276
  · exact ⟨263, by norm_num, by omega, by omega⟩
  by_cases h_277 : n ≤ 282
  · exact ⟨277, by norm_num, by omega, by omega⟩
  by_cases h_283 : n ≤ 292
  · exact ⟨283, by norm_num, by omega, by omega⟩
  by_cases h_293 : n ≤ 300
  · exact ⟨293, by norm_num, by omega, by omega⟩
  omega

private lemma descFact_eq_div (n a : ℕ) (ha : a ≤ n) : n ! = a ! * (n.descFactorial (n - a)) := by
  have h := Nat.factorial_mul_descFactorial (Nat.sub_le n a)
  rw [Nat.sub_sub_self ha] at h
  exact h.symm

private lemma descFact_mono_n {n₁ n₂ k : ℕ} (h : n₁ ≤ n₂) :
    n₁.descFactorial k ≤ n₂.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Nat.descFactorial_succ]
    exact Nat.mul_le_mul (by omega) ih

private lemma descFact_lt_of_lt {n₁ n₂ k : ℕ} (hk : 1 ≤ k) (h1 : k ≤ n₁) (hlt : n₁ < n₂) :
    n₁.descFactorial k < n₂.descFactorial k := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [Nat.descFactorial_succ]
    cases k with
    | zero => simp; omega
    | succ k =>
      have hpos1 : 0 < n₁ - (k + 1) := by omega
      have hlt_right : n₁.descFactorial (k + 1) < n₂.descFactorial (k + 1) := ih (by omega) (by omega)
      calc (n₁ - (k + 1)) * n₁.descFactorial (k + 1)
          < (n₁ - (k + 1)) * n₂.descFactorial (k + 1) := Nat.mul_lt_mul_of_pos_left hlt_right hpos1
        _ ≤ (n₂ - (k + 1)) * n₂.descFactorial (k + 1) := Nat.mul_le_mul_right _ (by omega)

private def brackets : List (ℕ × ℕ × ℕ) := [
  (2, 7, 71),
  (2, 8, 201),
  (3, 7, 18),
  (3, 8, 35),
  (3, 9, 72),
  (3, 10, 154),
  (4, 7, 10),
  (4, 8, 15),
  (4, 9, 26),
  (4, 10, 45),
  (4, 11, 80),
  (4, 12, 149),
  (4, 13, 282),
  (5, 7, 7),
  (5, 8, 10),
  (5, 9, 15),
  (5, 10, 22),
  (5, 11, 35),
  (5, 12, 56),
  (5, 13, 92),
  (5, 14, 156),
  (5, 15, 267),
  (6, 7, 7),
  (6, 8, 8),
  (6, 9, 11),
  (6, 10, 15),
  (6, 11, 21),
  (6, 12, 30),
  (6, 13, 45),
  (6, 14, 69),
  (6, 15, 107),
  (6, 16, 168),
  (6, 17, 268),
  (7, 7, 7),
  (7, 8, 8),
  (7, 9, 9),
  (7, 10, 11),
  (7, 11, 15),
  (7, 12, 20),
  (7, 13, 28),
  (7, 14, 39),
  (7, 15, 56),
  (7, 16, 82),
  (7, 17, 122),
  (7, 18, 184),
  (7, 19, 278),
  (8, 8, 8),
  (8, 9, 9),
  (8, 10, 10),
  (8, 11, 12),
  (8, 12, 15),
  (8, 13, 20),
  (8, 14, 26),
  (8, 15, 36),
  (8, 16, 49),
  (8, 17, 69),
  (8, 18, 98),
  (8, 19, 140),
  (8, 20, 202),
  (8, 21, 294),
  (9, 9, 9),
  (9, 10, 10),
  (9, 11, 11),
  (9, 12, 13),
  (9, 13, 16),
  (9, 14, 20),
  (9, 15, 26),
  (9, 16, 34),
  (9, 17, 45),
  (9, 18, 61),
  (9, 19, 83),
  (9, 20, 114),
  (9, 21, 158),
  (9, 22, 222),
  (10, 10, 10),
  (10, 11, 11),
  (10, 12, 12),
  (10, 13, 14),
  (10, 14, 17),
  (10, 15, 21),
  (10, 16, 26),
  (10, 17, 33),
  (10, 18, 42),
  (10, 19, 55),
  (10, 20, 73),
  (10, 21, 98),
  (10, 22, 131),
  (10, 23, 178),
  (10, 24, 243),
  (11, 11, 11),
  (11, 12, 12),
  (11, 13, 13),
  (11, 14, 15),
  (11, 15, 18),
  (11, 16, 21),
  (11, 17, 26),
  (11, 18, 32),
  (11, 19, 40),
  (11, 20, 52),
  (11, 21, 66),
  (11, 22, 87),
  (11, 23, 114),
  (11, 24, 150),
  (11, 25, 200),
  (11, 26, 267),
  (12, 12, 12),
  (12, 13, 13),
  (12, 14, 14),
  (12, 15, 16),
  (12, 16, 18),
  (12, 17, 22),
  (12, 18, 26),
  (12, 19, 32),
  (12, 20, 39),
  (12, 21, 49),
  (12, 22, 62),
  (12, 23, 79),
  (12, 24, 101),
  (12, 25, 131),
  (12, 26, 170),
  (12, 27, 222),
  (12, 28, 291),
  (13, 13, 13),
  (13, 14, 14),
  (13, 15, 15),
  (13, 16, 17),
  (13, 17, 19),
  (13, 18, 22),
  (13, 19, 26),
  (13, 20, 32),
  (13, 21, 39),
  (13, 22, 47),
  (13, 23, 59),
  (13, 24, 73),
  (13, 25, 92),
  (13, 26, 117),
  (13, 27, 149),
  (13, 28, 191),
  (13, 29, 246)
]

private def hasBracket (k b : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => Nat.descFactorial 300 k < b ! || b ! < k.descFactorial k
  | (k', b', lo) :: ts =>
    if k' == k && b' == b then
      (k ≤ lo && (lo.descFactorial k < b ! || (lo.descFactorial k == b ! && lo < b + k)) && b ! < (lo + 1).descFactorial k)
    else hasBracket k b ts

private lemma hasBracket_sound (k b : ℕ) (ts : List (ℕ × ℕ × ℕ)) (h : hasBracket k b ts = true) :
    Nat.descFactorial 300 k < b ! ∨ b ! < k.descFactorial k ∨
    ∃ lo : ℕ, k ≤ lo ∧ (lo.descFactorial k < b ! ∨ (lo.descFactorial k = b ! ∧ lo < b + k)) ∧ b ! < (lo + 1).descFactorial k := by
  induction ts with
  | nil =>
    simp only [hasBracket, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  | cons t ts ih =>
    rcases t with ⟨k', b', lo⟩
    simp only [hasBracket] at h
    split_ifs at h with heq
    · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at heq h
      exact Or.inr (Or.inr ⟨lo, h.1.1, h.1.2, h.2⟩)
    · exact ih h

private def checkRangeB (k b : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 => hasBracket k b brackets && checkRangeB k (b + 1) fuel

private lemma checkRangeB_sound (k b fuel : ℕ) (h : checkRangeB k b fuel = true) :
    ∀ b', b ≤ b' → b' < b + fuel →
      Nat.descFactorial 300 k < b' ! ∨ b' ! < k.descFactorial k ∨
      ∃ lo : ℕ, k ≤ lo ∧ (lo.descFactorial k < b' ! ∨ (lo.descFactorial k = b' ! ∧ lo < b' + k)) ∧ b' ! < (lo + 1).descFactorial k := by
  induction fuel generalizing b with
  | zero => intro b' h1 h2; omega
  | succ fuel ih =>
    simp only [checkRangeB, Bool.and_eq_true] at h
    intro b' h1 h2
    by_cases hb : b' = b
    · subst hb; exact hasBracket_sound k b' brackets h.1
    · exact ih (b + 1) h.2 b' (by omega) (by omega)

private def checkRangeK (k : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 => checkRangeB k 7 24 && checkRangeK (k + 1) fuel

private lemma checkRangeK_sound (k fuel : ℕ) (h : checkRangeK k fuel = true) :
    ∀ k' b', k ≤ k' → k' < k + fuel → 7 ≤ b' → b' < 31 →
      Nat.descFactorial 300 k' < b' ! ∨ b' ! < k'.descFactorial k' ∨
      ∃ lo : ℕ, k' ≤ lo ∧ (lo.descFactorial k' < b' ! ∨ (lo.descFactorial k' = b' ! ∧ lo < b' + k')) ∧ b' ! < (lo + 1).descFactorial k' := by
  induction fuel generalizing k with
  | zero => intro k' b' h1 h2; omega
  | succ fuel ih =>
    simp only [checkRangeK, Bool.and_eq_true] at h
    intro k' b' h1 h2 h3 h4
    by_cases hk : k' = k
    · subst hk; exact checkRangeB_sound k' 7 24 h.1 b' h3 (by omega)
    · exact ih (k + 1) h.2 k' b' (by omega) (by omega) h3 h4

theorem OMA.solution : OMA.R_Erdos373_erdos_373_variants_suranyi_R3_H2_R1.H1 := by
  have hok : checkRangeK 2 12 = true := by decide +kernel
  have htop : Nat.descFactorial 300 13 < 30 ! := by decide +kernel
  intro n a b hhi hn1 ha1 hb1 hba han hb7 heq
  have han_lt : a < n := by
    by_contra hge
    have hle : n ! ≤ a ! := Nat.factorial_le (by omega)
    have hb_ge : 2 ≤ b ! := by have := Nat.factorial_le hb7; norm_num at this; omega
    have ha_pos : 0 < a ! := Nat.factorial_pos a
    nlinarith
  have hge2 : a + 2 ≤ n := by omega
  have hn9 : 9 ≤ n := by omega
  obtain ⟨p, hpp, hpn, hclose⟩ := exists_prime_close n hn9 hhi
  have hpdvd : p ∣ n ! := Nat.dvd_factorial hpp.pos hpn
  rw [heq] at hpdvd
  have hpa : p ≤ a := by
    rcases hpp.dvd_mul.mp hpdvd with h1 | h2
    · exact (Nat.Prime.dvd_factorial hpp).mp h1
    · exact le_trans ((Nat.Prime.dvd_factorial hpp).mp h2) hba
  set k := n - a
  have hk2 : 2 ≤ k := by omega
  have hk13 : k ≤ 13 := by omega
  have hdesc_eq : n.descFactorial k = b ! := by
    have h1 := descFact_eq_div n a (by omega)
    have hpos : 0 < a ! := Nat.factorial_pos a
    exact Nat.eq_of_mul_eq_mul_left hpos (by rw [← h1, heq])
  have hdesc_le : n.descFactorial k ≤ Nat.descFactorial 300 k := descFact_mono_n hhi
  have hdesc_ge : k.descFactorial k ≤ n.descFactorial k := descFact_mono_n (by omega)
  have hb_lt : b < 31 := by
    by_contra hge
    have hbf : 30 ! ≤ b ! := Nat.factorial_le (by omega)
    have hdk : Nat.descFactorial 300 k ≤ Nat.descFactorial 300 13 := by
      clear hok hdesc_eq hdesc_le hdesc_ge hbf
      interval_cases k <;> decide +kernel
    omega
  rcases checkRangeK_sound 2 12 hok k b hk2 (by omega) hb7 hb_lt with hbig | hsmall | ⟨lo, hklo, hlo, hup⟩
  · omega
  · omega
  · rcases hlo with hlt | ⟨heqlo, hlt_bk⟩
    · by_cases hnlo : n ≤ lo
      · have := descFact_mono_n (k := k) hnlo; omega
      · have := descFact_mono_n (k := k) (show lo + 1 ≤ n by omega); omega
    · by_cases hnlt : n < lo
      · have := descFact_lt_of_lt (by omega : 1 ≤ k) (by omega : k ≤ n) hnlt; omega
      · by_cases hneq : n = lo
        · omega
        · have := descFact_mono_n (k := k) (show lo + 1 ≤ n by omega); omega
