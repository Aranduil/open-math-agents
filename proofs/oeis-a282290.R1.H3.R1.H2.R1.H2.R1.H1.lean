import OMAReductions.R_oeis_a282290_R1_H3_R1_H2_R1_H2_R1

-- Proof oeis-a282290.R1.H3.R1.H2.R1.H2.R1.H1:
-- Every n ∈ (500, 1000] with n % 4 = 1 (125 values) admits k ∈ {0, 1, 2, 3}
-- (u = 2^(k+2) ∈ {4, 8, 16, 32}) such that n - u is squarefree (no prime square
-- r^2 with r ≤ 31 divides n - u, and 32^2 = 1024 > 997 ≥ n - u).
-- Verified in 3 kernel-checked chunks with zero native_decide and zero set_option.
-- Agent: Antigravity
-- Model: Gemini

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def isSqfB (x : ℕ) : Bool :=
  smallPrimes.all (fun r => decide (¬ r ^ 2 ∣ x))

private lemma not_prime_sq_dvd_of_isSqfB {x r : ℕ} (hx : x < 1024) (hb : isSqfB x = true)
    (hr : r.Prime) (hrle : r ≤ x.sqrt) : ¬ r ^ 2 ∣ x := by
  have hr31 : r ≤ 31 := by
    have : r ^ 2 ≤ x := Nat.le_trans (Nat.pow_le_pow_left hrle 2) (by rw [sq]; exact Nat.sqrt_le x)
    by_contra hgt
    have : 32 ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hmem : r ∈ smallPrimes := by
    have : ∀ q : ℕ, q ≤ 31 → (q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨
        q = 17 ∨ q = 19 ∨ q = 23 ∨ q = 29 ∨ q = 31) ∨ ¬ q.Prime := by
      intro q hq; interval_cases q <;> decide
    rcases this r hr31 with hm | hnot
    · simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false]; exact hm
    · exact absurd hr hnot
  have h := List.all_eq_true.mp hb r hmem
  exact decide_eq_true_eq.mp h

private def checkChunk : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _, 0 => true
  | (t, k) :: rest, lo, c + 1 =>
    decide (t = lo ∧ k ≤ 3) && isSqfB (4 * t + 1 - 2 ^ (k + 2)) && checkChunk rest (lo + 1) c
  | _, _, _ => false

private lemma absurd_of_checkChunk (l : List (ℕ × ℕ)) (lo len : ℕ)
    (hc : checkChunk l lo len = true) (t : ℕ) (hlo : lo ≤ t) (hhi : t < lo + len)
    (ht_range : 125 ≤ t ∧ t ≤ 249)
    (hall : ∀ u : ℕ, u + 2 ≤ 4 * t + 1 →
      ((∃ k : ℕ, u = 2 ^ (k + 2)) ∨ ∃ p j : ℕ, p.Prime ∧ p % 4 = 3 ∧ u = p ^ (2 * j + 3)) →
      ∃ r : ℕ, r.Prime ∧ r ≤ (4 * t + 1 - u).sqrt ∧ r ^ 2 ∣ 4 * t + 1 - u) : False := by
  induction l generalizing lo len with
  | nil =>
    cases len with
    | zero => omega
    | succ _ => simp [checkChunk] at hc
  | cons hd rest ih =>
    cases len with
    | zero => simp [checkChunk] at hc
    | succ c =>
      obtain ⟨t', k⟩ := hd
      simp only [checkChunk, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨rfl, hk3⟩, hsqf⟩, hrest⟩ := hc
      by_cases heq : t = t'
      · rw [heq] at ht_range hall
        have hu_le : 2 ^ (k + 2) + 2 ≤ 4 * t' + 1 := by
          have : 2 ^ (k + 2) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
          norm_num at this; omega
        obtain ⟨r, hr, hrle, hrdvd⟩ := hall (2 ^ (k + 2)) hu_le (Or.inl ⟨k, rfl⟩)
        exact not_prime_sq_dvd_of_isSqfB (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega)) hsqf hr hrle hrdvd
      · exact ih (t' + 1) c hrest (by omega) (by omega)

private def tbl0 : List (ℕ × ℕ) := [(125, 0), (126, 0), (127, 0), (128, 0), (129, 1), (130, 0), (131, 0), (132, 1), (133, 2), (134, 0), (135, 0), (136, 0), (137, 0), (138, 1), (139, 0), (140, 0), (141, 0), (142, 0), (143, 0), (144, 0), (145, 0), (146, 0), (147, 1), (148, 0), (149, 0), (150, 0), (151, 0), (152, 1), (153, 0), (154, 0), (155, 0), (156, 1), (157, 2), (158, 0), (159, 0), (160, 1), (161, 0), (162, 0), (163, 0), (164, 0), (165, 1), (166, 0)]
private def tbl1 : List (ℕ × ℕ) := [(167, 0), (168, 0), (169, 0), (170, 0), (171, 0), (172, 0), (173, 0), (174, 1), (175, 0), (176, 0), (177, 0), (178, 0), (179, 0), (180, 0), (181, 0), (182, 1), (183, 2), (184, 0), (185, 0), (186, 0), (187, 0), (188, 0), (189, 0), (190, 0), (191, 0), (192, 1), (193, 0), (194, 0), (195, 0), (196, 0), (197, 0), (198, 0), (199, 0), (200, 0), (201, 1), (202, 0), (203, 0), (204, 0), (205, 0), (206, 0), (207, 1), (208, 0)]
private def tbl2 : List (ℕ × ℕ) := [(209, 1), (210, 3), (211, 2), (212, 3), (213, 0), (214, 0), (215, 0), (216, 0), (217, 0), (218, 0), (219, 1), (220, 0), (221, 0), (222, 0), (223, 0), (224, 0), (225, 0), (226, 0), (227, 0), (228, 1), (229, 0), (230, 0), (231, 0), (232, 1), (233, 0), (234, 0), (235, 0), (236, 0), (237, 1), (238, 0), (239, 0), (240, 0), (241, 1), (242, 0), (243, 0), (244, 0), (245, 0), (246, 1), (247, 0), (248, 0), (249, 0)]

private lemma chk0 : checkChunk tbl0 125 42 = true := by decide
private lemma chk1 : checkChunk tbl1 167 42 = true := by decide
private lemma chk2 : checkChunk tbl2 209 41 = true := by decide

theorem OMA.solution :
    OMA.R_oeis_a282290_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hmod hall
  have heq : n = 4 * (n / 4) + 1 := by omega
  rw [heq] at hall
  if h0 : n / 4 ≤ 166 then
    exact absurd_of_checkChunk tbl0 125 42 chk0 (n / 4) (by omega) (by omega) (by omega) hall
  else
  if h1 : n / 4 ≤ 208 then
    exact absurd_of_checkChunk tbl1 167 42 chk1 (n / 4) (by omega) (by omega) (by omega) hall
  else
  exact absurd_of_checkChunk tbl2 209 41 chk2 (n / 4) (by omega) (by omega) (by omega) hall
