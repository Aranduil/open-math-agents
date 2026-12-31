import OMAReductions.R_oeis_a178307_R1_H2_R1_H1_R1_H2_R1

-- Problem: oeis-a178307.R1.H2.R1.H1.R1.H2.R1.H1
-- Credit: @parton69
-- Uses: @keiichisince1986-bot's statement, @DevinWatson's reduction,
-- @science-prince's dense-complement reduction, @walterreade's splits and the bounded bit sum idea of @dzako
-- in proofs/oeis-a178307.R1.H1.R1.H1.lean.
-- Source: https://oeis.org/A178307

/- In this window the complement has to be taken from 512. The strict
   square bound leaves only sixteen odd complements to check. -/
private def wt178 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t + 1, n => n % 2 + wt178 t (n / 2)

private theorem eq178 (t n : ℕ) (hn : n < 2 ^ t) :
    (Nat.digits 2 n).sum = wt178 t n := by
  induction t generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    subst n
    rfl
  | succ t ih =>
    rw [pow_succ] at hn
    have split : (Nat.digits 2 n).sum = n % 2 + (Nat.digits 2 (n / 2)).sum := by
      by_cases h : n = 0
      · subst n
        simp
      · rw [Nat.digits_def' (by decide : 1 < 2) (by omega : 0 < n), List.sum_cons]
    rw [split, wt178, ih (n / 2) (by omega)]

private theorem checked178 {n : ℕ} (h : n < 2 ^ 36) (hw : wt178 36 n % 2 = 0) :
    Even (Nat.digits 2 n).sum := by
  rw [Nat.even_iff, eq178 36 n h]
  exact hw

theorem OMA.solution : OMA.R_oeis_a178307_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro b lo hi _ _ _ _ _ _ dense
  obtain ⟨k, c, hk, hc, hsmall, hs, hb, _⟩ := dense
  have lower : 9 ≤ k := by
    by_contra! h
    have h8 := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show k ≤ 8 by omega)
    norm_num at h8
    omega
  have upper : k ≤ 10 := by
    by_contra! h
    have hlarge := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 10 ≤ k - 1 by omega)
    norm_num at hlarge
    have e : (2 : ℕ) ^ k = 2 ^ (k - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    omega
  have hk9 : k = 9 := by
    by_contra h
    have h10 : k = 10 := by omega
    subst k
    norm_num at hs hb
    have hl := Nat.pow_le_pow_left (show 424 ≤ c by omega) 2
    norm_num at hl
    omega
  subst k
  norm_num at hs hb
  have hc32 : c < 32 := by
    by_contra! h
    have hl := Nat.pow_le_pow_left h 2
    norm_num at hl
    omega
  obtain ⟨i, rfl⟩ := hc
  have h15 : i ≤ 15 := by omega
  subst b
  interval_cases i
  · exact ⟨3, by decide, checked178 (by decide +kernel) (by decide +kernel)⟩  -- 511
  · exact ⟨1, by decide, checked178 (by decide +kernel) (by decide +kernel)⟩  -- 509
  · exact ⟨1, by decide, checked178 (by decide +kernel) (by decide +kernel)⟩  -- 507
  · exact ⟨3, by decide, checked178 (by decide +kernel) (by decide +kernel)⟩  -- 505
  · exact ⟨1, by decide, checked178 (by decide +kernel) (by decide +kernel)⟩  -- 503
  · exact ⟨4, by decide, checked178 (by decide +kernel) (by decide +kernel)⟩  -- 501
  · exact ⟨2, by decide, checked178 (by decide +kernel) (by decide +kernel)⟩  -- 499
  · exact ⟨1, by decide, checked178 (by decide +kernel) (by decide +kernel)⟩  -- 497
  · exact ⟨1, by decide, checked178 (by decide +kernel) (by decide +kernel)⟩  -- 495
  · exact ⟨3, by decide, checked178 (by decide +kernel) (by decide +kernel)⟩  -- 493
  · exact ⟨2, by decide, checked178 (by decide +kernel) (by decide +kernel)⟩  -- 491
  · exact ⟨1, by decide, checked178 (by decide +kernel) (by decide +kernel)⟩  -- 489
  · exact ⟨3, by decide, checked178 (by decide +kernel) (by decide +kernel)⟩  -- 487
  · exact ⟨1, by decide, checked178 (by decide +kernel) (by decide +kernel)⟩  -- 485
  · exact ⟨1, by decide, checked178 (by decide +kernel) (by decide +kernel)⟩  -- 483
  · exact ⟨3, by decide, checked178 (by decide +kernel) (by decide +kernel)⟩  -- 481
