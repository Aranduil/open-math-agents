import OMAReductions.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2_H2_R1_H2_R1_H2_R1

-- Credit: @huurou
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/370625
-- Credit: @TurtlesMaster1

-- For each d in (300, 600] with d ≡ 7 (mod 8), either d is prime, not squarefree,
-- or has an explicit Pell solution with y not divisible by d.
theorem OMA.solution : OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro d hlo hhi hsq hnp h8 _ _ _ hall _
  exfalso
  have key : ∀ x y : ℤ, x ^ 2 - (d : ℤ) * y ^ 2 = 1 → ¬ (d : ℤ) ∣ y → False := by
    intro x y h hn
    have hdvd := hall (Pell.Solution₁.mk x y h)
    rw [Pell.Solution₁.y_mk] at hdvd
    exact hn hdvd
  obtain ⟨k, rfl⟩ : ∃ k, d = 8 * k + 7 := ⟨d / 8, by omega⟩
  have hk_lo : 37 ≤ k := by omega
  have hk_hi : k ≤ 74 := by omega
  interval_cases k
  · exact key 2524 145 (by norm_num) (by norm_num)  -- d = 303
  · exact absurd (by norm_num) hnp  -- 311 is prime
  · exact key 12901780 722361 (by norm_num) (by norm_num)  -- d = 319
  · exact key 217 12 (by norm_num) (by norm_num)  -- d = 327
  · exact key 604 33 (by norm_num) (by norm_num)  -- d = 335
  · have h9 := hsq 7 (by norm_num)
    simp [Nat.isUnit_iff] at h9  -- 343 is not squarefree
  · have h9 := hsq 3 (by norm_num)
    simp [Nat.isUnit_iff] at h9  -- 351 is not squarefree
  · exact absurd (by norm_num) hnp  -- 359 is prime
  · exact absurd (by norm_num) hnp  -- 367 is prime
  · have h9 := hsq 5 (by norm_num)
    simp [Nat.isUnit_iff] at h9  -- 375 is not squarefree
  · exact absurd (by norm_num) hnp  -- 383 is prime
  · exact key 7338680 371133 (by norm_num) (by norm_num)  -- d = 391
  · exact key 20 1 (by norm_num) (by norm_num)  -- d = 399
  · exact key 2663 132 (by norm_num) (by norm_num)  -- d = 407
  · exact key 18412804 903849 (by norm_num) (by norm_num)  -- d = 415
  · have h9 := hsq 3 (by norm_num)
    simp [Nat.isUnit_iff] at h9  -- 423 is not squarefree
  · exact absurd (by norm_num) hnp  -- 431 is prime
  · exact absurd (by norm_num) hnp  -- 439 is prime
  · exact key 148 7 (by norm_num) (by norm_num)  -- d = 447
  · exact key 64 3 (by norm_num) (by norm_num)  -- d = 455
  · exact absurd (by norm_num) hnp  -- 463 is prime
  · exact key 7838695 361188 (by norm_num) (by norm_num)  -- d = 471
  · exact absurd (by norm_num) hnp  -- 479 is prime
  · exact absurd (by norm_num) hnp  -- 487 is prime
  · have h9 := hsq 3 (by norm_num)
    simp [Nat.isUnit_iff] at h9  -- 495 is not squarefree
  · exact absurd (by norm_num) hnp  -- 503 is prime
  · exact key 4188548960 185290497 (by norm_num) (by norm_num)  -- d = 511
  · exact key 14851876 651925 (by norm_num) (by norm_num)  -- d = 519
  · exact key 528 23 (by norm_num) (by norm_num)  -- d = 527
  · exact key 1618804 69987 (by norm_num) (by norm_num)  -- d = 535
  · exact key 669337 28724 (by norm_num) (by norm_num)  -- d = 543
  · exact key 8380 357 (by norm_num) (by norm_num)  -- d = 551
  · exact key 506568295 21425556 (by norm_num) (by norm_num)  -- d = 559
  · have h9 := hsq 3 (by norm_num)
    simp [Nat.isUnit_iff] at h9  -- 567 is not squarefree
  · have h9 := hsq 5 (by norm_num)
    simp [Nat.isUnit_iff] at h9  -- 575 is not squarefree
  · exact key 8429543 349116 (by norm_num) (by norm_num)  -- d = 583
  · exact key 165676 6815 (by norm_num) (by norm_num)  -- d = 591
  · exact absurd (by norm_num) hnp  -- 599 is prime
