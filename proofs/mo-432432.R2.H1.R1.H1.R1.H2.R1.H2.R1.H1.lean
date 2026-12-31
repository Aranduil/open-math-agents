import OMAReductions.R_mo_432432_R2_H1_R1_H1_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

/-
Each prime factor costs at least a factor of two in N and divides one
copy of L!. Thus a single divisibility test rules out L-smooth numbers.
-/
private theorem smooth_dvd {L t N : ℕ} (pos : 0 < N) (small : N < 2 ^ t)
    (smooth : ∀ q : ℕ, q.Prime → q ∣ N → q ≤ L) : N ∣ L.factorial ^ t := by
  induction t generalizing N with
  | zero => simp only [pow_zero] at small; omega
  | succ t ih =>
    by_cases h : N = 1
    · rw [h]
      exact one_dvd _
    have hp := Nat.minFac_prime h
    have hdiv := Nat.minFac_dvd N
    obtain ⟨r, hr⟩ := hdiv
    have rp : 0 < r := by
      by_contra! bad
      rw [hr, show r = 0 by omega, mul_zero] at pos
      omega
    have rd : r ∣ N := ⟨N.minFac, hr.trans (Nat.mul_comm _ _)⟩
    have rb : r < 2 ^ t := by
      have h2 := Nat.mul_le_mul_right r hp.two_le
      rw [pow_succ] at small
      omega
    have rs := ih rp rb (fun q hq hqr => smooth q hq (dvd_trans hqr rd))
    have fs := hp.dvd_factorial.mpr (smooth _ hp (Nat.minFac_dvd N))
    rw [hr, pow_succ']
    exact Nat.mul_dvd_mul fs rs

private theorem notSmooth : ∀ i : Fin 600,
    let z := i.val + 601
    ¬ (z ^ 2 + 1 - z ∣ (Nat.factorial 17) ^ 21) := by
  decide +kernel

theorem OMA.solution : OMA.R_mo_432432_R2_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z d _ _ M lo hi _ hd _ _ _ _ eqn _ smooth
  have bd : z ^ 2 ≤ 1200 ^ 2 := Nat.pow_le_pow_left hi _
  have pos : 0 < M * d := by nlinarith
  have mb : M ≤ M * d := by rcases hd with h | h <;> rw [h] <;> omega
  have sm : ∀ q : ℕ, q.Prime → q ∣ M * d → q ≤ 17 := by
    intro q hq dvd
    rcases hq.dvd_mul.mp dvd with hm | h
    · by_contra! large
      have lower := Nat.pow_le_pow_left (show 18 ≤ q by omega) 5
      have upper := smooth q hq hm
      omega
    · have := Nat.le_of_dvd (show 0 < d by omega) h
      omega
  have test := notSmooth ⟨z - 601, by omega⟩
  dsimp only at test
  rw [Nat.sub_add_cancel (show 601 ≤ z by omega), ← eqn, Nat.add_sub_cancel] at test
  exact (test (smooth_dvd pos (by omega) sm)).elim
