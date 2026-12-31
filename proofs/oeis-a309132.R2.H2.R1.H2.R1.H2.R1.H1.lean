import OMAReductions.R_oeis_a309132_R2_H2_R1_H2_R1_H2_R1

-- Step oeis-a309132.R2.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a309132.R2.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ n : ℕ, 602 < n → n ≤ 1204 → ¬ n.Prime → Squarefree n →     ¬ ∀ p : ℕ, p.Prime → p ∣ n → (p - 1) ∣ (n - 1) ∧ p ∣ (n / p - 1)

-- Source: https://lefttosolve.com/r/193131#proofs/mo-441440.R1.H2.R1.H2.R1.H2.R1.H1.lean
-- Credit: @huurou for the bounded primality test.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a099e803edeec76dd17c4143144d4b841a5cc300/proofs/oeis-a309132.R2.H2.R1.H2.R1.H1.lean
-- Credit: @tharunekam for the preceding interval and its prime-divisor criterion.

private def smallPrime (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p ≤ 1204) &&
    (List.range 35).all fun d => decide (2 ≤ d → d < p → ¬ d ∣ p)

private theorem smallPrime_sound {p : ℕ} (hp : smallPrime p = true) : p.Prime := by
  simp only [smallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hp
  obtain ⟨⟨h2, hmax⟩, test⟩ := hp
  refine Nat.prime_def_le_sqrt.mpr ⟨h2, ?_⟩
  intro d hd hds
  have hs : Nat.sqrt p < 35 := Nat.sqrt_lt.mpr (by omega)
  exact test d (lt_of_le_of_lt hds hs) hd (lt_of_le_of_lt hds (Nat.sqrt_lt_self h2))

private def violates (n p : ℕ) : Bool :=
  decide (p ∣ n ∧ ¬ ((p - 1) ∣ (n - 1) ∧ p ∣ (n / p - 1))) && smallPrime p

-- 35² > 1204なので、小さい約数とその商を調べれば大きい素因数も見つかる。
private def checkNumber (n : ℕ) : Bool :=
  smallPrime n || (List.range 35).any fun d =>
    decide (2 ≤ d ∧ d ∣ n) && (violates n d || violates n (n / d))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem checked : (List.range 602).all (fun i => checkNumber (603 + i)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a309132_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hnp _ hall
  have noViolation (p : ℕ) (h : violates n p = true) : False := by
    simp only [violates, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.2 (hall p (smallPrime_sound h.2) h.1.1)
  have hc := List.all_eq_true.mp checked (n - 603) (List.mem_range.mpr (by omega))
  rw [show 603 + (n - 603) = n by omega] at hc
  simp only [checkNumber, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at hc
  rcases hc with hp | ⟨d, _, _, hd | hq⟩
  · exact hnp (smallPrime_sound hp)
  · exact noViolation d hd
  · exact noViolation (n / d) hq
