import OMAReductions.R_oeis_a082871_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Credit: @sashaMSU
-- At index n the accumulator is n! and the next test is for p = n+1.
private def wilsonScan : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | len+1, n, f => (!Nat.beq ((1+f) % ((n+1)^2)) 0) &&
      wilsonScan len (n+1) ((n+1)*f)

private lemma noHit (len n : ℕ) (h : wilsonScan len n n.factorial = true)
    (p : ℕ) (lo : n < p) (hi : p ≤ n+len) :
    ¬ p^2 ∣ 1 + (p-1).factorial := by
  induction len generalizing n with
  | zero => omega
  | succ len ih =>
    rw [wilsonScan,Bool.and_eq_true,← Nat.factorial_succ] at h
    rcases Nat.eq_or_lt_of_le lo with rfl | lt
    · intro hd
      have hz := Nat.mod_eq_zero_of_dvd hd
      change (1+n.factorial) % ((n+1)^2) = 0 at hz
      have := h.1
      simp [hz] at this
    · exact ih _ h.2 lt (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_oeis_a082871_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p lo hi _ hd
  exact (noHit 1726 1726 (by decide +kernel) p lo hi hd).elim
