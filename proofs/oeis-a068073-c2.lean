import OMAStatements.S_oeis_a068073_c2

open OMA.S_oeis_a068073_c2

private theorem jstep (m : ℕ) :
    a001045 (2*m+1) = 2*a001045 (2*m)+1 ∧
    a001045 (2*m+2) = 4*a001045 (2*m)+1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h₁ : a001045 (2*m+3) = a001045 (2*m+2) + 2*a001045 (2*m+1) :=
      a001045.eq_3 (2*m+1)
    have h₂ : a001045 (2*m+4) = a001045 (2*m+3) + 2*a001045 (2*m+2) :=
      a001045.eq_3 (2*m+2)
    rw [show 2*(m+1)+1 = 2*m+3 by omega,
      show 2*(m+1) = 2*m+2 by omega,
      show 2*m+2+2 = 2*m+4 by omega]
    exact ⟨by omega, by omega⟩

private theorem ones_bit (n b : ℕ) (hb : b < 2) :
    a000120 (2*n+b) = a000120 n + b := by
  by_cases h : 2*n+b = 0
  · have hn : n = 0 := by omega
    have hb' : b = 0 := by omega
    simp [hn, hb', a000120]
  · have hd : (2*n+b) / 2 = n := by omega
    have hm : (2*n+b) % 2 = b := by omega
    unfold a000120
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 2) h, hd, hm]
    interval_cases b <;> simp [List.count_cons] <;> omega

private theorem ones_j_even (m : ℕ) : a000120 (a001045 (2*m)) = m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+2 by omega, (jstep m).2]
    rw [show 4*a001045 (2*m)+1 = 2*(2*a001045 (2*m)+0)+1 by omega,
      ones_bit _ _ (by decide), ones_bit _ _ (by decide), ih]

private theorem ones_j (n : ℕ) : a000120 (a001045 (n+1)) = n/2+1 := by
  by_cases h : n % 2 = 0
  · rw [show n+1 = 2*(n/2)+1 by omega, (jstep (n/2)).1,
      ones_bit _ _ (by decide), ones_j_even]
  · rw [show n+1 = 2*(n/2+1) by omega, ones_j_even]

private theorem j_odd (n : ℕ) : a001045 (n+1) % 2 = 1 := by
  by_cases h : n % 2 = 0
  · rw [show n+1 = 2*(n/2)+1 by omega, (jstep (n/2)).1]
    omega
  · rw [show n+1 = 2*(n/2)+2 by omega, (jstep (n/2)).2]
    omega

private theorem ones_pos (n : ℕ) : 0 < a000120 (n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have he : n+1 = 2*((n+1)/2) + (n+1)%2 := by omega
    have hb : a000120 (n+1) = a000120 ((n+1)/2) + (n+1)%2 := by
      simpa only [← he] using ones_bit ((n+1)/2) ((n+1)%2) (by omega)
    by_cases h : (n+1)%2 = 0
    · have hp : 0 < (n+1)/2 := by omega
      have hi := ih ((n+1)/2-1) (by omega)
      rw [show (n+1)/2-1+1 = (n+1)/2 by omega] at hi
      omega
    · omega

private theorem neg_pow_mod (m : ℕ) : (-1 : ℂ)^m = (-1 : ℂ)^(m%2) := by
  conv_lhs => rw [show m = 2*(m/2)+m%2 by omega, pow_add, pow_mul]
  norm_num

private theorem term_succ (n : ℕ) :
    Complex.exp (Complex.I * Real.pi *
      ((a000120 (a001045 (n+1)) : ℂ) - (a001045 (a000120 (n+1)) : ℂ))) =
      (-1 : ℂ)^(n/2%2) := by
  have h := ones_pos n
  have hp := j_odd (a000120 (n+1)-1)
  rw [show a000120 (n+1)-1+1 = a000120 (n+1) by omega] at hp
  rw [mul_sub, Complex.exp_sub]
  rw [mul_comm (Complex.I * (Real.pi : ℂ)), Complex.exp_nat_mul,
    mul_comm (Complex.I * (Real.pi : ℂ)), Complex.exp_nat_mul,
    mul_comm Complex.I, Complex.exp_pi_mul_I, ones_j]
  rw [neg_pow_mod (a001045 (a000120 (n+1))), hp, pow_one, pow_succ, neg_pow_mod (n/2)]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a068073_c2.main := by
  intro n
  induction n with
  | zero =>
    simp [a, a000120, a001045, Finset.sum_range_succ]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, term_succ]
    unfold a
    have hm : n % 4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases hh : n % 4 <;>
      (rw [show (n+1)%4 = (n%4+1)%4 by omega, hh,
        show n/2%2 = n%4/2 by omega, hh] <;> norm_num)
