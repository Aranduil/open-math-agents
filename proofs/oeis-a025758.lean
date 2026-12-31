import OMAStatements.S_oeis_a025758

open PowerSeries OMA.S_oeis_a025758

private noncomputable def u (r : ℚ) (n : ℕ) : ℚ := Ring.choose r n * (-25 : ℚ) ^ n
private noncomputable def d (n : ℕ) : ℚ :=
  -64 * u (1/5) n + 16 * u (2/5) n - 4 * u (3/5) n + u (4/5) n

private lemma root_pow (n : ℕ) : T ^ n = H ((n : ℚ) / 5) := by
  induction n with
  | zero => simp [H]
  | succ n ih =>
    rw [pow_succ, ih, T, Nat.cast_succ, add_div]
    simp [H, binomialSeries_add]

-- Multiplication by the conjugate polynomial reduces the denominator to a linear one.
private lemma coeff_step (n : ℕ) : 205 * a (n+1) - 5 * a n = d (n+1) := by
  have t : T ^ 5 = 1 - 25 * X := by
    rw [root_pow, show ((5 : ℕ) : ℚ) / 5 = ↑(1 : ℕ) by norm_num, H, binomialSeries_nat]
    simp [map_ofNat]
    ring
  have g : (4 + T) * G = 5 := by
    rw [G, mul_left_comm, PowerSeries.mul_inv_cancel, mul_one]
    have ht : constantCoeff T = 1 := by simp [T, H, ← coeff_zero_eq_constantCoeff_apply]
    rw [map_add, ht, map_ofNat]
    norm_num
  have e : (205 - 5 * X) * G = 256 - 64 * T + 16 * T ^ 2 - 4 * T ^ 3 + T ^ 4 := by
    apply mul_left_cancel₀ (a := 5) (by
      intro h
      have := congrArg constantCoeff h
      norm_num [map_ofNat] at this)
    linear_combination (256 - 64 * T + 16 * T ^ 2 - 4 * T ^ 3 + T ^ 4) * g - G * t
  have h := congrArg (coeff (n+1)) e
  rw [root_pow 2, root_pow 3, root_pow 4] at h
  simp [sub_mul, mul_assoc, ← map_ofNat (C (R := ℚ)), coeff_succ_X_mul, T, H, -one_div] at h
  unfold a d u
  linear_combination h

theorem OMA.solution : type_of% @OMA.S_oeis_a025758.main := by
  rintro (_ | _ | _ | _ | _ | m) hn <;> try omega
  have step (r : ℚ) (j : ℕ) :
      (j + 1 : ℚ) * u r (j+1) = (25*j - 25*r) * u r j := by
    have := Ring.choose_smul_choose r (Nat.le_succ j)
    simp [u, pow_succ] at *
    grind
  -- Each of the four binomial series contributes four consecutive steps.
  have b (r : ℚ) := And.intro (step r (m+1)) (And.intro (step r (m+2))
    (And.intro (step r (m+3)) (step r (m+4))))
  have := b (1/5)
  have := b (2/5)
  have := b (3/5)
  have := b (4/5)
  have := coeff_step m
  have := coeff_step (m+1)
  have := coeff_step (m+2)
  have := coeff_step (m+3)
  have := coeff_step (m+4)
  unfold d at *
  clear b step
  push_cast at *
  grind (ematch := 0) (ringSteps := 500000)
