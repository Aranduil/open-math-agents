import OMAReductions.R_oeis_a062730_R3_H1_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

/-!
The lcm obstruction from @yuka30240's R3 already rules out this band
of the equal-spacing branch of @PythonProgrammer77. Clearing the two
binomial denominators forces eleven consecutive integers ending at k
to have product dividing (60!)². Only k needs to be enumerated.
-/

namespace OMA.P_oeis_a062730_R3_H1_R1_H2_R1_H2_R1_H1

private theorem window (k : ℕ) (lo : 122 ≤ k) (hi : k ≤ 300) :
    ¬ k.descFactorial 11 ∣ (Nat.factorial 60) ^ 2 := by
  have cert : (List.range 179).all (fun i =>
      decide (¬ (122 + i).descFactorial 11 ∣ (Nat.factorial 60) ^ 2)) = true := by
    decide +kernel
  have h : decide (¬ (122 + (k - 122)).descFactorial 11 ∣ (Nat.factorial 60) ^ 2) = true :=
    List.all_eq_true.mp cert _ (List.mem_range.mpr (by omega))
  rw [show 122 + (k - 122) = k by omega] at h
  exact of_decide_eq_true h

theorem main : OMA.R_oeis_a062730_R3_H1_R1_H2_R1_H2_R1.H1 := by
  intro r i j k _ hr _ hij hjk hk hgap _ heq hprod _ _ _ hd _ _
  have hmin := Nat.mul_le_mul hgap (show 11 ≤ r - j - k by omega)
  have hspan := Nat.mul_le_mul_right (r - j - k) hgap
  have hmax : k - j ≤ 17 := by
    by_contra h
    have := Nat.mul_le_mul (show 18 ≤ k - j by omega) (show 18 ≤ r - j - k by omega)
    omega
  have hl : (r - i - j - 1).lcmUpto ∣ Nat.factorial 60 :=
    (Nat.lcmUpto_dvd_factorial _).trans (Nat.factorial_dvd_factorial (by omega))
  have hb : (k - i - 1).descFactorial (k - j) ∣ Nat.factorial 60 := by
    apply dvd_trans _ (Nat.factorial_dvd_factorial (show k - i - 1 ≤ 60 by omega))
    exact ⟨_, (Nat.factorial_mul_descFactorial (show k - j ≤ k - i - 1 by omega)).symm.trans
      (Nat.mul_comm _ _)⟩
  rw [heq] at hd
  have hdiv : k.descFactorial (k - j) ∣
      (r - i - j - 1).lcmUpto * (k - i - 1).descFactorial (k - j) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_factorial_mul_choose, mul_left_comm (r - i - j - 1).lcmUpto]
    exact mul_dvd_mul_left _ ((dvd_mul_left _ _).trans hd)
  have ht : k.descFactorial 11 ∣ k.descFactorial (k - j) := by
    rw [← Nat.descFactorial_mul_descFactorial hgap (n := k)]
    exact dvd_mul_left _ _
  apply False.elim
  apply window k (by omega) (by omega)
  rw [pow_two]
  exact ht.trans (hdiv.trans (mul_dvd_mul hl hb))

end OMA.P_oeis_a062730_R3_H1_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a062730_R3_H1_R1_H2_R1_H2_R1.H1 :=
  OMA.P_oeis_a062730_R3_H1_R1_H2_R1_H2_R1_H1.main
