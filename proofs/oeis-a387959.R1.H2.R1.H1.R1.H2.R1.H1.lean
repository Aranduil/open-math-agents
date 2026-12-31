import OMAReductions.R_oeis_a387959_R1_H2_R1_H1_R1_H2_R1

-- Step oeis-a387959.R1.H2.R1.H1.R1.H2.R1.H1
-- Credit: @s618392

-- 1 < x coprime to (x - 1)! is prime; the kernel finds p < 48 for each r (primality of r unused).
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a387959_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro r a b _
  have P : ∀ x, 1 < x → x.Coprime (x - 1).factorial → x.Prime := fun x u h => by_contra fun g => by
    have := (Nat.coprime_factorial_iff (show x ≠ 1 by omega)).1 h
    have := (Nat.not_prime_iff_minFac_lt u).1 g
    omega
  have H : ∀ i < 300, ∃ p < 48, 1 < p ∧ p < 2 * (i + 153) + 2 - p ∧ 2 * (i + 153) + 2 - p < 2 * (i + 153) ∧
      p.Coprime (p - 1).factorial ∧ (2 * (i + 153) + 2 - p).Coprime (2 * (i + 153) + 2 - p - 1).factorial := by
    decide +kernel
  obtain ⟨p, -, c, d, e, f, g⟩ := H (r - 153) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at d e g
  exact ⟨p, _, P _ c f, P _ (by omega) g, d, e, by omega⟩
