import OMAReductions.R_wp_agrawal_s_conjecture_R1_H4_R1_H1_R1_H1_R1_H2_R1

-- Step wp-agrawal-s-conjecture.R1.H4.R1.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction wp-agrawal-s-conjecture.R1.H4.R1.H1.R1.H1.R1.H2.R1
-- Credit: @Cameron-Lyons
-- Credit: @CainMinami
theorem OMA.solution : OMA.R_wp_agrawal_s_conjecture_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro p j l u q n t h
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
  obtain ⟨c,hc⟩ := h
  have e := congrArg (Polynomial.eval (-1 : ZMod (p^2))) hc
  have o := q.odd_of_ne_two n
  have w : Even (2^j) := Nat.even_pow.mpr ⟨even_two, by omega⟩
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one, w.neg_one_pow, o.neg_one_pow] at e
  rw [show (-1-1 : ZMod (p^2)) = -2 by ring, o.neg_pow] at e
  have v : ∀ p ≤ 600, 300 < p → 2^p % p^2 ≠ 2 % p^2 := by decide +kernel
  apply v p u l
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  push_cast
  linear_combination -e
