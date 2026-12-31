import OMAStatements.S_oeis_a192248

noncomputable def OMA.u : ℕ → ℚ × ℚ × ℚ × ℚ
  | 0 => (1, 0, 1, 0)
  | n+1 => ((u n).2.1, (u n).1 + (u n).2.1,
      (u n).2.2.1 + OMA.S_oeis_a192248.c (n+2) * (u n).2.1,
      (u n).2.2.2 + OMA.S_oeis_a192248.c (n+2) * ((u n).1 + (u n).2.1))

set_option maxHeartbeats 4000000 in
open OMA S_oeis_a192248 in
theorem OMA.solution : type_of% @OMA.S_oeis_a192248.main := by
  have A (n : ℕ) : a (n+1) = (u n).2.2.1 := open Polynomial in by
    have ⟨t, s, ht, hs⟩ : ∃ t s, (X:Polynomial ℚ)^n = C (u n).2.1 * X + C (u n).1 + (X^2-X-1)*t ∧
        p n = C (u n).2.2.2 * X + C (u n).2.2.1 + (X^2-X-1)*s := by
      induction n with
      | zero => exact ⟨0, 0, by simp [u], by simp [p, u]⟩
      | succ n ih =>
        obtain ⟨t, s, ht, hs⟩ := ih
        refine ⟨X*t + C (u n).2.1, s + C (c (n+2)) * (X*t + C (u n).2.1), ?_, ?_⟩
        · rw [pow_succ, ht]
          simp [u]
          ring
        · rw [p, hs, pow_succ (X : Polynomial ℚ) n, ht]
          simp [u]
          ring
    rw [a, reduce, Nat.add_sub_cancel,
      (div_modByMonic_unique s _ (by monicity!) ⟨hs.symm,
        degree_linear_lt.trans_eq (Eq.symm (by compute_degree!))⟩).2]
    simp
  exact open PowerSeries in by
    rw [G,eq_mul_inv_iff_mul_eq (by simp)]
    ring_nf
    ext (_|_|_|_|_|_|_|_|_|_|_|_|n) <;>
      simp [←map_ofNat C,A,u,c,coeff_X_pow_mul',coeff_mul_X_pow',coeff_X,coeff_X_pow] <;> ring
