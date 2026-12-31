import OMAStatements.S_oeis_a124791

-- Problem: A124791: Row sums of number triangle A124790.
-- Credit: @ceejcake

/-! Summing the columns gives the g.f. G of the row sums: (1 - x^2 M) G = 1 + x S. With the closed
forms of M and S this becomes x(1+x) G = 1 - Q. Differentiating this and Q^2 = 1-2x-3x^2 gives the
first order equation x(1+x)^2(1-3x) G' + (1+x-3x^2-3x^3) G = 1 + 3x, and the recurrence is its
coefficient of x^n for n ≥ 3. -/

namespace A124791Aux

open PowerSeries

noncomputable def col (M S : ℚ⟦X⟧) (k : ℕ) : ℚ⟦X⟧ := X ^ k * S ^ (k % 2) * M ^ (k / 2)

theorem col_coeff (M S : ℚ⟦X⟧) {m k : ℕ} (h : m < k) : coeff m (col M S k) = 0 := by
  unfold col
  rw [mul_assoc, coeff_X_pow_mul', if_neg (by omega)]

theorem sum_col (M S : ℚ⟦X⟧) (N : ℕ) :
    ∑ k ∈ Finset.range (2 * N), col M S k = (1 + X * S) * ∑ j ∈ Finset.range N, (X ^ 2 * M) ^ j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    have h1 : (2 * N) % 2 = 0 := by omega
    have h2 : (2 * N) / 2 = N := by omega
    have h3 : (2 * N + 1) % 2 = 1 := by omega
    have h4 : (2 * N + 1) / 2 = N := by omega
    simp only [col, h1, h2, h3, h4]
    ring

theorem gf_rel (M S : ℚ⟦X⟧) :
    (1 - X ^ 2 * M) * PowerSeries.mk (OMA.S_oeis_a124791.a M S) = 1 + X * S := by
  ext n
  set G := PowerSeries.mk (OMA.S_oeis_a124791.a M S) with hG
  set F := ∑ k ∈ Finset.range (2 * (n + 1)), col M S k with hF
  have hdiff : X ^ (n + 1) ∣ G - F := by
    rw [X_pow_dvd_iff]
    intro m hm
    rw [map_sub, hG, hF, coeff_mk, map_sum, sub_eq_zero]
    unfold OMA.S_oeis_a124791.a OMA.S_oeis_a124791.T
    apply Finset.sum_subset
    · intro k hk
      simp only [Finset.mem_range] at hk ⊢
      omega
    · intro k _ hk
      simp only [Finset.mem_range] at hk
      exact col_coeff M S (by omega)
  have hF2 : (1 - X ^ 2 * M) * F = (1 + X * S) - (1 + X * S) * (X ^ 2 * M) ^ (n + 1) := by
    rw [hF, sum_col]
    have := mul_neg_geom_sum (X ^ 2 * M) (n + 1)
    linear_combination (1 + X * S) * this
  obtain ⟨c, hc⟩ := hdiff
  have hG2 : G = F + X ^ (n + 1) * c := by rw [← hc]; ring
  have e : (1 - X ^ 2 * M) * G = (1 + X * S) +
      X ^ (n + 1) * ((1 - X ^ 2 * M) * c - (1 + X * S) * X ^ (n + 1) * M ^ (n + 1)) := by
    rw [hG2, mul_add, hF2]
    ring
  rw [e, map_add, coeff_X_pow_mul', if_neg (by omega), add_zero]

theorem cnum (n : ℕ) [n.AtLeastTwo] :
    constantCoeff (OfNat.ofNat n : ℚ⟦X⟧) = (OfNat.ofNat n : ℚ) := map_ofNat constantCoeff n

theorem gq (Q M S G : ℚ⟦X⟧) (hQ : Q ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hM : (1 - X + Q) * M = 2)
    (hS : 2 * X * (1 + X) * S = 1 + X - Q) (hG : (1 - X ^ 2 * M) * G = 1 + X * S) :
    X * (1 + X) * G = 1 - Q := by
  have h : ((4 : ℚ⟦X⟧) * (1 - X ^ 2 * M)) * (X * (1 + X) * G - (1 - Q)) = 0 := by
    linear_combination 4 * X * (1 + X) * hG + 2 * X * hS + (1 - Q) * (1 - X - Q) * hM +
      ((1 - Q) * M + 2) * hQ
  have h4 : (4 : ℚ⟦X⟧) * (1 - X ^ 2 * M) ≠ 0 := by
    intro h0
    have := congrArg (coeff 0) h0
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, cnum 4] at this
    simp at this
  have := (mul_eq_zero.mp h).resolve_left h4
  linear_combination this

theorem ode (Q G : ℚ⟦X⟧) (hQ : Q ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hQ0 : coeff 0 Q = 1)
    (hG : X * (1 + X) * G = 1 - Q) :
    (X - X ^ 2 - 5 * X ^ 3 - 3 * X ^ 4) * derivative ℚ G + (1 + X - 3 * X ^ 2 - 3 * X ^ 3) * G =
      1 + 3 * X := by
  have u := congrArg (derivative ℚ) hQ
  have v := congrArg (derivative ℚ) hG
  simp [←map_ofNat C] at u v
  simp only [map_ofNat] at u v
  apply mul_left_cancel₀ (a := (2 : ℚ⟦X⟧)) (by intro z;simpa [←map_ofNat C] using congrArg constantCoeff z)
  linear_combination 2*(1-2*X-3*X^2)*v - Q*u + 2*derivative ℚ Q*hQ + 2*(1+3*X)*hG

end A124791Aux

open PowerSeries A124791Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a124791.main := by
  intro Q M S hQ hQ0 hM hS n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := congrArg (coeff (m+3)) (ode Q _ hQ hQ0 (gq Q M S _ hQ hM hS (gf_rel M S)))
  cases m <;>
    simp [←map_ofNat C,add_mul,sub_mul,pow_succ,mul_assoc,coeff_derivative,coeff_X,coeff_one] at h <;>
    simp <;> linear_combination h
