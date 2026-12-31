import OMAStatements.S_oeis_a263634

/-! Proof of Kurkov's recurrence for the logarithmic polynomials (A263634); known result
(Luschny, Nov 2026), formalized here. -/

open OMA.S_oeis_a263634 PowerSeries Finset

private abbrev A := MvPolynomial ℕ ℚ
private noncomputable def Fi : PowerSeries A := F.invOfUnit 1
private noncomputable def G (k : ℕ) : PowerSeries A := (d⁄dX A)^[k] F * Fi
private noncomputable def h (k m : ℕ) : A := (m.factorial : ℚ) • coeff m (G k)

theorem OMA.solution : type_of% @OMA.S_oeis_a263634.main := by
  have ffi : F * Fi = 1 := PowerSeries.mul_invOfUnit _ _ (by rw [← coeff_zero_eq_constantCoeff_apply]; simp [F])
  have fi0 : coeff 0 Fi = 1 := by rw [Fi, coeff_zero_eq_constantCoeff_apply, constantCoeff_invOfUnit]; simp
  have dfi : d⁄dX A Fi = -(d⁄dX A F * Fi) * Fi := by
    have h1 := congrArg (d⁄dX A) ffi
    rw [Derivation.leibniz, derivative_one, smul_eq_mul, smul_eq_mul] at h1
    have h2 : Fi * (F * d⁄dX A Fi + Fi * d⁄dX A F) = 0 := by rw [h1, mul_zero]
    rw [show d⁄dX A Fi = Fi * F * d⁄dX A Fi by rw [mul_comm Fi F, ffi, one_mul]]
    linear_combination h2
  have dg : ∀ k, d⁄dX A (G k) = G (k + 1) - G k * G 1 := fun k => by
    simp only [G, Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, dfi]; ring
  have hs : ∀ k n, h k (n + 1) = h (k + 1) n - ∑ i ∈ range (n + 1), (n.choose i : ℚ) • (h k i * h 1 (n - i)) := fun k n => by
    rw [show h k (n + 1) = (n.factorial : ℚ) • coeff n (d⁄dX A (G k)) by
        simp [h, coeff_derivative, Nat.factorial_succ, Algebra.smul_def]; ring,
      dg, map_sub, smul_sub, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, smul_sum]
    congr 1; refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    simp only [h, smul_mul_smul_comm, smul_smul]; congr 1
    rw [← Nat.choose_mul_factorial_mul_factorial hi']; push_cast; ring
  have hz : ∀ k, 1 ≤ k → h k 0 = MvPolynomial.X k := fun k hk => by
    rw [h, G, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [range_one, sum_singleton, Nat.sub_self, fi0, mul_one, Nat.factorial_zero, Nat.cast_one, one_smul]
    rw [coeff_iterate_derivative]
    simp only [zero_add, F, coeff_mk, if_neg (show k ≠ 0 by omega)]
    rw [Nat.one_ascFactorial, mul_smul_comm,
      show ((k.factorial : ℕ) : A) * MvPolynomial.X k = (k.factorial : ℚ) • MvPolynomial.X k by
        rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul],
      smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  have rh : ∀ n k, 1 ≤ k → R (n + 1) k = h k n := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro k hk
      rcases n with _ | n
      · rw [hz k hk]; simp [R]
      · rw [R, hs, Fin.sum_univ_eq_sum_range fun j => (n.choose j : ℚ) • (R (j + 1) k * R (n + 1 - j) 1),
          ih n (by omega) (k + 1) (by omega)]
        congr 1; refine sum_congr rfl fun j hj => ?_
        have := mem_range.mp hj
        rw [ih j (by omega) k hk, show n + 1 - j = (n - j) + 1 by omega, ih (n - j) (by omega) 1 le_rfl]
  exact fun n => by rw [rh n 1 le_rfl, h, L, G]; rfl
