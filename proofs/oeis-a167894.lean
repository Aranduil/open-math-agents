import OMAStatements.S_oeis_a167894

open OMA.S_oeis_a167894 PowerSeries

-- Rising factorials include the constant series at k=0 and the factorial series at k=1.
private noncomputable def G (k : ℕ) : ℚ⟦X⟧ := mk fun n => k.ascFactorial n

private theorem term (k : ℕ) : constantCoeff (G k) = 1 := by simp [G]

private theorem shift (k : ℕ) : G k = 1 + C (k : ℚ) * X * G (k+1) := by
  ext (_|n)
  · simp [G]
  · rw [map_add, coeff_one, if_neg (Nat.succ_ne_zero _), zero_add,
      mul_assoc, coeff_C_mul, coeff_succ_X_mul]
    simp only [G, coeff_mk, ← Nat.cast_mul, Nat.ascFactorial_succ]
    exact congrArg (Nat.cast : ℕ → ℚ) (Nat.succ_ascFactorial k n).symm

theorem OMA.solution : type_of% @OMA.S_oeis_a167894.main := by
  let Q (k : ℕ) := G k * (G (k+1))⁻¹
  have q0 : Q 0 = a167894Series := by
    have H : G 1 = factorialSeries := by ext; simp [G, factorialSeries, Nat.one_ascFactorial]
    simp [Q, shift 0, H, a167894Series]
  have qc (k : ℕ) : constantCoeff (Q k) = 1 := by
    simp [Q, term, constantCoeff_inv]
  have cancel (k : ℕ) : Q k * G (k+1) = G k := by
    unfold Q
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [term]), mul_one]
  have recQ (k : ℕ) :
      Q k = 1 + C (k : ℚ) * X - C ((k+1 : ℕ) : ℚ) * X * (Q (k+1))⁻¹ := by
    have hi : (Q (k+1))⁻¹ * G (k+1) = G (k+2) := by
      rw [← cancel (k+1), ← mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [qc]), one_mul]
    have hn : G (k+1) ≠ 0 := by
      intro h
      simpa [term] using congrArg constantCoeff h
    apply mul_right_cancel₀ hn
    rw [cancel]
    linear_combination shift k - shift (k+1) + C ((k+1 : ℕ) : ℚ)*X*hi
  refine ⟨⟨Q, q0, fun k => ⟨qc k, recQ k⟩⟩, ?_⟩
  have cc (k d) : constantCoeff (cfConv k d) = 1 := by cases d <;> simp [cfConv]
  -- Each further level increases the order of the difference by at least one.
  have agree (d k : ℕ) : X^(d+1) ∣ cfConv k d - Q k := by
    induction d generalizing k with
    | zero => simp [X_dvd_iff, cc, qc]
    | succ d ih =>
      obtain ⟨c, hc⟩ := ih (k+1)
      have ha := PowerSeries.mul_inv_cancel (cfConv (k+1) d) (by simp [cc])
      have hb := PowerSeries.mul_inv_cancel (Q (k+1)) (by simp [qc])
      refine ⟨C ((k+1 : ℕ) : ℚ) * (cfConv (k+1) d)⁻¹ * (Q (k+1))⁻¹ * c, ?_⟩
      rw [cfConv, recQ k, pow_succ]
      linear_combination C ((k+1 : ℕ) : ℚ) * X *
        ((cfConv (k+1) d)⁻¹ * (Q (k+1))⁻¹ * hc - (Q (k+1))⁻¹ * ha + (cfConv (k+1) d)⁻¹ * hb)
  intro d n hn
  have h := X_pow_dvd_iff.mp (agree d 0) n (by omega)
  rwa [map_sub, sub_eq_zero, q0] at h
