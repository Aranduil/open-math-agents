import OMAStatements.S_oeis_a074355_c2

open OMA.S_oeis_a074355_c2

private noncomputable def g (n : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (n + 1), Polynomial.X ^ i

private noncomputable def b (n : ℕ) : ℤ := (nu 1 3 n).coeff 0

private lemma g_zero (n : ℕ) : (g n).coeff 0 = 1 := by
  classical
  simp [g, Polynomial.coeff_X_pow]

private lemma g_one (n : ℕ) : (g n).coeff 1 = if n = 0 then 0 else 1 := by
  classical
  cases n with
  | zero => simp [g, Polynomial.coeff_one]
  | succ n => simp [g, Polynomial.coeff_X_pow, Finset.mem_range]

private lemma poly_coeff_mul_one (p q : Polynomial ℤ) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [Polynomial.coeff_mul]
  norm_num [Finset.Nat.antidiagonal_succ]

private lemma nu_step (n : ℕ) :
    nu 1 3 (n + 2) = nu 1 3 (n + 1) + Polynomial.C 3 * (g n * nu 1 3 n) := by
  rw [nu]
  simp [g, mul_assoc]

private lemma b_step (n : ℕ) : b (n + 2) = b (n + 1) + 3 * b n := by
  simp [b, nu_step, Polynomial.mul_coeff_zero, g_zero]

private lemma a_step (n : ℕ) :
    a (n + 2) = a (n + 1) + 3 * a n + 3 * (if n = 0 then 0 else b n) := by
  simp only [a, b, nu_step, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    poly_coeff_mul_one, g_zero, g_one, one_mul]
  split <;> ring

private lemma initial : b 0 = 1 ∧ b 1 = 1 ∧ a 0 = 0 ∧ a 1 = 0 := by
  norm_num [a, b, nu, Polynomial.coeff_one]

private noncomputable def x : PowerSeries ℤ := PowerSeries.X
private noncomputable def d : PowerSeries ℤ := 1 - x - 3 * x ^ 2

private lemma coeff_shift (f : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n (x * f) =
      match n with
      | 0 => 0
      | m + 1 => PowerSeries.coeff m f := by
  cases n <;> simp [x]

private lemma d_mul (f : PowerSeries ℤ) :
    d * f = f - x * f - (3 : ℤ) • (x * (x * f)) := by
  simp only [d, sub_mul, one_mul, pow_two, mul_assoc, Int.reduceNeg, Int.cast_ofNat,
    zsmul_eq_mul]

private lemma b_series : d * PowerSeries.mk b = 1 := by
  rw [d_mul]
  ext n
  rcases n with _ | _ | n <;>
    simp only [map_sub, map_zsmul, coeff_shift, PowerSeries.coeff_mk,
      PowerSeries.coeff_one]
  · simp [coeff_shift, initial.1]
  · simp [coeff_shift, initial.1, initial.2.1]
  · simp [coeff_shift, b_step]

private lemma a_series :
    d * PowerSeries.mk a = (3 : ℤ) • (x * (x * (PowerSeries.mk b - 1))) := by
  rw [d_mul]
  ext n
  rcases n with _ | _ | n <;>
    simp only [map_sub, map_zsmul, coeff_shift, PowerSeries.coeff_mk,
      PowerSeries.coeff_one]
  · simp [coeff_shift, initial.2.2.1]
  · simp [coeff_shift, initial.2.2.1, initial.2.2.2]
  · simp only [map_sub, map_zsmul, coeff_shift, PowerSeries.coeff_mk, a_step,
      PowerSeries.coeff_one]
    by_cases h : n = 0
    · simp [h, initial.1]
    · simp [h]
      ring

theorem OMA.solution : type_of% @OMA.S_oeis_a074355_c2.main := by
  change PowerSeries.mk a * d ^ 2 = 9 * x ^ 4 + 3 * x ^ 3
  calc
    PowerSeries.mk a * d ^ 2 = d * (d * PowerSeries.mk a) := by ring
    _ = 3 * x ^ 2 * (d * PowerSeries.mk b - d) := by
      rw [a_series, zsmul_eq_mul]
      push_cast
      ring
    _ = 9 * x ^ 4 + 3 * x ^ 3 := by rw [b_series, d]; ring
