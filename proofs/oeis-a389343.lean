import OMAStatements.S_oeis_a389343
import Mathlib

open PowerSeries Finset OMA.S_oeis_a389343

private abbrev PS := ℂ⟦X⟧

private lemma pdvd {ι : Type} [Fintype ι] (r : PS) (f g : ι → PS) (h : ∀ i, r ∣ f i - g i) : r ∣ (∏ i, f i) - ∏ i, g i := by
  simp only [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq] at *
  simpa only [map_prod] using prod_congr rfl fun i _ => h i

theorem OMA.solution : type_of% @OMA.S_oeis_a389343.main := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have prim : IsPrimitiveRoot ω 3 := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  have ω3 : ω ^ 3 = 1 := prim.pow_eq_one
  have ωs : 1 + ω + ω ^ 2 = 0 := by simpa [sum_range_succ, add_assoc] using prim.geom_sum_eq_zero (by norm_num)
  have filt (s : ℕ) : 1 + ω ^ s + (ω ^ 2) ^ s = if s % 3 = 0 then 3 else 0 := by
    rw [← pow_mul, Nat.mul_comm 2 s, pow_mul, ← pow_eq_pow_of_modEq (Nat.mod_modEq s 3) ω3]
    have := Nat.mod_lt s (by decide : 0 < 3)
    interval_cases s % 3 <;> norm_num <;> first | exact ωs | linear_combination ωs + ω * ω3
  intro n
  let F (z : ℂ) : PS := ∏ j : Fin n, ∏ c : Fin 3, ∑ k : Fin (n + 1), (C (z ^ c.val) * X ^ (j.val + 1)) ^ k.val
  let G (z : ℂ) : PS := ∏ j : Fin n, ∏ c : Fin 3, (1 - C (z ^ c.val) * X ^ (j.val + 1))⁻¹
  have ceq (z : ℂ) : coeff n (F z) = coeff n (G z) := by
    have hd : (X : PS) ^ (n + 1) ∣ F z - G z := pdvd _ _ _ fun j => pdvd _ _ _ fun c => by
      let y : PS := C (z ^ (c : ℕ)) * X ^ ((j : ℕ) + 1)
      change _ ∣ (∑ k : Fin (n + 1), y ^ k.val) - (1 - y)⁻¹
      rw [Fin.sum_univ_eq_sum_range, (eq_mul_inv_iff_mul_eq (by simp [y, pow_succ])).2 (geom_sum_mul_neg y (n + 1)),
        sub_mul, one_mul, sub_sub_cancel_left, dvd_neg]
      exact (pow_dvd_pow_of_dvd (X_dvd_iff.mpr (by simp [y, pow_succ])) _).mul_right _
    simpa only [map_sub, sub_eq_zero] using X_pow_dvd_iff.mp hd n (Nat.lt_succ_self n)
  have expF (z : ℂ) : coeff n (F z) = ∑ m : Fin n → Fin 3 → Fin (n + 1),
      if (∑ j : Fin n, ∑ c : Fin 3, (j.val + 1) * (m j c).val) = n then z ^ (∑ j : Fin n, ∑ c : Fin 3, c.val * (m j c).val) else 0 := by
    simp only [F, Fintype.prod_sum, map_sum]
    exact sum_congr rfl fun _ _ => by simp only [mul_pow, ← map_pow, ← pow_mul, prod_mul_distrib, ← map_prod, prod_pow_eq_pow_sum, coeff_C_mul_X_pow, eq_comm]
  have Gp (z : ℂ) (h1 : 1 + z + z ^ 2 = 0) (h3 : z ^ 3 = 1) : G z = ∏ j ∈ range n, (1 - (X : PS) ^ (3 * (j + 1)))⁻¹ := by
    rw [prod_range]; refine prod_congr rfl fun j _ => ?_
    have tf : ∏ c : Fin 3, (1 - C (z ^ c.val) * (X : PS) ^ (j.val + 1)) = 1 - ((X : PS) ^ (j.val + 1)) ^ 3 := by
      simp [Fin.prod_univ_three, map_pow]
      have e := congrArg (C : ℂ → PS) h1; have d := congrArg (C : ℂ → PS) h3
      simp only [map_add, map_one, map_pow, map_zero] at e d
      linear_combination (-(X : PS) ^ (j.val + 1) + C z * ((X : PS) ^ (j.val + 1)) ^ 2) * e - ((X : PS) ^ (j.val + 1)) ^ 3 * d
    rw [eq_inv_iff_mul_eq_one (by simp [Nat.mul_comm 3, pow_mul, pow_succ]), Nat.mul_comm 3, pow_mul, ← tf, ← prod_mul_distrib]
    exact prod_eq_one fun c _ => PowerSeries.inv_mul_cancel _ (by simp [pow_succ])
  have hs : 3 * (a n : ℂ) = coeff n (F 1) + coeff n (F ω) + coeff n (F (ω ^ 2)) := by
    simp only [expF, ← sum_add_distrib, a, natCast_card_filter, mul_sum]
    exact sum_congr rfl fun _ _ => by split_ifs <;> simp_all [filt]
  simp only [ceq, show G 1 = ∏ j ∈ range n, ((1 - (X : PS) ^ (j + 1))⁻¹) ^ 3 by rw [prod_range]; simp [G],
    Gp ω ωs ω3, Gp (ω ^ 2) (by linear_combination ωs + ω * ω3) (by rw [← pow_mul, Nat.mul_comm, pow_mul, ω3, one_pow])] at hs
  rw [map_add, two_mul, map_add]; linear_combination (1 / 3 : ℂ) * hs
