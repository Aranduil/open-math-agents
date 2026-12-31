import OMAStatements.S_oeis_a269469

open Finset OMA.S_oeis_a269469 PowerSeries

lemma good_indicator {n : ℕ} (a b c d e : Fin (n+1)) [Decidable (bad (a,b,c,d,e))] :
    (if ¬bad (a,b,c,d,e) then (1 : ℤ) else 0) =
    1 - (if b = a ∧ c = a then 1 else 0)
      - (if c = b ∧ d = b then 1 else 0)
      - (if d = c ∧ e = c then 1 else 0)
      - (if b = a ∧ d = a ∧ e = a then 1 else 0)
      + (if b = a ∧ c = a ∧ d = a then 1 else 0)
      + (if c = b ∧ d = b ∧ e = b then 1 else 0)
      + (if b = a ∧ c = a ∧ d = a ∧ e = a then 1 else 0) := by
  rw [ite_not]; unfold bad; grind

lemma terms_eq (j : ℕ) :
    terms j = (j : ℤ)^5 + 5*j^4 + 7*j^3 + 2*j^2 - j := by
  rcases j with _|n
  · rfl
  classical
  rw [terms, count, card_filter]
  push_cast
  simp only [Fintype.sum_prod_type, good_indicator, sum_sub_distrib, sum_add_distrib]
  simp [ite_and, sum_ite_irrel]
  ring

lemma gf : ((1 : PowerSeries ℤ) - X)^6 * PowerSeries.mk terms =
    (2*X * (7 + 45*X + 9*X^2 - X^3) : PowerSeries ℤ) := by
  have e1 : ((1 - X)^6 : PowerSeries ℤ) =
      1 - C 6 * X^1 + C 15 * X^2 - C 20 * X^3 + C 15 * X^4 - C 6 * X^5 + X^6 := by
    simp only [map_ofNat, pow_one]; ring
  have e2 : (2*X * (7 + 45*X + 9*X^2 - X^3) : PowerSeries ℤ) =
      C 14 * X^1 + C 90 * X^2 + C 18 * X^3 - C 2 * X^4 := by
    simp only [map_ofNat, pow_one]; ring
  rw [e1, e2]
  ext k
  simp only [sub_mul, add_mul, one_mul, mul_assoc, map_sub, map_add, coeff_C_mul,
    coeff_X_pow_mul', coeff_mk, coeff_X_pow]
  rcases Nat.lt_or_ge k 6 with hk | hk
  · interval_cases k <;> norm_num [terms_eq]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 6 := ⟨k - 6, by omega⟩
    simp (disch := omega) [terms_eq, Nat.add_sub_assoc]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a269469.main := by
  refine ⟨?_, ?_, gf⟩ <;> intro n <;> simp only [terms_eq] <;> push_cast <;> ring
