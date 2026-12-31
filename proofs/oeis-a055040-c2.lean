import OMAStatements.S_oeis_a055040_c2

open OMA.S_oeis_a055040_c2 PowerSeries

namespace OMA.P_oeis_a055040_c2

def smallTerm (m : ℕ) : Prop :=
  m % 9 = 6 ∨ m % 81 = 54 ∨ m % 729 = 486

instance (m : ℕ) : Decidable (smallTerm m) := by
  unfold smallTerm
  infer_instance

theorem isTerm_iff_smallTerm {m : ℕ} (hm : m ≤ 486) : IsTerm m ↔ smallTerm m := by
  unfold smallTerm
  constructor
  · rintro ⟨i, j, h⟩
    have hi : i ≤ 2 := by
      by_contra! hn
      have hp : 3 ^ 7 ≤ 3 ^ (2 * i + 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hle : 3 ^ (2 * i + 1) ≤ m := by
        rw [h]
        exact Nat.le_mul_of_pos_right _ (by omega)
      norm_num at hp
      omega
    interval_cases i <;> norm_num at h <;> omega
  · rintro (h | h | h)
    · refine ⟨0, m / 9, ?_⟩
      norm_num
      omega
    · refine ⟨1, m / 81, ?_⟩
      norm_num
      omega
    · refine ⟨2, m / 729, ?_⟩
      norm_num
      omega

theorem a_eq_of_count {n m : ℕ} (hm : m ≤ 486) (ht : smallTerm m)
    (hc : ((Finset.range m).filter smallTerm).card = n - 1) : a n = m := by
  classical
  have he : (Finset.range m).filter IsTerm = (Finset.range m).filter smallTerm :=
    Finset.filter_congr fun k hk =>
      isTerm_iff_smallTerm ((Finset.mem_range.mp hk).le.trans hm)
  have hcount : Nat.count IsTerm m = n - 1 := by
    rw [Nat.count_eq_card_filter_range, he, hc]
  unfold a
  rw [← hcount]
  exact Nat.nth_count ((isTerm_iff_smallTerm hm).2 ht)

theorem lhs_coeff (p : PowerSeries ℤ) :
    coeff 61 (p * (X ^ 11 - X ^ 10 - X + 1)) =
      coeff 50 p - coeff 51 p - coeff 60 p + coeff 61 p := by
  rw [show p * (X ^ 11 - X ^ 10 - X + 1) =
    p * X ^ 11 - p * X ^ 10 - p * X ^ 1 + p by ring]
  norm_num [map_add, map_sub, coeff_mul_X_pow']

theorem rhs_coeff :
    coeff 61 (3 * (X * (X + 2) * (X ^ 2 + X + 1) * (X ^ 7 + X ^ 3 + 1))
      : PowerSeries ℤ) = 0 := by
  rw [show (3 * (X * (X + 2) * (X ^ 2 + X + 1) * (X ^ 7 + X ^ 3 + 1))
      : PowerSeries ℤ) =
      C 3 * X ^ 11 + C 9 * X ^ 10 + C 9 * X ^ 9 + C 6 * X ^ 8 +
      C 3 * X ^ 7 + C 9 * X ^ 6 + C 9 * X ^ 5 + C 9 * X ^ 4 +
      C 9 * X ^ 3 + C 9 * X ^ 2 + C 6 * X ^ 1 by
    simp only [map_ofNat, pow_one]
    ring]
  simp only [map_add, coeff_C_mul, coeff_X_pow]
  norm_num

end OMA.P_oeis_a055040_c2

open OMA.P_oeis_a055040_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a055040_c2.main) := by
  have h50 : a 50 = 402 := a_eq_of_count (by decide) (by decide) (by decide +kernel)
  have h51 : a 51 = 411 := a_eq_of_count (by decide) (by decide) (by decide +kernel)
  have h60 : a 60 = 483 := a_eq_of_count (by decide) (by decide) (by decide +kernel)
  have h61 : a 61 = 486 := a_eq_of_count (by decide) (by decide) (by decide +kernel)
  intro h
  have hc := congrArg (fun p : PowerSeries ℤ => coeff 61 p) h
  change coeff 61 (A * (X ^ 11 - X ^ 10 - X + 1)) = _ at hc
  rw [lhs_coeff, rhs_coeff] at hc
  norm_num [A, coeff_mk, h50, h51, h60, h61] at hc
