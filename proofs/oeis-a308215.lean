import OMAStatements.S_oeis_a308215
import Mathlib

open OMA.S_oeis_a308215 PowerSeries

namespace P308215

private lemma inv_val (N A B k : ℕ) (hA : A < N) (h : A * B = N * k + 1) :
    (((B : ℕ) : ZMod N)⁻¹).val = A := by
  have h1 : ((B : ℕ) : ZMod N) * ((A : ℕ) : ZMod N) = 1 := by rw [← Nat.cast_mul, mul_comm, h]; simp
  rw [ZMod.inv_eq_of_mul_eq_one N _ _ h1, ZMod.val_natCast_of_lt hA]

private lemma a_even (m : ℕ) (hm : 1 ≤ m) : a (2 * m) = 8 * m ^ 2 + 3 * m + 1 := by
  unfold a; rw [show cs (2 * m) = 8 * m ^ 2 + 4 * m + 1 by unfold cs; ring,
    show cs (2 * m + 1) = 8 * m ^ 2 + 12 * m + 5 by unfold cs; ring]
  exact inv_val _ _ _ (8 * m ^ 2 + 11 * m + 4) (by nlinarith) (by ring)

private lemma a_odd (m : ℕ) : a (2 * m + 1) = 4 * m ^ 2 + 5 * m + 2 := by
  unfold a; rw [show cs (2 * m + 1) = 8 * m ^ 2 + 12 * m + 5 by unfold cs; ring,
    show cs (2 * m + 1 + 1) = 8 * m ^ 2 + 20 * m + 13 by unfold cs; ring]
  exact inv_val _ _ _ (4 * m ^ 2 + 9 * m + 5) (by nlinarith) (by ring)

private lemma closed (n : ℕ) (hn : 0 < n) :
    4 * (a n : ℤ) = 3 + (-1) ^ n + 2 * (2 + (-1) ^ n) * n + 2 * (3 + (-1) ^ n) * n ^ 2 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [show (-1 : ℤ) ^ (2 * m) = 1 by rw [pow_mul]; norm_num, a_even m (by omega)]; push_cast; ring
  · rw [show (-1 : ℤ) ^ (2 * m + 1) = -1 by rw [pow_succ, pow_mul]; norm_num, a_odd m]; push_cast; ring

private lemma recur (n : ℕ) (hn : 6 < n) : (a n : ℤ) = 3 * a (n - 2) - 3 * a (n - 4) + a (n - 6) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [show m + 7 - 2 = m + 5 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 6 = m + 1 by omega]
  have h0 := closed (m + 7) (by omega); have h2 := closed (m + 5) (by omega)
  have h4 := closed (m + 3) (by omega); have h6 := closed (m + 1) (by omega)
  simp only [pow_add] at h0 h2 h4 h6; norm_num at h0 h2 h4 h6; push_cast at h0 h2 h4 h6
  have : (4 : ℤ) * ((a (m + 7) : ℤ) - (3 * a (m + 5) - 3 * a (m + 3) + a (m + 1))) = 0 := by
    linear_combination h0 - 3 * h2 + 3 * h4 - h6
  have := (mul_eq_zero.mp this).resolve_left (by norm_num); linarith

theorem sol : type_of% @OMA.S_oeis_a308215.main := by
  refine ⟨?_, closed, recur⟩
  set F : ℤ⟦X⟧ := mk fun n => (a n : ℤ) with hF
  rw [show F * ((1 - X) ^ 3 * (1 + X) ^ 3) = F + (-3 : ℤ) • (F * X ^ 2) + (3 : ℤ) • (F * X ^ 4) + (-1 : ℤ) • (F * X ^ 6) by
      simp only [zsmul_eq_mul]; push_cast; ring,
    show (X * (2 + 12 * X + 5 * X ^ 2 + 3 * X ^ 3 + X ^ 4 + X ^ 5) : ℤ⟦X⟧) =
      (2 : ℤ) • X ^ 1 + (12 : ℤ) • X ^ 2 + (5 : ℤ) • X ^ 3 + (3 : ℤ) • X ^ 4 + (1 : ℤ) • X ^ 5 + (1 : ℤ) • X ^ 6 by
      simp only [zsmul_eq_mul]; push_cast; ring]
  ext n; simp only [map_add, map_zsmul, coeff_mul_X_pow', hF, coeff_mk, coeff_X_pow, smul_eq_mul]
  by_cases h : 6 < n
  · have := recur n h; simp (disch := omega) only [if_pos, if_neg]; linarith
  · have v0 : a 0 = 0 := by unfold a; rw [show cs 0 = 1 from rfl]; exact Nat.lt_one_iff.mp (ZMod.val_lt _)
    interval_cases n <;> simp [v0, show a 1 = 2 by simpa using a_odd 0, show a 2 = 12 by simpa using a_even 1 le_rfl,
      show a 3 = 11 by simpa using a_odd 1, show a 4 = 39 by simpa using a_even 2 (by norm_num),
      show a 5 = 28 by simpa using a_odd 2, show a 6 = 82 by simpa using a_even 3 (by norm_num)]

end P308215

theorem OMA.solution : type_of% @OMA.S_oeis_a308215.main := P308215.sol
