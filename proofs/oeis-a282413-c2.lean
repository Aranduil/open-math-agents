import OMAStatements.S_oeis_a282413_c2
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_oeis_a282413_c2
open PowerSeries

namespace OMA.P_oeis_a282413_c2

private lemma state_symm_y : ∀ (n : ℕ) (x y : ℤ), state n x (-y) = state n x y
  | 0, x, y => by simp [state]
  | n + 1, x, y => by
    simp only [state, step]
    have h0 := state_symm_y n x y
    have h1 := state_symm_y n (x - 1) y
    have h2 := state_symm_y n (x + 1) y
    have h3 : state n x (-y - 1) = state n x (y + 1) := by
      have : -y - 1 = -(y + 1) := by ring
      rw [this, state_symm_y]
    have h4 : state n x (-y + 1) = state n x (y - 1) := by
      have : -y + 1 = -(y - 1) := by ring
      rw [this, state_symm_y]
    rw [h0, h1, h2, h3, h4]
    exact congrArg (Nat.testBit 467) (by omega)

private lemma abs_sub_one_ge (z : ℤ) : |z| - 1 ≤ |z - 1| := by
  have h : |z| = |(z - 1) + 1| := by ring_nf
  have h2 : |(z - 1) + 1| ≤ |z - 1| + |1| := abs_add_le _ _
  norm_num at h2
  linarith

private lemma abs_add_one_ge (z : ℤ) : |z| - 1 ≤ |z + 1| := by
  have h : |z| = |(z + 1) - 1| := by ring_nf
  have h2 : |(z + 1) - 1| ≤ |z + 1| + |1| := abs_sub _ _
  norm_num at h2
  linarith

private lemma state_outside :
    ∀ (n : ℕ) (x y : ℤ), (n : ℤ) < |x| + |y| → state n x y = decide (n % 2 = 1)
  | 0, x, y, h => by
    simp only [state]
    have hne : ¬ (x = 0 ∧ y = 0) := by
      rintro ⟨rfl, rfl⟩
      simp at h
    simp [hne]
  | n + 1, x, y, h => by
    simp only [state, step]
    have h0 : (n : ℤ) < |x| + |y| := by push_cast at h; linarith
    have h1 : (n : ℤ) < |x - 1| + |y| := by
      push_cast at h; linarith [abs_sub_one_ge x]
    have h2 : (n : ℤ) < |x + 1| + |y| := by
      push_cast at h; linarith [abs_add_one_ge x]
    have h3 : (n : ℤ) < |x| + |y - 1| := by
      push_cast at h; linarith [abs_sub_one_ge y]
    have h4 : (n : ℤ) < |x| + |y + 1| := by
      push_cast at h; linarith [abs_add_one_ge y]
    rw [state_outside n x y h0, state_outside n (x - 1) y h1,
      state_outside n (x + 1) y h2, state_outside n x (y - 1) h3,
      state_outside n x (y + 1) h4]
    rcases Nat.mod_two_eq_zero_or_one n with hm | hm
    · have hm1 : (n + 1) % 2 = 1 := by omega
      simp only [hm, hm1]
      decide
    · have hm1 : (n + 1) % 2 = 0 := by omega
      simp only [hm, hm1]
      decide

private lemma state_two_x_axis (x : ℤ) : state 2 x 0 = decide (|x| ≤ 2) := by
  by_cases hx : |x| ≤ 2
  · have hcases : x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 := by
      rw [abs_le] at hx; omega
    simp only [hx, decide_true]
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide
  · have hgt : (2 : ℤ) < |x| + |(0 : ℤ)| := by simp; omega
    rw [state_outside 2 x 0 hgt]
    simp [hx]

private lemma state_x_axis (n : ℕ) (hn : 2 ≤ n) (x : ℤ) :
    state n x 0 = if n % 2 = 0 then decide (|x| ≤ (n : ℤ)) else decide ((n : ℤ) < |x|) := by
  induction n, hn using Nat.le_induction generalizing x with
  | base =>
    simp [state_two_x_axis]
  | succ n hn ih =>
    by_cases hout : ((n + 1 : ℕ) : ℤ) < |x|
    · have hout0 : ((n + 1 : ℕ) : ℤ) < |x| + |(0 : ℤ)| := by simpa using hout
      rw [state_outside (n + 1) x 0 hout0]
      rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hm1 : (n + 1) % 2 = 1 := by omega
        simp [hm1]
        exact_mod_cast hout
      · have hm1 : (n + 1) % 2 = 0 := by omega
        simp [hm1]
        exact_mod_cast hout
    · have hle : |x| ≤ ((n + 1 : ℕ) : ℤ) := not_lt.mp hout
      have hle' : |x| ≤ (n : ℤ) + 1 := by push_cast at hle; exact hle
      simp only [state, step]
      have hsymm : state n x (0 - 1) = state n x (0 + 1) := by
        have h01 : (0 : ℤ) - 1 = -(0 + 1) := by ring
        rw [h01, state_symm_y]
      rw [hsymm]
      rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hm1 : (n + 1) % 2 = 1 := by omega
        simp only [hm1, Nat.one_ne_zero, ↓reduceIte, hout, decide_false]
        by_cases hmid : |x| ≤ (n : ℤ) - 1
        · have hx0 : |x| ≤ (n : ℤ) := by omega
          have hx1 : |x - 1| ≤ (n : ℤ) := by rw [abs_le] at hmid ⊢; omega
          have hx2 : |x + 1| ≤ (n : ℤ) := by rw [abs_le] at hmid ⊢; omega
          rw [ih x, ih (x - 1), ih (x + 1)]
          simp only [hm, ↓reduceIte, hx0, hx1, hx2, decide_true]
          cases state n x (0 + 1) <;> decide
        · have hv : state n x (0 + 1) = false := by
            have h1 : (n : ℤ) < |x| + |(0 + 1 : ℤ)| := by norm_num; omega
            rw [state_outside n x (0 + 1) h1]
            simp [hm]
          rw [hv]
          have hedge : x = (n : ℤ) ∨ x = -(n : ℤ) ∨ x = (n : ℤ) + 1 ∨ x = -((n : ℤ) + 1) := by
            have hgt : (n : ℤ) - 1 < |x| := not_le.mp hmid
            rcases le_or_gt 0 x with hx0 | hx0
            · rw [abs_of_nonneg hx0] at hgt hle'; omega
            · rw [abs_of_neg hx0] at hgt hle'; omega
          rcases hedge with rfl | rfl | rfl | rfl
          · rw [ih (n : ℤ), ih ((n : ℤ) - 1), ih ((n : ℤ) + 1)]
            have h0 : |(n : ℤ)| ≤ (n : ℤ) := by rw [abs_of_nonneg (by positivity)]
            have h1 : |(n : ℤ) - 1| ≤ (n : ℤ) := by rw [abs_le]; omega
            have h2 : ¬ (|(n : ℤ) + 1| ≤ (n : ℤ)) := by rw [abs_le]; omega
            simp only [hm, ↓reduceIte, h0, h1, h2, decide_true, decide_false]
            decide
          · rw [ih (-(n : ℤ)), ih (-(n : ℤ) - 1), ih (-(n : ℤ) + 1)]
            have h0 : |-(n : ℤ)| ≤ (n : ℤ) := by rw [abs_neg, abs_of_nonneg (by positivity)]
            have h1 : ¬ (|-(n : ℤ) - 1| ≤ (n : ℤ)) := by rw [abs_le]; omega
            have h2 : |-(n : ℤ) + 1| ≤ (n : ℤ) := by rw [abs_le]; omega
            simp only [hm, ↓reduceIte, h0, h1, h2, decide_true, decide_false]
            decide
          · rw [ih ((n : ℤ) + 1), ih ((n : ℤ) + 1 - 1), ih ((n : ℤ) + 1 + 1)]
            have h0 : ¬ (|(n : ℤ) + 1| ≤ (n : ℤ)) := by rw [abs_le]; omega
            have h1 : |(n : ℤ) + 1 - 1| ≤ (n : ℤ) := by rw [abs_le]; omega
            have h2 : ¬ (|(n : ℤ) + 1 + 1| ≤ (n : ℤ)) := by rw [abs_le]; omega
            simp only [hm, ↓reduceIte, h0, h1, h2, decide_true, decide_false]
            decide
          · rw [ih (-((n : ℤ) + 1)), ih (-((n : ℤ) + 1) - 1), ih (-((n : ℤ) + 1) + 1)]
            have h0 : ¬ (|-((n : ℤ) + 1)| ≤ (n : ℤ)) := by rw [abs_le]; omega
            have h1 : ¬ (|-((n : ℤ) + 1) - 1| ≤ (n : ℤ)) := by rw [abs_le]; omega
            have h2 : |-((n : ℤ) + 1) + 1| ≤ (n : ℤ) := by rw [abs_le]; omega
            simp only [hm, ↓reduceIte, h0, h1, h2, decide_true, decide_false]
            decide
      · have hm1 : (n + 1) % 2 = 0 := by omega
        simp only [hm1, ↓reduceIte, hle, decide_true]
        by_cases hmid : |x| ≤ (n : ℤ) - 1
        · have hx0 : ¬ ((n : ℤ) < |x|) := by omega
          have hx1 : ¬ ((n : ℤ) < |x - 1|) := by rw [not_lt, abs_le]; rw [abs_le] at hmid; omega
          have hx2 : ¬ ((n : ℤ) < |x + 1|) := by rw [not_lt, abs_le]; rw [abs_le] at hmid; omega
          rw [ih x, ih (x - 1), ih (x + 1)]
          simp only [hm, Nat.one_ne_zero, ↓reduceIte, hx0, hx1, hx2, decide_false]
          cases state n x (0 + 1) <;> decide
        · have hv : state n x (0 + 1) = true := by
            have h1 : (n : ℤ) < |x| + |(0 + 1 : ℤ)| := by norm_num; omega
            rw [state_outside n x (0 + 1) h1]
            simp [hm]
          rw [hv]
          have hedge : x = (n : ℤ) ∨ x = -(n : ℤ) ∨ x = (n : ℤ) + 1 ∨ x = -((n : ℤ) + 1) := by
            have hgt : (n : ℤ) - 1 < |x| := not_le.mp hmid
            rcases le_or_gt 0 x with hx0 | hx0
            · rw [abs_of_nonneg hx0] at hgt hle'; omega
            · rw [abs_of_neg hx0] at hgt hle'; omega
          rcases hedge with rfl | rfl | rfl | rfl
          · rw [ih (n : ℤ), ih ((n : ℤ) - 1), ih ((n : ℤ) + 1)]
            have h0 : ¬ ((n : ℤ) < |(n : ℤ)|) := by rw [abs_of_nonneg (by positivity)]; omega
            have h1 : ¬ ((n : ℤ) < |(n : ℤ) - 1|) := by rw [not_lt, abs_le]; omega
            have h2 : (n : ℤ) < |(n : ℤ) + 1| := by rw [abs_of_nonneg (by omega)]; omega
            simp only [hm, Nat.one_ne_zero, ↓reduceIte, h0, h1, h2, decide_true, decide_false]
            decide
          · rw [ih (-(n : ℤ)), ih (-(n : ℤ) - 1), ih (-(n : ℤ) + 1)]
            have h0 : ¬ ((n : ℤ) < |-(n : ℤ)|) := by
              rw [abs_neg, abs_of_nonneg (by positivity)]; omega
            have h1 : (n : ℤ) < |-(n : ℤ) - 1| := by rw [abs_of_neg (by omega)]; omega
            have h2 : ¬ ((n : ℤ) < |-(n : ℤ) + 1|) := by rw [not_lt, abs_le]; omega
            simp only [hm, Nat.one_ne_zero, ↓reduceIte, h0, h1, h2, decide_true, decide_false]
            decide
          · rw [ih ((n : ℤ) + 1), ih ((n : ℤ) + 1 - 1), ih ((n : ℤ) + 1 + 1)]
            have h0 : (n : ℤ) < |(n : ℤ) + 1| := by rw [abs_of_nonneg (by omega)]; omega
            have h1 : ¬ ((n : ℤ) < |(n : ℤ) + 1 - 1|) := by rw [not_lt, abs_le]; omega
            have h2 : (n : ℤ) < |(n : ℤ) + 1 + 1| := by rw [abs_of_nonneg (by omega)]; omega
            simp only [hm, Nat.one_ne_zero, ↓reduceIte, h0, h1, h2, decide_true, decide_false]
            decide
          · rw [ih (-((n : ℤ) + 1)), ih (-((n : ℤ) + 1) - 1), ih (-((n : ℤ) + 1) + 1)]
            have h0 : (n : ℤ) < |-((n : ℤ) + 1)| := by rw [abs_of_neg (by omega)]; omega
            have h1 : (n : ℤ) < |-((n : ℤ) + 1) - 1| := by rw [abs_of_neg (by omega)]; omega
            have h2 : ¬ ((n : ℤ) < |-((n : ℤ) + 1) + 1|) := by rw [not_lt, abs_le]; omega
            simp only [hm, Nat.one_ne_zero, ↓reduceIte, h0, h1, h2, decide_true, decide_false]
            decide

private lemma sum_pow_two_rev :
    ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), 2 ^ (n - i) = 2 ^ (n + 1) - 1
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ]
    have h1 : ∑ i ∈ Finset.range (n + 1), 2 ^ (n + 1 - i) =
        2 * ∑ i ∈ Finset.range (n + 1), 2 ^ (n - i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub : n + 1 - i = (n - i) + 1 := by omega
      rw [hsub, pow_succ']
    rw [h1, sum_pow_two_rev n]
    have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
    have hpow : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by rw [pow_succ']
    simp only [Nat.sub_self, pow_zero]
    omega

private lemma a_even (n : ℕ) (hn : 1 < n) (he : n % 2 = 0) :
    (a n : ℤ) = 2 ^ (n + 1) - 1 := by
  have hnat : a n = 2 ^ (n + 1) - 1 := by
    rw [← sum_pow_two_rev n]
    unfold a
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < n + 1 := Finset.mem_range.mp hi
    have habs : |((i : ℤ) - (n : ℤ))| ≤ (n : ℤ) := by
      rw [abs_le]; omega
    rw [state_x_axis n (by omega) _]
    simp [he, habs]
  rw [hnat, Nat.cast_sub Nat.one_le_two_pow]
  push_cast
  rfl

private lemma a_odd (n : ℕ) (hn : 1 < n) (ho : n % 2 = 1) : a n = 0 := by
  unfold a
  apply Finset.sum_eq_zero
  intro i hi
  have hi' : i < n + 1 := Finset.mem_range.mp hi
  have habs : ¬ ((n : ℤ) < |((i : ℤ) - (n : ℤ))|) := by
    rw [not_lt, abs_le]; omega
  rw [state_x_axis n (by omega) _]
  simp [ho, habs]

private lemma a_rec (n : ℕ) (hn : 5 < n) :
    (a n : ℤ) = 5 * a (n - 2) - 4 * a (n - 4) := by
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    have h0 := a_even (m + 4) (by omega) he
    have h2 := a_even (m + 2) (by omega) (by omega)
    have h4 := a_even m (by omega) (by omega)
    simp only [Nat.add_sub_cancel_right]
    have hsub : m + 4 - 2 = m + 2 := by omega
    rw [hsub, h0, h2, h4]
    ring
  · have h0 := a_odd n (by omega) ho
    have h2 := a_odd (n - 2) (by omega) (by omega)
    have h4 := a_odd (n - 4) (by omega) (by omega)
    simp [h0, h2, h4]

private lemma a_zero : a 0 = 1 := by decide
private lemma a_one : a 1 = 1 := by decide

private lemma a_gf :
    PowerSeries.mk (fun n => (a n : ℤ)) *
      ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X)) =
      1 + X + 2 * X ^ 2 - 5 * X ^ 3 + 4 * X ^ 5 := by
  set P : ℤ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℤ))
  have hlhs : P * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X)) =
      P - C (5 : ℤ) * (P * X ^ 2) + C (4 : ℤ) * (P * X ^ 4) := by
    simp only [map_ofNat]
    ring
  have hrhs : (1 : ℤ⟦X⟧) + X + 2 * X ^ 2 - 5 * X ^ 3 + 4 * X ^ 5 =
      1 + X + C (2 : ℤ) * X ^ 2 - C (5 : ℤ) * X ^ 3 + C (4 : ℤ) * X ^ 5 := by
    simp only [map_ofNat]
  rw [hlhs, hrhs]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_one, coeff_X,
    P, coeff_mk]
  match n with
  | 0 => simp [a_zero]
  | 1 => simp [a_one]
  | 2 =>
    have h2 : (a 2 : ℤ) = 7 := by simpa using a_even 2 (by omega) (by omega)
    simp [a_zero, h2]
  | 3 =>
    have h3 : a 3 = 0 := a_odd 3 (by omega) (by omega)
    simp [a_one, h3]
  | 4 =>
    have h2 : (a 2 : ℤ) = 7 := by simpa using a_even 2 (by omega) (by omega)
    have h4 : (a 4 : ℤ) = 31 := by simpa using a_even 4 (by omega) (by omega)
    simp [a_zero, h2, h4]
  | 5 =>
    have h3 : a 3 = 0 := a_odd 3 (by omega) (by omega)
    have h5 : a 5 = 0 := a_odd 5 (by omega) (by omega)
    simp [a_one, h3, h5]
  | k + 6 =>
    split_ifs <;> first | contradiction | omega | linarith [a_rec (k + 6) (by omega)]

end OMA.P_oeis_a282413_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a282413_c2.main :=
  ⟨OMA.P_oeis_a282413_c2.a_even, OMA.P_oeis_a282413_c2.a_odd,
   OMA.P_oeis_a282413_c2.a_rec, OMA.P_oeis_a282413_c2.a_gf⟩
