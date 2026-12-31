import OMAStatements.S_oeis_a257843
import Mathlib

-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.P257843
open OMA.S_oeis_a257843

private def good (x y z : ℕ) : Bool :=
  (23 < x || (x == 23 && (690 < y || (y == 690 && 61410 ≤ z)))) && z ≤ 108936

private def check : Bool :=
  (List.range' 23 44).all fun x =>
    (List.range' (x + 1) (178 * x / (4 * x - 89) - x)).all fun y =>
      let D := 4 * x * y - 89 * x - 89 * y
      !(decide (89 * x + 89 * y < 4 * x * y) && (89 * x * y) % D == 0 && decide (y < 89 * x * y / D)) ||
        good x y (89 * x * y / D)

private lemma check_true : check = true := by decide +kernel

private lemma good_of_sol {a b c : ℕ} (h : Sol 89 a b c) : good a b c = true := by
  obtain ⟨ha, hab, hbc, heq⟩ := h
  have hb : 0 < b := ha.trans hab; have hc : 0 < c := hb.trans hbc
  have E : 4 * a * b * c = 89 * (b * c + a * c + a * b) := by
    have : (a : ℚ) ≠ 0 := by positivity
    have : (b : ℚ) ≠ 0 := by positivity
    have : (c : ℚ) ≠ 0 := by positivity
    field_simp at heq
    exact_mod_cast (by linear_combination heq : (4 : ℚ) * a * b * c = 89 * (b * c + a * c + a * b))
  have a_lo : 23 ≤ a := by
    have := Nat.lt_of_mul_lt_mul_right (show 89 * (b * c) < 4 * a * (b * c) by nlinarith [mul_pos hb hc, mul_pos ha hc, mul_pos ha hb])
    omega
  have a_hi : a ≤ 66 := by
    have := Nat.lt_of_mul_lt_mul_right (show 4 * a * (b * c) < 267 * (b * c) by nlinarith [mul_lt_mul_of_pos_right hab hc, mul_lt_mul_of_pos_left hbc ha, mul_pos hb hc])
    omega
  have hy : 4 * a * b < 89 * b + 178 * a :=
    Nat.lt_of_mul_lt_mul_right (show 4 * a * b * c < (89 * b + 178 * a) * c by nlinarith [mul_lt_mul_of_pos_left hbc (show 0 < 89 * a by omega)])
  have hg : 89 * a + 89 * b < 4 * a * b :=
    Nat.lt_of_mul_lt_mul_right (show (89 * a + 89 * b) * c < 4 * a * b * c by nlinarith [mul_pos ha hb])
  set D := 4 * a * b - 89 * a - 89 * b with hD
  have hcD : 89 * a * b = c * D := by
    rw [hD, Nat.mul_sub, Nat.mul_sub]
    have : c * (4 * a * b) = 89 * a * b + c * (89 * a) + c * (89 * b) := by nlinarith
    omega
  have hz : 89 * a * b / D = c := by rw [hcD, Nat.mul_div_cancel _ (by omega)]
  have hmod : 89 * a * b % D = 0 := by rw [hcD]; simp
  have hb_hi : b ≤ 178 * a / (4 * a - 89) := by
    rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_sub]
    have : b * (4 * a) = 4 * a * b := by ring
    omega
  have hc0 := check_true
  simp only [check, List.all_eq_true, List.mem_range'_1] at hc0
  have := hc0 a (by omega) b (by omega)
  simp only [← hD, hz, hg, hmod, hbc, decide_true, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or] at this
  exact this

end OMA.P257843

open OMA.S_oeis_a257843 OMA.P257843 in
theorem OMA.solution : type_of% @OMA.S_oeis_a257843.main := by
  have s1 : Sol 89 23 690 61410 := ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have s2 : Sol 89 24 306 108936 := ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hgood : ∀ a b c, Sol 89 a b c → LexLE 23 690 61410 a b c ∧ c ≤ 108936 := fun a b c h => by
    have := good_of_sol h
    simp only [good, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    unfold LexLE; omega
  exact ⟨⟨s1, fun a b c h => (hgood a b c h).1⟩, ⟨s2, fun a b c h => (hgood a b c h).2⟩,
    23, 690, 61410, 24, 306, 108936, ⟨s1, fun a b c h => (hgood a b c h).1⟩,
    ⟨s2, fun a b c h => (hgood a b c h).2⟩, by decide⟩
