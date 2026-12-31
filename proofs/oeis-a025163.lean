import OMAStatements.S_oeis_a025163
import Mathlib

open OMA.S_oeis_a025163 Polynomial

private noncomputable abbrev P (x : ℝ) (n : ℕ) := (legendrePoly n).eval x
private noncomputable abbrev D (x : ℝ) (n : ℕ) := (derivative (legendrePoly n)).eval x

private lemma key (x : ℝ) (n : ℕ) :
    (D x (n + 1) = x * D x n + ((n : ℝ) + 1) * P x n) ∧
    (x * D x (n + 1) - D x n = ((n : ℝ) + 1) * P x (n + 1)) ∧
    ((x ^ 2 - 1) * D x (n + 1) = ((n : ℝ) + 1) * (x * P x (n + 1) - P x n)) := by
  induction n with
  | zero => simp [P, D, legendrePoly]; ring
  | succ n ih =>
    obtain ⟨-, hB, hC⟩ := ih
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have pr : ((n : ℝ) + 2) * P x (n + 2) = (2 * n + 3) * x * P x (n + 1) - (n + 1) * P x n := by
      simp [P, legendrePoly]; field_simp
    have dr : ((n : ℝ) + 2) * D x (n + 2) = (2 * n + 3) * (P x (n + 1) + x * D x (n + 1)) - (n + 1) * D x n := by
      simp [P, D, legendrePoly, derivative_smul]; field_simp
    have hA' : D x (n + 2) = x * D x (n + 1) + ((n : ℝ) + 2) * P x (n + 1) :=
      mul_left_cancel₀ h2 (by linear_combination dr + ((n : ℝ) + 1) * hB)
    simp only [show n + 1 + 1 = n + 2 from rfl]
    refine ⟨by push_cast; linear_combination hA', by push_cast; linear_combination x * hA' + hC - pr, by push_cast; linear_combination (x ^ 2 - 1) * hA' + x * hC - x * pr⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a025163.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 from rfl, show m + 2 - 2 = m from rfl]; unfold a
  have hpos : (0 : ℝ) < 2 := by norm_num
  have hxx : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num
  have hRx : (2 : ℝ) ^ ((3 : ℝ) / 2) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) = 2 := by rw [← Real.rpow_add hpos]; norm_num
  rw [show (2 : ℝ) ^ (3 * ((m + 1 : ℕ) : ℝ) / 2 - 1) = (2 : ℝ) ^ (3 * (m : ℝ) / 2 - 1) * (2 : ℝ) ^ ((3 : ℝ) / 2) by rw [← Real.rpow_add hpos]; congr 1; push_cast; ring,
    show (2 : ℝ) ^ (3 * ((m + 2 : ℕ) : ℝ) / 2 - 1) = (2 : ℝ) ^ (3 * (m : ℝ) / 2 - 1) * 8 by rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_add hpos]; congr 1; push_cast; ring]
  generalize (2 : ℝ) ^ (-(1 / 2 : ℝ)) = x at hxx hRx ⊢
  generalize (2 : ℝ) ^ (3 * (m : ℝ) / 2 - 1) = S
  generalize (2 : ℝ) ^ ((3 : ℝ) / 2) = R at hRx ⊢
  obtain ⟨hA1, -, -⟩ := key x (m + 1)
  obtain ⟨-, hB0, -⟩ := key x m
  simp only [show m + 1 + 1 = m + 2 from rfl] at hA1; push_cast at hA1 ⊢
  linear_combination 8 * S * x * (((m : ℝ) + 1) * hA1 - ((m : ℝ) + 2) * hB0) +
    8 * (2 * (m : ℝ) + 3) * S * D x (m + 1) * hxx - 2 * (2 * (m : ℝ) + 3) * S * D x (m + 1) * hRx
