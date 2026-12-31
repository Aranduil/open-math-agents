import OMAReductions.R_JugglerConjecture_juggler_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

/-
Every odd starting value from 601 to 1199 reaches 1 in at most 80 steps.
The computation uses integer square roots. Each proposed root is checked
against both adjacent squares, so the proof needs no convergence bound
for Newton's method.
-/

namespace OMA.JugglerBand

open JugglerConjecture (jugglerStep)

private def radicand (n : ℕ) : ℕ :=
  if n % 2 = 0 then n else n ^ 3

private theorem step_eq (n : ℕ) : jugglerStep n = Nat.sqrt (radicand n) := by
  unfold jugglerStep radicand
  by_cases h : n % 2 = 0
  · rw [if_pos (Nat.even_iff.mpr h), if_pos h, ← Real.sqrt_eq_rpow,
      Real.nat_floor_real_sqrt_eq_nat_sqrt]
  · rw [if_neg (mt Nat.even_iff.mp h), if_neg h,
      show (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) * (1 / 2) by norm_num,
      Real.rpow_natCast_mul (Nat.cast_nonneg n), ← Nat.cast_pow,
      ← Real.sqrt_eq_rpow, Real.nat_floor_real_sqrt_eq_nat_sqrt]

private theorem step_one : jugglerStep 1 = 1 := by
  rw [step_eq]
  norm_num [radicand]

-- Search for a power of two just above the square root.
private def seed (m : ℕ) : ℕ → ℕ → ℕ
  | 0, x => 2 * x
  | k + 1, x =>
    let y := x * 2 ^ (2 ^ k)
    seed m k (if y * y ≤ m then y else x)

private def newton (m : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x =>
    if x * x ≤ m then x else newton m k ((x + m / x) / 2)

private def guess (n : ℕ) : ℕ :=
  let m := radicand n
  newton m 12 (seed m (if m < 2 ^ 64 then 5 else 10) 1)

private def check : ℕ → ℕ → Bool
  | 0, n => decide (n = 1)
  | k + 1, n =>
    if n = 1 then true else
      let r := guess n
      decide (r * r ≤ radicand n ∧ radicand n < (r + 1) * (r + 1)) &&
        check k r

private theorem check_spec (k n : ℕ) (h : check k n = true) :
    jugglerStep^[k] n = 1 := by
  induction k generalizing n with
  | zero => simpa [check] using h
  | succ k ih =>
    by_cases hn : n = 1
    · subst n
      exact Function.iterate_fixed step_one _
    rw [check, if_neg hn] at h
    have hc := Bool.and_eq_true_iff.mp h
    have hr : guess n = jugglerStep n := by
      rw [step_eq]
      exact Nat.eq_sqrt.mpr (of_decide_eq_true hc.1)
    rw [Function.iterate_succ_apply, ← hr]
    exact ih _ hc.2

set_option maxRecDepth 16384 in
private theorem checkedBand : ∀ i : Fin 300, check 80 (601 + 2 * i.val) = true := by
  decide +kernel

end OMA.JugglerBand

open OMA.JugglerBand JugglerConjecture in
theorem OMA.solution :
    OMA.R_JugglerConjecture_juggler_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n k hlo hhi _ ho hk _ hperiod
  obtain ⟨j, hj⟩ := ho
  let i : Fin 300 := ⟨j - 300, by omega⟩
  have hi : 601 + 2 * i.val = n := by dsimp [i]; omega
  have ht : jugglerStep^[80] n = 1 := by
    rw [← hi]
    exact check_spec _ _ (checkedBand i)
  have hb : jugglerStep^[k * 80] n = n := by
    rw [Function.iterate_mul]
    exact Function.iterate_fixed hperiod 80
  have he : k * 80 = (k * 80 - 80) + 80 := by omega
  rw [he, Function.iterate_add_apply, ht, Function.iterate_fixed step_one] at hb
  omega
