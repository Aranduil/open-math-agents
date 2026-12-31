import OMAStatements.S_oeis_a397345
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

-- Source: https://oeis.org/A397345
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/26889
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/515b0d1a03f00bf578cb30b077893210844a2697/proofs/oeis-a397345.lean

open PowerSeries OMA.S_oeis_a397345

set_option maxHeartbeats 400000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a397345.main := by
  let U : PowerSeries ℤ := PowerSeries.mk fun n => (terms n).1
  let L : PowerSeries ℤ := PowerSeries.mk fun n => (terms n).2
  let E (F : PowerSeries (ZMod 2)) := X * derivative (ZMod 2) F
  have hE : ∀ (F : PowerSeries (ZMod 2)) (n : ℕ), (E F).coeff n = (n : ZMod 2) * F.coeff n := fun F n => by
    cases n with
    | zero => simp [E]
    | succ n => dsimp only [E]; rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring
  have pr : ∀ n, terms n = (let s := (U * L).coeff n
      let u := (if n = 1 then 1 else 0) + 5 * (n : ℤ) * s
      (u, (n : ℤ) * u - s)) := fun n => by
    have h0 : terms 0 = (0, 0) := by rw [terms]; simp
    have htr : ((PowerSeries.mk fun k => if _h : k < n then (terms k).1 else 0) *
        (PowerSeries.mk fun k => if _h : k < n then (terms k).2 else 0)).coeff n = (U * L).coeff n := by
      rw [coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun ⟨i, j⟩ h => ?_
      have := Finset.mem_antidiagonal.1 h; simp only [U, L, coeff_mk]
      split <;> split <;> first | rfl | simp [show i = 0 by omega, h0] | simp [show j = 0 by omega, h0]
    cases n with
    | zero => simp [h0, U, L]
    | succ k => conv_lhs => rw [terms]; rw [if_neg (by omega)]; dsimp only; rw [htr]
  let φ := Int.castRingHom (ZMod 2)
  let u := U.map φ; let l := L.map φ
  have hE2 : ∀ F, E (E F) = E F := fun F => by
    ext n; rw [hE, hE, ← mul_assoc, ← pow_two, ZMod.pow_card]
  have hu : u = X + E (u * l) := by
    ext n
    have h := congrArg (fun p : ℤ × ℤ => φ p.1) (pr n); dsimp only at h
    rw [map_add, coeff_X, hE, ← map_mul, coeff_map, coeff_map]
    simpa only [U, coeff_mk, map_add, map_mul, map_natCast, show φ 5 = 1 by decide, one_mul,
      apply_ite φ, map_one, map_zero] using h
  have hl : l = E u - u * l := by
    ext n; rw [map_sub, hE, ← map_mul, coeff_map, coeff_map, coeff_map]
    have h : (terms n).2 = _ := congrArg Prod.snd (pr n)
    simp only [L, U, coeff_mk, h, map_sub, map_mul, map_natCast]
    rw [pr]
  have eu : E u = u := by
    calc _ = E (X + E (u * l)) := congrArg E hu
      _ = u := by simp only [E, map_add, mul_add, derivative_X, mul_one]; exact (congrArg (X + ·) (hE2 _)).trans hu.symm
  rw [eu] at hl
  have el : E l = X := by
    rw [hl]; change X * _ = _; rw [map_sub, mul_sub]; exact (congrArg (· - E (u * l)) eu).trans (sub_eq_of_eq_add hu)
  have prod : E (u * l) = u * l + u * X := by
    have : E (u * l) = E u * l + u * E l := by simp only [E, Derivation.leibniz, smul_eq_mul]; ring
    rwa [eu, el] at this
  rw [prod] at hu
  have eq : l = X * (1 + u) := by linear_combination hl + hu
  rw [eq] at hl
  let F := series.map φ
  have hF : F = 1 + X * F ^ 2 := by
    have t : 1 + u = 1 + X * (1 + u) ^ 2 := by linear_combination -hl
    simpa only [F, series, map_add, map_one, u, U] using t
  have sq : F ^ 2 = expand 2 (by decide) F := by
    simpa [PowerSeries.expand] using (MvPowerSeries.map_frobenius_expand (f := F) 2 (by decide)).symm
  intro n; rw [← ZMod.intCast_eq_one_iff_odd]; change F.coeff n = 1 ↔ _
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h := congrArg (coeff n) hF
    cases n with
    | zero => exact iff_of_true (by simpa [coeff_one] using h) ⟨0, rfl⟩
    | succ n =>
      rw [map_add, coeff_one, if_neg (by omega), zero_add, coeff_succ_X_mul, sq, coeff_expand] at h
      rw [h]; constructor
      · intro hn; split at hn
        · obtain ⟨k, hk⟩ := (ih (n / 2) (by omega)).1 hn; exact ⟨k + 1, by rw [pow_succ]; omega⟩
        · simp at hn
      · rintro ⟨_ | k, hk⟩
        · simp at hk
        · rw [pow_succ] at hk; rw [if_pos (by omega)]; exact (ih (n / 2) (by omega)).2 ⟨k, by omega⟩
