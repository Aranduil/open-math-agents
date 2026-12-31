import OMAReductions.R_mo_504128_c2_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

open Finset Filter OMA.S_mo_504128_c2
open scoped ArithmeticFunction Topology

open OMA.R_mo_504128_c2_R1

namespace GreenTransfer

private theorem split_sum {x j : ℕ} (hj : j ≤ x) (w : ℕ → ℝ) :
    (∑ k ∈ Icc 1 x, if k ≤ j then w k else 0) = ∑ k ∈ Icc 1 j, w k := by
  rw [← sum_filter]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext k
  simp only [mem_filter, mem_Icc]
  omega

private theorem below {x : ℕ} {y : ℝ} (hy : 1 ≤ y) : ⌊(x : ℝ) / y⌋₊ ≤ x := by
  have h := Nat.floor_le (show 0 ≤ (x : ℝ) / y by positivity)
  exact Nat.cast_le (α := ℝ) |>.mp (h.trans (div_le_self (by positivity) hy))

private theorem harm (x : ℕ) :
    (∑ k ∈ Icc 1 x, (k : ℝ)⁻¹) ≤ 1 + Real.log x := by
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    using harmonic_le_one_add_log x

private theorem tail {x : ℕ} {y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (∑ k ∈ Icc 1 x, if k ≤ ⌊(x : ℝ)/y⌋₊ then 0 else (k : ℝ)⁻¹) ≤ 1 + Real.log y := by
  let j := ⌊(x : ℝ)/y⌋₊
  have hxl : 0 < (x : ℝ) := by exact_mod_cast hx
  have hyl : 0 < y := by linarith
  have low := log_le_harmonic_floor ((x : ℝ)/y) (by positivity)
  rw [Real.log_div hxl.ne' hyl.ne'] at low
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at low
  have e : (∑ k ∈ Icc 1 x, if k ≤ j then 0 else (k : ℝ)⁻¹) +
      (∑ k ∈ Icc 1 j, (k : ℝ)⁻¹) = ∑ k ∈ Icc 1 x, (k : ℝ)⁻¹ := by
    rw [← split_sum (show j ≤ x from below hy), ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    split <;> simp
  dsimp [j] at e
  linarith [harm x]

private theorem remove_log {x : ℕ} {y : ℝ} {A : Finset ℕ} {a : ℕ → ℝ}
    (hy : 1 + Real.log x ≤ y) (ha : A ⊆ Icc 1 x) (hb : ∀ n ∈ A, |a n| ≤ 1) :
    |(∑ n ∈ A, a n) * Real.log x - ∑ n ∈ A, a n * Real.log n| ≤
      x * (1 + Real.log y) := by
  let j := ⌊(x : ℝ)/y⌋₊
  have hx0 := Real.log_natCast_nonneg x
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hyl := Real.log_nonneg hy1
  have hj : (j : ℝ) * Real.log x ≤ x := by
    have le : (j : ℝ) ≤ (x : ℝ)/y := Nat.floor_le (by positivity)
    exact (mul_le_mul_of_nonneg_left (show Real.log x ≤ y by linarith) (Nat.cast_nonneg j)).trans
      ((le_div_iff₀ hy0).mp le)
  rw [sum_mul, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ A, (Real.log y + if n ≤ j then Real.log x else 0) := by
      apply sum_le_sum
      intro n hn
      have h := mem_Icc.mp (ha hn)
      have np : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from h.1)
      have xp : 0 < (x : ℝ) := np.trans_le (Nat.cast_le.mpr h.2)
      have d := sub_nonneg.mpr (Real.log_le_log np (Nat.cast_le.mpr h.2))
      rw [← mul_sub, abs_mul, abs_of_nonneg d]
      apply (mul_le_of_le_one_left d (hb n hn)).trans
      split
      · linarith [Real.log_natCast_nonneg n]
      · next ho =>
        have e : (x : ℝ) / y < n := (Nat.floor_lt (by positivity)).mp (not_le.mp ho)
        have t := Real.log_le_log (by positivity : 0 < (x : ℝ)/y) e.le
        rw [Real.log_div xp.ne' hy0.ne'] at t
        linarith
    _ ≤ ∑ n ∈ Icc 1 x, (Real.log y + if n ≤ j then Real.log x else 0) := by
      apply sum_le_sum_of_subset_of_nonneg ha
      intro n _ _
      split <;> linarith
    _ ≤ _ := by
      rw [sum_add_distrib, split_sum (show j ≤ x from below hy1) (fun _ => Real.log x)]
      simp only [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      linarith

private theorem inner {x : ℕ} {y : ℝ} {P : ℕ → ℝ}
    (hx : 1 ≤ x) (hy : 1 + Real.log x ≤ y)
    (ht : ∀ t : ℕ, t ≤ x → |P t| ≤ (t : ℝ) * Real.log t)
    (hl : ∀ t : ℕ, t ≤ x → y ≤ (t : ℝ) + 1 → |P t| * (1 + Real.log x) ≤ t) :
    (∑ k ∈ Icc 1 x, |P (x/k)|) ≤ (x : ℝ) + x * Real.log y * (1 + Real.log y) := by
  have hx0 := Real.log_natCast_nonneg x
  have hx1 : 0 < 1 + Real.log x := by linarith
  have hy1 : 1 ≤ y := by linarith
  have hyl := Real.log_nonneg hy1
  have hy0 : 0 < y := by linarith
  let j := ⌊(x : ℝ)/y⌋₊
  calc
    _ ≤ ∑ k ∈ Icc 1 x, ((x : ℝ)/(1 + Real.log x) * (k : ℝ)⁻¹ +
        (x : ℝ) * Real.log y * (if k ≤ j then 0 else (k : ℝ)⁻¹)) := by
      apply sum_le_sum
      intro k hk
      obtain ⟨hk0,hkx⟩ := mem_Icc.mp hk
      have hp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k from hk0)
      have hd : 0 < x/k := Nat.div_pos hkx hk0
      have hd' : 0 < ((x/k : ℕ) : ℝ) := by exact_mod_cast hd
      have hlt := Nat.div_le_self x k
      have hle : ((x/k : ℕ) : ℝ) ≤ (x : ℝ)/k := Nat.cast_div_le
      by_cases h : y ≤ ((x/k : ℕ) : ℝ) + 1
      · apply le_add_of_le_of_nonneg _ (by split <;> positivity)
        rw [div_mul_eq_mul_div, ← div_eq_mul_inv]
        exact (le_div_iff₀ hx1).mpr ((hl _ hlt h).trans hle)
      · have hk' : ¬ k ≤ j := by
          intro he
          have hh : (k : ℝ) ≤ (x : ℝ)/y :=
            (Nat.cast_le.mpr he).trans (Nat.floor_le (by positivity))
          have hh' := (le_div_iff₀ hp).mpr
            (show y * k ≤ x by rw [mul_comm]; exact (le_div_iff₀ hy0).mp hh)
          have hf := Nat.lt_floor_add_one ((x : ℝ)/k)
          rw [Nat.floor_div_natCast, Nat.floor_natCast] at hf
          exact h (hh'.trans hf.le)
        rw [if_neg hk']
        apply le_add_of_nonneg_of_le (by positivity)
        have hu := Real.log_le_log hd' (show ((x/k : ℕ) : ℝ) ≤ y by linarith)
        calc
          _ ≤ ((x/k : ℕ) : ℝ) * Real.log (x/k : ℕ) := ht _ hlt
          _ ≤ ((x : ℝ)/k) * Real.log y :=
            mul_le_mul hle hu (Real.log_natCast_nonneg _) (by positivity)
          _ = _ := by rw [div_eq_mul_inv]; ring
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      apply add_le_add
      · apply (mul_le_mul_of_nonneg_left (harm x)
          (show 0 ≤ (x : ℝ)/(1 + Real.log x) by positivity)).trans
        rw [div_mul_cancel₀ _ hx1.ne']
      · exact mul_le_mul_of_nonneg_left (tail hx hy1) (by positivity)

theorem bound : OMA.R_mo_504128_c2_R1.H3 := by
  intro x y A a P hx hy ha hb he ht hl
  have hyl : 0 ≤ Real.log y := Real.log_nonneg (by linarith [Real.log_natCast_nonneg x])
  have hxl := Real.log_natCast_nonneg x
  have hw : |∑ n ∈ A, a n * Real.log n| ≤
      (x : ℝ) + x * Real.log y * (1 + Real.log y) := by
    rw [he]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ n ∈ A, |P (x/n)| := by
        apply sum_le_sum
        intro n h
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hb n h)
      _ ≤ ∑ n ∈ Icc 1 x, |P (x/n)| :=
        sum_le_sum_of_subset_of_nonneg ha fun _ _ _ => abs_nonneg _
      _ ≤ _ := inner hx hy ht hl
  calc
    _ = |(∑ n ∈ A, a n) * Real.log x| := by rw [abs_mul, abs_of_nonneg hxl]
    _ ≤ |(∑ n ∈ A, a n) * Real.log x - ∑ n ∈ A, a n * Real.log n| +
        |∑ n ∈ A, a n * Real.log n| := by
      exact le_trans (le_of_eq (congrArg abs (sub_add_cancel _ _)).symm) (abs_add_le _ _)
    _ ≤ (x : ℝ) * (1 + Real.log y) + (x + x * Real.log y * (1 + Real.log y)) :=
      add_le_add (remove_log hy ha hb) hw
    _ ≤ _ := by
      have h : 0 ≤ (x : ℝ) * (2 + 6 * Real.log y + 3 * (Real.log y)^2) := by positivity
      linarith

end GreenTransfer

theorem OMA.solution : OMA.R_mo_504128_c2_R1.H3 := GreenTransfer.bound
