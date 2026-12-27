import OMAStatements.S_oeis_a038663
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

open OMA.S_oeis_a038663 Filter Topology

namespace FibonacciFloorLimit

noncomputable def reciprocal (k : ℕ) : ℝ := 1/(Nat.fib (k+2) : ℝ)

noncomputable def scaled (n k : ℕ) : ℝ := ((n / Nat.fib (k+2) : ℕ) : ℝ)/(n:ℝ)

lemma fib_square_bound (k : ℕ) : (k+1)^2 ≤ 4*Nat.fib (k+2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases small : k < 2
    · interval_cases k <;> decide
    · have hk := Nat.le_fib_add_one (k+1)
      have step := Nat.fib_add_two (n := k+1)
      nlinarith

lemma fib_positive (k : ℕ) : 0 < (Nat.fib (k+2) : ℝ) := by
  exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < k+2)

lemma summable_reciprocal : Summable reciprocal := by
  have hs : Summable (fun k : ℕ => 1/((k:ℝ)+1)^2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun k : ℕ => 1/(k:ℝ)^2) 1).mpr
        (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  apply Summable.of_nonneg_of_le (fun k => by unfold reciprocal; positivity) _ (hs.mul_left 4)
  intro k
  have hk : ((k:ℝ)+1)^2 ≤ 4*(Nat.fib (k+2):ℝ) := by exact_mod_cast fib_square_bound k
  unfold reciprocal
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (fib_positive k) (by positivity)]
  simpa only [one_mul] using hk

-- Each quotient is a floor sampled along the natural numbers.
lemma pointwise (k : ℕ) : Tendsto (fun n => scaled n k) atTop (𝓝 (reciprocal k)) := by
  have h := (tendsto_nat_floor_mul_div_atTop (show 0 ≤ reciprocal k by
    unfold reciprocal; positivity)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa [Function.comp_def, scaled, reciprocal, one_div, inv_mul_eq_div, Nat.floor_div_natCast] using h

lemma summed_limit : Tendsto (fun n : ℕ => value n / (n:ℝ)) atTop (𝓝 (∑' k, reciprocal k)) := by
  have ht := tendsto_tsum_of_dominated_convergence (f := scaled) (g := reciprocal)
    summable_reciprocal pointwise (by
      filter_upwards [eventually_gt_atTop 0] with n hn
      intro k
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ scaled n k by unfold scaled; positivity)]
      unfold scaled reciprocal
      rw [div_le_div_iff₀ (by positivity) (fib_positive k), one_mul]
      exact_mod_cast Nat.div_mul_le_self n (Nat.fib (k+2)))
  simpa only [scaled, tsum_div_const, value] using ht

lemma identify : reciprocalConstant - 1 = ∑' k, reciprocal k := by
  have hs : Summable (fun k : ℕ => 1/(Nat.fib (k+1):ℝ)) :=
    (summable_nat_add_iff 1).mp summable_reciprocal
  unfold reciprocalConstant
  rw [hs.tsum_eq_zero_add]
  simp [reciprocal, Nat.add_assoc]

end FibonacciFloorLimit

open FibonacciFloorLimit

theorem OMA.solution : type_of% @OMA.S_oeis_a038663.main := by
  have pos : 0 < ∑' k, reciprocal k := summable_reciprocal.tsum_pos
    (fun k => by unfold reciprocal; positivity) 0 (by norm_num [reciprocal, Nat.fib])
  have h := summed_limit.div_const (∑' k, reciprocal k)
  rw [div_self pos.ne'] at h
  simpa only [identify, div_div, mul_comm] using h
