import OMAStatements.S_oeis_a304119_c2

-- Reduction oeis-a304119-c2.R1 of A304119: Numerators of record low values of the ratio n*3^A006667(n)/2^A006666(n).
-- Credit: @thatoneguy006
-- Source: https://oeis.org/A304119 and https://oeis.org/A127789

namespace OMA.R_oeis_a304119_c2_R1

open OMA.S_oeis_a304119_c2

/-- Up to 2^25, retain a stronger lower bound away from multiples of three. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 33554432 → (∃ j : ℕ, step^[j] n = 1) →
    (1840049047529878113 / 2305843009213693952 : ℚ) ≤ ratio n ∧ ratio n ≤ 1 ∧
    (n % 3 ≠ 0 → (798089675 / 1000000000 : ℚ) ≤ ratio n)

/-- Bound the accumulated loss from odd departures strictly above the cutoff. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → (∃ j : ℕ, step^[j] n = 1) →
    (∀ i < k, 33554432 < step^[i] n) →
    (∑ i ∈ Finset.range k, if step^[i] n % 2 = 0 then (0 : ℚ)
      else 1 / (3 * (step^[i] n : ℚ) + 1)) ≤ 11979 / 100000000

/-- The ratio is unchanged by halving and loses the fraction 1/(3n+1) on an odd step. -/
def H3 : Prop :=
  ∀ n : ℕ, 1 < n → (∃ j : ℕ, step^[j] n = 1) →
    ratio n = (1 - (if n % 2 = 0 then (0 : ℚ) else 1 / (3 * (n : ℚ) + 1))) *
      ratio (step n)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a304119_c2.main := by
  intro small high recurrence
  let c : ℚ := 1840049047529878113 / 2305843009213693952
  let b : ℚ := 798089675 / 1000000000
  let loss (x : ℕ) : ℚ := if x % 2 = 0 then 0 else 1 / (3 * (x : ℚ) + 1)
  let total (x k : ℕ) : ℚ := ∑ i ∈ Finset.range k, loss (step^[i] x)
  have bpos : 0 ≤ b := by norm_num [b]
  have budget : c ≤ b * (1 - 11979 / 100000000) := by norm_num [c, b]
  -- Carry the extra margin backwards from the first landing, only at units modulo 3.
  have propagate : ∀ k n : ℕ, 1 ≤ n → (∃ j : ℕ, step^[j] n = 1) →
      step^[k] n ≤ 33554432 → (∀ i < k, 33554432 < step^[i] n) →
      c ≤ ratio n ∧ ratio n ≤ 1 ∧ (n % 3 ≠ 0 → b * (1 - total n k) ≤ ratio n) := by
    intro k
    induction k with
    | zero =>
      intro n pos hit landed _
      obtain ⟨lo, hi, margin⟩ := small n pos landed hit
      exact ⟨lo, hi, fun u => by simpa [total, b] using margin u⟩
    | succ k ih =>
      intro n pos hit landed before
      have above : 33554432 < n := before 0 (Nat.zero_lt_succ k)
      have nextPos : 1 ≤ step n := by unfold step; split <;> omega
      have nextHit : ∃ j : ℕ, step^[j] (step n) = 1 := by
        obtain ⟨j, hj⟩ := hit
        cases j with
        | zero => change n = 1 at hj; omega
        | succ j => exact ⟨j, by simpa only [Function.iterate_succ_apply] using hj⟩
      rw [Function.iterate_succ_apply] at landed
      have tail := ih (step n) nextPos nextHit landed (fun i lt => by
        simpa only [Function.iterate_succ_apply] using before (i+1) (Nat.succ_lt_succ lt))
      have add : total n (k+1) = total (step n) k + loss n := by
        simp only [total, Finset.sum_range_succ', Function.iterate_succ_apply,
          Function.iterate_zero_apply]
      have eqn : ratio n = (1 - loss n) * ratio (step n) := recurrence n (by omega) hit
      by_cases even : n % 2 = 0
      · have zero : loss n = 0 := by simp [loss, even]
        rw [zero, sub_zero, one_mul] at eqn
        rw [eqn, add, zero, add_zero]
        exact ⟨tail.1, tail.2.1, fun u => tail.2.2 (by simp only [step, if_pos even]; omega)⟩
      · have unit : step n % 3 ≠ 0 := by simp only [step, if_neg even]; omega
        have low : 0 ≤ loss n := by simp only [loss, if_neg even]; positivity
        have upper : loss n ≤ 1 := by
          simp only [loss, if_neg even]
          apply (div_le_iff₀ (show (0 : ℚ) < 3 * (n : ℚ) + 1 by positivity)).2
          rw [one_mul]
          exact le_add_of_nonneg_left (by positivity)
        have nonneg := sub_nonneg.mpr upper
        have rest : 0 ≤ total (step n) k := by
          apply Finset.sum_nonneg
          intro i _
          dsimp only [loss]
          split
          · exact le_rfl
          · positivity
        have margin : b * (1 - total n (k+1)) ≤ ratio n := by
          rw [add, eqn]
          calc
            _ = (1 - loss n) * (b * (1 - total (step n) k)) -
                loss n * (b * total (step n) k) := by ring
            _ ≤ (1 - loss n) * (b * (1 - total (step n) k)) :=
              sub_le_self _ (mul_nonneg low (mul_nonneg bpos rest))
            _ ≤ _ := mul_le_mul_of_nonneg_left (tail.2.2 unit) nonneg
        have bound : total n (k+1) ≤ 11979 / 100000000 := high n (k+1) pos hit before
        refine ⟨budget.trans ((mul_le_mul_of_nonneg_left (sub_le_sub_left bound 1) bpos).trans
          margin), ?_, fun _ => margin⟩
        rw [eqn]
        exact (mul_le_mul_of_nonneg_left tail.2.1 nonneg).trans
          (by rw [mul_one]; exact sub_le_self _ low)
  intro n pos hit
  have enters : ∃ k : ℕ, step^[k] n ≤ 33554432 := by
    obtain ⟨k, hk⟩ := hit
    exact ⟨k, by rw [hk]; norm_num⟩
  have result := propagate (Nat.find enters) n pos hit (Nat.find_spec enters)
    (fun i hi => lt_of_not_ge (Nat.find_min enters hi))
  exact ⟨result.1, result.2.1⟩

end OMA.R_oeis_a304119_c2_R1
