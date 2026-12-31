import OMAReductions.R_oeis_a339930_R1_H2_R1
import Mathlib

-- Step oeis-a339930.R1.H2.R1.H1
-- Credit: @neurofoo
-- Source: https://oeis.org/A339930
-- The private table lemmas through recurrence and the back-reference argument
-- come from the two parent reductions. The latter already proves H1 as escape.
-- Credit: @perturbedmuffin
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/141671 (via LTS Wiki)
-- Credit: @Zihanbubu
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402547 (via LTS Wiki)

open OMA.S_oeis_a339930 Finset

namespace SummedEscape339930

private lemma table_length (k : ℕ) : (table k).length = k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [table, extend, List.length_append, List.length_singleton, ih]

private lemma table_getD_stable {k l i : ℕ} (hkl : k ≤ l) (hi : i < k + 3) :
    (table l).getD i 0 = (table k).getD i 0 := by
  induction l with
  | zero =>
      have hk : k = 0 := by omega
      subst k
      rfl
  | succ l ih =>
      by_cases h : k ≤ l
      · rw [table, extend, List.getD_append _ _ _ _ (by rw [table_length]; omega)]
        exact ih h
      · have he : k = l + 1 := by omega
        subst k
        rfl

private lemma a_eq_table_getD {m k : ℕ} (hm : 1 ≤ m) (hk : m ≤ k + 3) :
    a m = (table k).getD (m - 1) 0 := by
  unfold a
  rcases le_total m k with h | h
  · exact (table_getD_stable h (by omega)).symm
  · exact table_getD_stable h (by omega)

private lemma a_eq_table_getLastD (k : ℕ) : a (k + 3) = (table k).getLastD 0 := by
  rw [a_eq_table_getD (k := k) (by omega) (by omega),
    List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD, table_length]

private lemma recurrence {n : ℕ} (hn : 3 ≤ n) :
    a (n + 1) = a (max 1 (n - 2 - (a n)^2)) + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 3 := ⟨n - 3, by omega⟩
  rw [a_eq_table_getD (k := k + 1) (by omega) (by omega)]
  rw [table, extend, List.getD_append_right _ _ _ _ (by rw [table_length]; omega)]
  rw [table_length, show k + 3 + 1 - 1 - (k + 3) = 0 by omega]
  simp only [List.getD_cons_zero]
  rw [← a_eq_table_getLastD]
  rw [a_eq_table_getD (m := max 1 (k + 3 - 2 - (a (k + 3)) ^ 2))
    (k := k) (by omega) (by omega)]
  have hidx : k + 3 - 2 - (a (k + 3)) ^ 2 - 1 =
      max 1 (k + 3 - 2 - (a (k + 3)) ^ 2) - 1 := by omega
  rw [hidx]

/-- Each step back drops exactly one level. A majorant of the previous
height need not be monotone to give a bound by the sum of the level costs. -/
lemma summed (f : ℕ → ℕ) (h : ∀ n : ℕ, 4 ≤ n → a (n-1) ≤ f (a n)) (n : ℕ) :
    n ≤ 3 + ∑ i ∈ range (a n), (f (i+1)^2 + 3) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 4 ≤ n
    · let p := max 1 (n - 3 - (a (n-1))^2)
      have hp : p < n := by unfold p; omega
      have hr : a n = a p + 1 := by
        have h' := recurrence (n := n-1) (by omega)
        rw [show n-1+1 = n by omega, show n-1-2 = n-3 by omega] at h'
        exact h'
      have hi := ih p hp
      have hl : n ≤ p + 3 + (a (n-1))^2 := by unfold p; omega
      have hg := Nat.pow_le_pow_left (h n hn) 2
      rw [hr] at hg
      rw [hr, Finset.sum_range_succ]
      omega
    · omega

/-- For f(i) = 2i+C the leading coefficient of the index bound drops
from 4 to 4/3. Multiplying by three keeps the formula integral. -/
lemma cubic (C : ℕ) (h : ∀ n : ℕ, 4 ≤ n → a (n-1) ≤ 2*a n + C) (n : ℕ) :
    3*n ≤ 9 + a n * (4*(a n)^2 + (6*C+6)*a n + (3*C^2+6*C+11)) := by
  have formula (m : ℕ) :
      3 * (∑ i ∈ range m, ((2*(i+1)+C)^2 + 3)) =
        m * (4*m^2 + (6*C+6)*m + (3*C^2+6*C+11)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.mul_add 3, ih]
      ring
  have hs := summed (fun i => 2*i+C) h n
  rw [← formula]
  omega

end SummedEscape339930

theorem OMA.solution : OMA.R_oeis_a339930_R1_H2_R1.H1 := by
  intro C h n
  refine le_trans (SummedEscape339930.summed (fun i => 2*i+C) h n) ?_
  apply Nat.add_le_add (le_refl 3)
  calc
    _ ≤ ∑ _i ∈ range (a n), ((2*a n+C)^2+3) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i+1 ≤ a n := Finset.mem_range.mp hi
      have hle : 2*(i+1)+C ≤ 2*a n+C := by omega
      exact Nat.add_le_add (Nat.pow_le_pow_left hle 2) le_rfl
    _ = _ := by simp
