import OMAReductions.R_oeis_a223087_R1_H2_R1

-- Reduction oeis-a223087.R1.H2.R1.H2.R1 of step oeis-a223087.R1.H2.R1.H2
-- Credit: @Zihanbubu
-- Source: https://oeis.org/A223087 (N. J. A. Sloane)
-- Lean statement by Sudharsan Rajendiran.

namespace OMA.R_oeis_a223087_R1_H2_R1_H2_R1

open OMA.S_oeis_a223087 Finset

/-- A prefix with at least four even inputs per nine steps yields a
uniform exponential lower bound, regardless of their ordering. -/
def H1 : Prop := ∀ k : ℕ,
    4*k ≤ ((range (9*k)).filter (fun j => f^[j] 80 % 2 = 0)).card →
    80 * (((8:ℝ)/11)^9 * (33/16)^4)^k ≤ (f^[9*k] 80 : ℝ)

/-- Open parity statistic. Only cofinally many prefixes are needed. -/
def H2 : Prop := ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
    4*k ≤ ((range (9*k)).filter (fun j => f^[j] 80 % 2 = 0)).card

/-- Keep 8 but omit 9. This avoids the small cycle through 4,5,6,7,9.
The least odd ratio on the resulting invariant set occurs at 11. -/
theorem region (n : ℕ) : f^[n] 80 = 8 ∨ 10 ≤ f^[n] 80 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    generalize f^[n] 80 = x at ih ⊢
    unfold f
    split_ifs <;> omega

theorem lower (n : ℕ) :
    80 * ((8:ℝ)/11)^n *
      (33/16)^((range n).filter (fun j => f^[j] 80 % 2 = 0)).card ≤ (f^[n] 80 : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := region n
    rw [Function.iterate_succ_apply', range_add_one]
    by_cases he : f^[n] 80 % 2 = 0
    · have H : 3 * f^[n] 80 ≤ 2 * f (f^[n] 80) := by
        generalize f^[n] 80 = x at h he ⊢
        unfold f
        rw [if_pos he]
        omega
      have H' : 3 * (f^[n] 80 : ℝ) ≤ 2 * (f (f^[n] 80) : ℝ) := by exact_mod_cast H
      rw [filter_insert, if_pos he, card_insert_of_notMem (by simp), pow_succ, pow_succ]
      linarith only [ih,H']
    · have H : 8 * f^[n] 80 ≤ 11 * f (f^[n] 80) := by
        generalize f^[n] 80 = x at h he ⊢
        unfold f
        split_ifs <;> omega
      have H' : 8 * (f^[n] 80 : ℝ) ≤ 11 * (f (f^[n] 80) : ℝ) := by exact_mod_cast H
      rw [filter_insert, if_neg he, pow_succ]
      linarith only [ih,H']

theorem prefix_bound : H1 := by
  intro k hk
  rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 33/16) hk)
    (by positivity)) (lower (9*k))

theorem main : H1 → H2 → OMA.R_oeis_a223087_R1_H2_R1.H2 := by
  intro growth counts n _ hn eq
  have per : Function.IsPeriodicPt f (n-1) 80 := eq
  let M : ℕ := ∑ j ∈ range (n-1), f^[j] 80
  have bound (j : ℕ) : f^[j] 80 ≤ M := by
    rw [← per.iterate_mod_apply j]
    exact single_le_sum (f := fun l => f^[l] 80) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (Nat.mod_lt j (by omega)))
  let q : ℝ := (8/11)^9 * (33/16)^4
  have hq : 1 < q := by norm_num [q]
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (M : ℝ) hq
  obtain ⟨k,hk,hE⟩ := counts K
  have upper : 80 * q^k ≤ (M : ℝ) :=
    le_trans (growth k hE) (by exact_mod_cast bound (9*k))
  have low : (M : ℝ) < q^k := lt_of_lt_of_le hK (pow_le_pow_right₀ hq.le hk)
  linarith only [low,upper,Nat.cast_nonneg (α := ℝ) M]

end OMA.R_oeis_a223087_R1_H2_R1_H2_R1
