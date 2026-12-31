import OMAStatements.S_oeis_a294368
import Mathlib
open goldenRatio Real Filter

theorem OMA.solution : type_of% @OMA.S_oeis_a294368.main := by
  intro a b A B c _ _ _ _ r
  have P n : a (n+1) + a n ≤ a (n+2) ∧ a (n+2) ≤ a (n+1) + a n + 4 * b (n+1) := by
    have : _ ∧ _ ∧ _ := ⟨r (n+2), @B n (n+1), B.add_le_nat n 0⟩
    lia
  have Q n : ¬b n + 2 < b (n+1) := by
    intro
    have Y d := (c (b n + 1 + d % 2) (by lia)).2 fun ⟨j, _⟩ => by
      have := @B j n
      have := @B (n+1) j
      lia +mbtc
    obtain ⟨⟨i, _⟩, ⟨j, _⟩⟩ := Y 0, Y 1
    have : _ ∧ _ ∧ _ ∧ _ ∧ _ := ⟨@B 0 n, @A j i, @A (i+1) j, @A 0 (i-1), P (i-1)⟩
    lia +mbtc
  have p := one_lt_goldenRatio
  apply tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' ?_ (tendsto_pow_const_div_const_pow_of_one_lt 2 p))
  refine eventually_atTop.2 ⟨34,fun n h => ?_⟩
  have H n : 0 < φ ^ n ∧ φ ^ n ≤ a n ∧ |a (n+1) - a n * φ| ≤ 32 * (n+1) ∧ 3*φ < 5 ∧ φ ^ n * φ ≤ a (n+1) ∧ b n ≤ 2 * n + 3 := by
    induction' n with n <;> rify [abs_le, pow_succ] at * <;> split_ands <;> nlinarith [P n, Q n, goldenRatio_sq]
  have ⟨q, g, t, _⟩ := H n
  rw [div_sub' (q.trans_le g).ne', norm_div, Real.norm_natCast]
  gcongr
  apply t.trans
  rify at h
  nlinarith
