import OMAReductions.R_mse_1697145_c2_R1
import Mathlib

-- Credit: @GusEllerm

-- Credit: @bigdegenenergy

namespace OMA.P_mse_1697145_c2_R1_H2

lemma pow_mod_three_eq_one (a n : ℕ) (ha3 : a % 3 = 1) : a ^ n % 3 = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, Nat.mul_mod, ih, ha3]

end OMA.P_mse_1697145_c2_R1_H2

theorem OMA.solution : OMA.R_mse_1697145_c2_R1.H2 := by
  intro a _ha _he ha3 k hk_odd hk3
  refine Set.Finite.subset Set.finite_empty ?_
  intro n hn
  change (k * a ^ n + 1).Prime at hn
  change False
  have hpow : a ^ n % 3 = 1 := OMA.P_mse_1697145_c2_R1_H2.pow_mod_three_eq_one a n ha3
  have hpos : 1 ≤ a ^ n := by omega
  rcases hk_odd with ⟨j, rfl⟩
  have hk5 : 5 ≤ 2 * j + 1 := by omega
  have hmul3 : ((2 * j + 1) * a ^ n) % 3 = 2 := by
    rw [Nat.mul_mod, hk3, hpow]
  have hdvd : 3 ∣ (2 * j + 1) * a ^ n + 1 := by omega
  have hge : 5 * 1 ≤ (2 * j + 1) * a ^ n := Nat.mul_le_mul hk5 hpos
  have hor : 3 = 1 ∨ 3 = (2 * j + 1) * a ^ n + 1 := hn.eq_one_or_self_of_dvd 3 hdvd
  omega
