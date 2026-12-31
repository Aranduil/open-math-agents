import OMAReductions.R_mse_4157573_c2_R1
import Mathlib

-- Credit: @GusEllerm

-- Credit: @bigdegenenergy

namespace OMA.P_mse_4157573_c2_R1_H1

lemma pow_mod_four_eq_one (p k : ℕ) (hp : p % 4 = 1) : p ^ k % 4 = 1 := by
  induction k with
  | zero => rfl
  | succ n ih =>
    have hstep : p ^ (n + 1) = p ^ n * p := by ring
    calc p ^ (n + 1) % 4
      _ = (p ^ n * p) % 4 := by rw [hstep]
      _ = ((p ^ n % 4) * (p % 4)) % 4 := by rw [Nat.mul_mod]
      _ = (1 * 1) % 4 := by rw [ih, hp]
      _ = 1 := rfl

lemma sq_mod_four_of_odd (m : ℕ) (hm : Odd m) : m ^ 2 % 4 = 1 := by
  rcases hm with ⟨t, rfl⟩
  have h : (2 * t + 1) ^ 2 = 4 * (t * t + t) + 1 := by ring
  rw [h]
  omega

end OMA.P_mse_4157573_c2_R1_H1

theorem OMA.solution : OMA.R_mse_4157573_c2_R1.H1 := by
  intro p k m _hp hp4 _hk4 _hcop hodd _hperf hsub
  have hm_odd : Odd m := Odd.of_dvd_nat hodd ⟨p ^ k * m, by ring⟩
  have hm4 : m ^ 2 % 4 = 1 := OMA.P_mse_4157573_c2_R1_H1.sq_mod_four_of_odd m hm_odd
  have hp4k : p ^ k % 4 = 1 := OMA.P_mse_4157573_c2_R1_H1.pow_mod_four_eq_one p k hp4
  omega
