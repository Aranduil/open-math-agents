import OMAReductions.R_Erdos977_erdos_977_variants_stewart_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @TurtlesMaster1

-- Credit: @bigdegenenergy

/-!
The trivial bound: `p ^ v` divides `2 ^ d - 1`, which is positive and less than `2 ^ d`.
-/

namespace OMA.P_Erdos977_erdos_977_variants_stewart_R1_H1_R1_H1_R1_H3

/-- For an odd prime `p`, the multiplicative order of `2` in `ZMod p` is positive. -/
theorem order_pos (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) : 0 < orderOf (2 : ZMod p) := by
  have := Fact.mk hp
  have h20 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  rw [orderOf_pos_iff, isOfFinOrder_iff_pow_eq_one]
  exact ⟨p - 1, by omega, ZMod.pow_card_sub_one_eq_one h20⟩

end OMA.P_Erdos977_erdos_977_variants_stewart_R1_H1_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Erdos977_erdos_977_variants_stewart_R1_H1_R1_H1_R1.H3 := by
  intro p hp hp2
  have hdpos := OMA.P_Erdos977_erdos_977_variants_stewart_R1_H1_R1_H1_R1_H3.order_pos p hp hp2
  set d := orderOf (2 : ZMod p) with hd
  have hlt : 1 < 2 ^ d := Nat.one_lt_two_pow (by omega)
  have hle : p ^ padicValNat p (2 ^ d - 1) ≤ 2 ^ d - 1 :=
    Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  have hlt' : p ^ padicValNat p (2 ^ d - 1) < 2 ^ d := by omega
  have hR : (p : ℝ) ^ padicValNat p (2 ^ d - 1) < (2 : ℝ) ^ d := by exact_mod_cast hlt'
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h := Real.log_lt_log (by positivity) hR
  rwa [Real.log_pow, Real.log_pow] at h
