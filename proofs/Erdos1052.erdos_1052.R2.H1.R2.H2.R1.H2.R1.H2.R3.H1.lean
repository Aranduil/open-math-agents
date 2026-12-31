import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R1_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R1_H2_R3.H1 := by
  intro p q e hp hodd hdvd
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact (2 < p) := ⟨by have := hp.two_le; omega⟩
  have hneg : (q : ZMod p) ^ e = -1 :=
    eq_neg_of_add_eq_zero_right (by exact_mod_cast (ZMod.natCast_eq_zero_iff _ p).mpr hdvd)
  have hpow2 : (q : ZMod p) ^ (2 * e) = 1 := by rw [mul_comm, pow_mul, hneg]; norm_num
  have hfermat : (q : ZMod p) ^ (p - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one fun h => by
      rcases e with _ | e <;> simp_all [ZMod.neg_one_ne_one.symm]
  refine ⟨(ZMod.natCast_eq_zero_iff _ p).mp ?_, orderOf_dvd_of_pow_eq_one hfermat,
    orderOf_dvd_of_pow_eq_one hpow2, fun hd => ZMod.neg_one_ne_one (hneg ▸ orderOf_dvd_iff_pow_eq_one.mp hd)⟩
  push_cast
  rw [← pow_mod_orderOf, Nat.mod_mod_of_dvd e (orderOf_dvd_of_pow_eq_one hfermat), pow_mod_orderOf, hneg]
  ring
