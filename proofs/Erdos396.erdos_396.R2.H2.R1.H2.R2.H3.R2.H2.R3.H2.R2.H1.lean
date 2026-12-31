import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R3_H2_R2
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R2.H3.R2.H2.R3.H2.R2.H1
-- Credit: @mjsechrest2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R3_H2_R2.H1 := by
  intro p n hp h
  rw [hp.dvd_iff_one_le_factorization (Nat.centralBinom_pos n).ne', Nat.centralBinom, two_mul,
    Nat.factorization_choose' hp (lt_add_one _)] at h
  obtain ⟨j, hj⟩ := Finset.card_pos.1 h
  simp only [Finset.mem_filter, Finset.mem_Ico] at hj
  by_contra! c
  have k : ∀ j, 2 * (n % p ^ j) < p ^ j := fun j => by
    induction j with
    | zero => simp [Nat.mod_one]
    | succ j ih =>
      rw [Nat.mod_pow_succ, pow_succ]
      nlinarith [Nat.mul_le_mul_left (p ^ j) (Nat.le_sub_one_of_lt (c j)), hp.pos,
        Nat.sub_add_cancel hp.pos, pow_pos hp.pos j]
  have := k j
  omega
