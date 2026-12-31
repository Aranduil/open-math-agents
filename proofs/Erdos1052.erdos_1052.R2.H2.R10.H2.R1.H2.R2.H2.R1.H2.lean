import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R1_H2_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R1_H2_R2_H2_R1.H2 := by
  intro x h
  by_contra! c
  have e : ∀ i ≤ 6, x i % 7 = (x 0 + i) % 7 := fun i => by
    induction i with
    | zero => simp
    | succ i ih => intro hi; have := c i (by omega); have := ih (by omega); omega
  obtain ⟨m, hm, hd⟩ : ∃ m < 7, 7 ∣ x m :=
    ⟨(7 - x 0 % 7) % 7, by omega, by have := e ((7 - x 0 % 7) % 7) (by omega); omega⟩
  have := (Nat.prime_dvd_prime_iff_eq (by norm_num) (h m hm).1).1 hd
  have := (h m hm).2
  omega
