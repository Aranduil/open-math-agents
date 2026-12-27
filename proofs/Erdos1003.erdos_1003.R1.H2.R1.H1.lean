import OMAReductions.R_Erdos1003_erdos_1003_R1_H2_R1
open Nat

namespace Erdos1003H1

theorem ckh1 (ν0 : _) (h : Nat.Prime ν0 := by norm_num) :
    Nat.Prime ν0 := h

private theorem pf_5186 : (5186 : ℕ).primeFactors = {2, 2593} := by
  have h5186 : (5186 : ℕ) = 2 * 2593 := by norm_num
  have hp2 := ckh1 2
  have hp2593 := ckh1 2593
  rw [h5186, primeFactors_mul (by norm_num) (by norm_num),
      hp2.primeFactors, hp2593.primeFactors]
  ext x; simp

private theorem pf_5187 : (5187 : ℕ).primeFactors = {3, 7, 13, 19} := by
  have h5187 : (5187 : ℕ) = 3 * (7 * (13 * 19)) := by norm_num
  have hp3 := ckh1 3
  have hp7 := ckh1 7
  have hp13 := ckh1 13
  have hp19 := ckh1 19
  rw [h5187,
      primeFactors_mul (by norm_num) (by norm_num),
      primeFactors_mul (by norm_num) (by norm_num),
      primeFactors_mul (by norm_num) (by norm_num),
      hp3.primeFactors, hp7.primeFactors, hp13.primeFactors, hp19.primeFactors]
  ext x; simp; tauto

end Erdos1003H1

theorem OMA.solution : OMA.R_Erdos1003_erdos_1003_R1_H2_R1.H1 := by
  intro N hN
  refine ⟨5186, by omega, by omega, ?_⟩
  rw [Erdos1003H1.pf_5186, show (5186 : ℕ) + 1 = 5187 by norm_num, Erdos1003H1.pf_5187]
  decide
