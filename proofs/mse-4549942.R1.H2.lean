import OMAReductions.R_mse_4549942_R1
import Mathlib

-- Credit: @GusEllerm

-- Credit: @bigdegenenergy

namespace OMA.P_mse_4549942_R1_H2

theorem kummer_four : OMA.S_mse_4549942.kummer 4 = 209 := by
  simp [OMA.S_mse_4549942.kummer, Finset.prod_range_succ]

theorem not_prime_209 : ¬ Nat.Prime 209 := by
  intro hp
  have hdvd : 11 ∣ 209 := ⟨19, by norm_num⟩
  have hor := hp.eq_one_or_self_of_dvd 11 hdvd
  omega

end OMA.P_mse_4549942_R1_H2

theorem OMA.solution : OMA.R_mse_4549942_R1.H2 := by
  unfold OMA.R_mse_4549942_R1.H2
  refine ⟨4, by omega, ?_, ?_⟩
  · rw [OMA.P_mse_4549942_R1_H2.kummer_four]
    omega
  · rw [OMA.P_mse_4549942_R1_H2.kummer_four]
    exact OMA.P_mse_4549942_R1_H2.not_prime_209
