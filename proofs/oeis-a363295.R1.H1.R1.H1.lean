import OMAReductions.R_oeis_a363295_R1_H1_R1

open OMA.S_oeis_a363295

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a363295_R1_H1_R1.H1 := by
  have key : ∀ n : Fin 301, n.val % 2 = 1 → ¬ (2 * n.val < ∑ d ∈ unitaryDivisors n.val, d) := by
    decide +kernel
  intro n h1 h2 ⟨h, _⟩
  exact key ⟨n, by omega⟩ h2 h
