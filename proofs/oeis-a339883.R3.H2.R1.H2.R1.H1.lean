import OMAReductions.R_oeis_a339883_R3_H2_R1_H2_R1

-- Step oeis-a339883.R3.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a339883.R3.H2.R1.H2.R1
-- Finite check: no x with 300 < x ≤ 600 has phi constant on x, x+6, x+12, x+18
-- (verified by kernel computation), so the implication holds vacuously on this range.

namespace OMA.P_oeis_a339883_R3_H2_R1_H2_R1_H1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem key : ∀ k : Fin 300, ¬ (Nat.totient (k.val + 301 + 6) = Nat.totient (k.val + 301) ∧
    Nat.totient (k.val + 301 + 12) = Nat.totient (k.val + 301) ∧
    Nat.totient (k.val + 301 + 18) = Nat.totient (k.val + 301)) := by
  decide +kernel

end OMA.P_oeis_a339883_R3_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a339883_R3_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a339883_R3_H2_R1_H2_R1.H1
  intro x h1 h2 hs _
  obtain ⟨k, rfl⟩ : ∃ k, x = k + 301 := ⟨x - 301, by omega⟩
  exact absurd hs.2 (OMA.P_oeis_a339883_R3_H2_R1_H2_R1_H1.key ⟨k, by omega⟩)
