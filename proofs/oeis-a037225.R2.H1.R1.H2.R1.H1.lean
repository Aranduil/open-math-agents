import OMAReductions.R_oeis_a037225_R2_H1_R1_H2_R1

-- Step oeis-a037225.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a037225.R2.H1.R1.H2.R1
-- Finite check: for 300 < n ≤ 600, whenever φ(2n+1) divides 2n, the number 2n+1 has no
-- divisor strictly between 1 and itself (verified by kernel computation).

namespace OMA.P_oeis_a037225_R2_H1_R1_H2_R1_H1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem key : ∀ k : Fin 300, (2*(k.val+301)+1).totient ∣ 2*(k.val+301) →
    ∀ d : Fin (2*(k.val+301)+1), d.val ∣ 2*(k.val+301)+1 → d.val ≤ 1 := by
  decide +kernel

end OMA.P_oeis_a037225_R2_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a037225_R2_H1_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a037225_R2_H1_R1_H2_R1.H1
  intro n h1 h2 ⟨d, hd, hd1, hd2⟩ ht
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 301 := ⟨n - 301, by omega⟩
  have := OMA.P_oeis_a037225_R2_H1_R1_H2_R1_H1.key ⟨k, by omega⟩ ht ⟨d, hd2⟩ hd
  simp at this
  omega
