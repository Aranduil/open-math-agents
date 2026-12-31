import OMAReductions.R_wp_new_mersenne_conjecture_R2_H1_R1_H2_R1
import Mathlib

-- Target step: wp-new-mersenne-conjecture.R2.H1.R1.H2.R1.H1
theorem OMA.solution : OMA.R_wp_new_mersenne_conjecture_R2_H1_R1_H2_R1.H1 := by
  unfold OMA.R_wp_new_mersenne_conjecture_R2_H1_R1_H2_R1.H1
  intro p h300 h600 hp h5 hf _
  exfalso
  unfold OMA.S_wp_new_mersenne_conjecture.OfMersenneLikeForm at hf
  obtain ⟨k, hk⟩ := hf
  have hk10 : k < 10 := by
    by_contra hc
    push_neg at hc
    have h2 : 2 ^ 10 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hc
    have h4 : 4 ^ 10 ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) hc
    omega
  interval_cases k <;> rcases hk with h | h | h | h <;> (try norm_num at h) <;> (try omega) <;>
    (obtain rfl | rfl : p = 511 ∨ p = 513 := by omega) <;> norm_num at hp
