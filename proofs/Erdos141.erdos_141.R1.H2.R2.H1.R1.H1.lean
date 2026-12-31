import OMAReductions.R_Erdos141_erdos_141_R1_H2_R2_H1_R1

-- Credit: @s618392
open Finset in
theorem OMA.solution : OMA.R_Erdos141_erdos_141_R1_H2_R2_H1_R1.H1 := by
  intro X S hS
  refine (card_le_card (t := (Icc 1 X.sqrt ×ˢ Icc 1 (Nat.log 2 X)).image fun z => z.1 ^ z.2) ?_).trans
    (card_image_le.trans (by simp))
  intro n hn
  obtain ⟨l, q, r⟩ := hS n hn
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).1 q
  have : 2 ≤ k := by rcases hk with _ | ⟨_, _⟩ <;> simp_all
  exact mem_image.2 ⟨(p, k), by
    simp [Nat.le_sqrt', Nat.le_log_of_pow_le (b := 2) one_lt_two
      ((Nat.pow_le_pow_left hp.two_le k).trans l),
      ((Nat.pow_le_pow_right hp.pos this).trans l)]; exact ⟨hp.pos, hk⟩, rfl⟩
