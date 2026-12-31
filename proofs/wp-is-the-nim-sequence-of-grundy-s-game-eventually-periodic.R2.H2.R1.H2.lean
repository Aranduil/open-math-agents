import OMAReductions.R_wp_is_the_nim_sequence_of_grundy_s_game_eventually_periodic_R2_H2_R1

namespace OMA.P_wp_is_the_nim_sequence_of_grundy_s_game_eventually_periodic_R2_H2_R1_H2

private lemma bits_count_step (n : ℕ) :
    n.bits.count true = (n / 2).bits.count true + n % 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · rfl
  · have hdecomp : n = Nat.bit (decide (n % 2 = 1)) (n / 2) := by
      unfold Nat.bit
      by_cases h : n % 2 = 1 <;> simp [h] <;> omega
    conv_lhs => rw [hdecomp]
    rw [Nat.bits_append_bit _ _ (fun h0 => by
      by_cases h : n % 2 = 1
      · simp [h]
      · exfalso; omega)]
    by_cases h : n % 2 = 1
    · simp [h]
    · simp [h, show n % 2 = 0 by omega]

private lemma bits_count_xor_mod_two :
    ∀ s a b : ℕ, a + b ≤ s →
      (a ^^^ b).bits.count true % 2 = (a.bits.count true + b.bits.count true) % 2 := by
  intro s
  induction s with
  | zero =>
    intro a b hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha hb
    rfl
  | succ s ih =>
    intro a b hab
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    have hlt : a / 2 + b / 2 ≤ s := by omega
    have hrec := ih (a / 2) (b / 2) hlt
    have hdiv : (a ^^^ b) / 2 = a / 2 ^^^ b / 2 := Nat.xor_div_two
    have hmod : (a ^^^ b) % 2 = (a % 2 + b % 2) % 2 := by
      have h0 := Nat.xor_mod_two_eq (m := a) (n := b)
      omega
    rw [bits_count_step (a ^^^ b), bits_count_step a, bits_count_step b, hdiv, hmod]
    omega

private lemma two_pow_bits_count (j : ℕ) : (2 ^ j).bits.count true = 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [bits_count_step (2 ^ (j + 1)), pow_succ]
    have hd : 2 ^ j * 2 / 2 = 2 ^ j := Nat.mul_div_cancel _ (by decide)
    have hm : 2 ^ j * 2 % 2 = 0 := Nat.mul_mod_left _ _
    rw [hd, hm, ih]

end OMA.P_wp_is_the_nim_sequence_of_grundy_s_game_eventually_periodic_R2_H2_R1_H2

theorem OMA.solution :
    OMA.R_wp_is_the_nim_sequence_of_grundy_s_game_eventually_periodic_R2_H2_R1.H2 := by
  intro x y j hx hy hxor
  have hdiv : (x / 2) ^^^ (y / 2) = 2 ^ j := by
    rw [← Nat.xor_div_two, hxor, pow_succ]
    exact Nat.mul_div_cancel _ (by decide)
  have hpar :=
    OMA.P_wp_is_the_nim_sequence_of_grundy_s_game_eventually_periodic_R2_H2_R1_H2.bits_count_xor_mod_two
      (x / 2 + y / 2) (x / 2) (y / 2) le_rfl
  rw [hdiv, OMA.P_wp_is_the_nim_sequence_of_grundy_s_game_eventually_periodic_R2_H2_R1_H2.two_pow_bits_count] at hpar
  rw [Nat.odd_iff] at hx hy
  omega
