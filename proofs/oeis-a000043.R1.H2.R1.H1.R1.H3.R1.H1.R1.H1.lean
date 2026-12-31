import OMAReductions.R_oeis_a000043_R1_H2_R1_H1_R1_H3_R1_H1_R1

-- Step oeis-a000043.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1:
-- hypothesis H1 of reduction oeis-a000043.R1.H2.R1.H1.R1.H3.R1.H1.R1.

namespace OeisA000043H1Proof

private def mpow : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, b, e, m =>
    if e = 0 then 1 % m
    else
      let r := mpow fuel ((b * b) % m) (e / 2) m
      if e % 2 = 0 then r else (r * b) % m

private lemma mpow_eq (fuel b e m : ℕ) (he : e < 2 ^ fuel) :
    mpow fuel b e m = b ^ e % m := by
  induction fuel generalizing b e with
  | zero => simp at he; subst he; simp [mpow]
  | succ fuel ih =>
    unfold mpow
    split_ifs with hz hmod
    · subst hz; simp
    · rw [ih ((b * b) % m) (e / 2) (by rw [pow_succ] at he; omega), ← Nat.pow_mod]
      dsimp only
      conv_rhs => rw [show e = 2 * (e / 2) by omega, pow_mul, sq]
    · rw [ih ((b * b) % m) (e / 2) (by rw [pow_succ] at he; omega), ← Nat.pow_mod]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      conv_rhs => rw [show e = 2 * (e / 2) + 1 by omega, pow_succ, pow_mul, sq]

private lemma cands_fail :
    ∀ k ∈ ([9, 21, 27, 33, 39, 45, 51, 63, 69, 75, 81, 87, 93, 105, 111, 117, 123, 129, 135, 147] : List ℕ),
      mpow 10 2 k k ≠ 2 % k := by
  decide

private lemma dvd_two_pow_sub_two_imp {k : ℕ} (hk : 2 ≤ k) (hhi : k ≤ 151) (hd : k ∣ 2 ^ k - 2) :
    mpow 10 2 k k = 2 % k := by
  rw [mpow_eq 10 2 k k (by omega)]
  have hle : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmod : (2 ^ k - 2) % k = 0 := Nat.mod_eq_zero_of_dvd hd
  have hadd : 2 ^ k = (2 ^ k - 2) + 2 := (Nat.sub_add_cancel hle).symm
  rw [hadd, Nat.add_mod, hmod, zero_add, Nat.mod_mod]

end OeisA000043H1Proof

theorem OMA.solution : OMA.R_oeis_a000043_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro k hlo hhi hodd hnp h3 h7 _ hd _ _
  exfalso
  obtain ⟨m, rfl⟩ := h3
  have hmem : 3 * m ∈ ([9, 21, 27, 33, 39, 45, 51, 63, 69, 75, 81, 87, 93, 105, 111, 117, 123, 129, 135, 147] : List ℕ) := by
    have hm1 : m ≠ 1 := fun h => hnp (by subst h; norm_num)
    obtain ⟨t, ht⟩ := hodd
    have : m = 3 ∨ m = 7 ∨ m = 9 ∨ m = 11 ∨ m = 13 ∨ m = 15 ∨ m = 17 ∨ m = 21 ∨ m = 23 ∨ m = 25 ∨ m = 27 ∨ m = 29 ∨ m = 31 ∨ m = 35 ∨ m = 37 ∨ m = 39 ∨ m = 41 ∨ m = 43 ∨ m = 45 ∨ m = 49 := by
      omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact OeisA000043H1Proof.cands_fail (3 * m) hmem
    (OeisA000043H1Proof.dvd_two_pow_sub_two_imp (by omega) hhi hd)
