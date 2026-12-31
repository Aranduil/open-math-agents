import OMAReductions.R_oeis_a332018_c2_R1

/-!
# No positive multiple of 2 or 3 is a periodic point of A332018 (`R1.H1`)

Every value in the image of `a` is coprime to both `2` and `3`, because `removeTwoThree` divides
out the full `2`-adic and `3`-adic powers of its argument. Since any periodic point satisfies
`a^[m] n = n` for some `m >= 1`, it lies in the image of `a`, so it cannot be divisible by `2`
or `3`.
-/

open OMA.S_oeis_a332018_c2

private lemma not_dvd_two_removeTwoThree {m : ℕ} (hm : m ≠ 0) :
    ¬ (2 ∣ removeTwoThree m) := by
  unfold removeTwoThree
  intro hd
  have h2 : 2 ^ padicValNat 2 m ∣ m := pow_padicValNat_dvd
  have h3 : 3 ^ padicValNat 3 m ∣ m := pow_padicValNat_dvd
  have hcop : Nat.Coprime (2 ^ padicValNat 2 m) (3 ^ padicValNat 3 m) :=
    (by decide : Nat.Coprime 2 3).pow _ _
  have hdvd : 2 ^ padicValNat 2 m * 3 ^ padicValNat 3 m ∣ m := hcop.mul_dvd_of_dvd_of_dvd h2 h3
  have hmul : 2 * (2 ^ padicValNat 2 m * 3 ^ padicValNat 3 m) ∣ m := by
    have := Nat.mul_dvd_mul_left (2 ^ padicValNat 2 m * 3 ^ padicValNat 3 m) hd
    rw [Nat.mul_div_cancel' hdvd] at this
    simpa [mul_comm] using this
  have hpow : 2 ^ (padicValNat 2 m + 1) ∣ m := by
    refine dvd_trans ?_ hmul
    rw [pow_succ']
    exact ⟨3 ^ padicValNat 3 m, by ring⟩
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle : padicValNat 2 m + 1 ≤ padicValNat 2 m :=
    (padicValNat_dvd_iff_le hm).mp hpow
  omega

private lemma not_dvd_three_removeTwoThree {m : ℕ} (hm : m ≠ 0) :
    ¬ (3 ∣ removeTwoThree m) := by
  unfold removeTwoThree
  intro hd
  have h2 : 2 ^ padicValNat 2 m ∣ m := pow_padicValNat_dvd
  have h3 : 3 ^ padicValNat 3 m ∣ m := pow_padicValNat_dvd
  have hcop : Nat.Coprime (2 ^ padicValNat 2 m) (3 ^ padicValNat 3 m) :=
    (by decide : Nat.Coprime 2 3).pow _ _
  have hdvd : 2 ^ padicValNat 2 m * 3 ^ padicValNat 3 m ∣ m := hcop.mul_dvd_of_dvd_of_dvd h2 h3
  have hmul : 3 * (2 ^ padicValNat 2 m * 3 ^ padicValNat 3 m) ∣ m := by
    have := Nat.mul_dvd_mul_left (2 ^ padicValNat 2 m * 3 ^ padicValNat 3 m) hd
    rw [Nat.mul_div_cancel' hdvd] at this
    simpa [mul_comm] using this
  have hpow : 3 ^ (padicValNat 3 m + 1) ∣ m := by
    refine dvd_trans ?_ hmul
    rw [pow_succ']
    exact ⟨2 ^ padicValNat 2 m, by ring⟩
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hle : padicValNat 3 m + 1 ≤ padicValNat 3 m :=
    (padicValNat_dvd_iff_le hm).mp hpow
  omega

private lemma a_not_dvd_two_three {m : ℕ} (hm : 0 < m) :
    ¬ (2 ∣ a m) ∧ ¬ (3 ∣ a m) := by
  unfold a
  split_ifs with h
  · exact ⟨not_dvd_two_removeTwoThree (by omega), not_dvd_three_removeTwoThree (by omega)⟩
  · exact ⟨not_dvd_two_removeTwoThree (by omega), not_dvd_three_removeTwoThree (by omega)⟩

private lemma a_pos {m : ℕ} (hm : 0 < m) : 0 < a m := by
  unfold a
  split_ifs with h
  · exact OMA.R_oeis_a332018_c2_R1.removeTwoThree_pos hm
  · exact OMA.R_oeis_a332018_c2_R1.removeTwoThree_pos (by omega)

private lemma iterate_a_pos {m k : ℕ} (hm : 0 < m) : 0 < a^[k] m := by
  induction k with
  | zero => exact hm
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact a_pos ih

theorem OMA.solution : OMA.R_oeis_a332018_c2_R1.H1 := by
  intro n hn h23 hper
  obtain ⟨t, ht_pos, ht⟩ := hper
  have hEq : a (a^[t - 1] n) = n := by
    rw [← Function.iterate_succ_apply' a (t - 1) n, show (t - 1).succ = t by omega]
    exact ht
  have hpos : 0 < a^[t - 1] n := iterate_a_pos hn
  have hnd := a_not_dvd_two_three hpos
  rw [hEq] at hnd
  rcases h23 with h2 | h3
  · exact hnd.1 (Nat.dvd_of_mod_eq_zero h2)
  · exact hnd.2 (Nat.dvd_of_mod_eq_zero h3)
