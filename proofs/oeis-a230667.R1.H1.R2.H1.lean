import OMAReductions.R_oeis_a230667_R1_H1_R2

/-!
# Proof of oeis-a230667.R1.H1.R2.H1

For every residue `c` in the 24 covered classes modulo 420, there is an offset `i < 6` such that
`7 ∣ c + 2 * i` and `(c + 2 * i) % 3 ≠ 1`. Since `7 ∣ 420` and `3 ∣ 420`, the same congruences
hold for `n = m + 2 * i`. Because `m ≥ 17`, `n > 7` is composite, and `2 ^ (n - 1) % 7 ≠ 1`
(as `ord_7(2) = 3` and `3 ∤ n - 1`), so `2 ^ (n - 1) % n ≠ 1` and `n` fails `Good`.
-/

private lemma pow_two_mod_seven (k : ℕ) : 2 ^ k % 7 = 2 ^ (k % 3) % 7 := by
  have hk : k = 3 * (k / 3) + k % 3 := (Nat.div_add_mod k 3).symm
  conv_lhs => rw [hk]
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  have h8 : 2 ^ 3 % 7 = 1 := by decide
  rw [h8, one_pow, Nat.one_mod, one_mul, Nat.mod_mod]

private lemma not_good_of_mod7 (n : ℕ) (hn : 7 < n) (h7 : n % 7 = 0) (h3 : n % 3 ≠ 1) :
    ¬ OMA.S_oeis_a230667.Good n := by
  intro hg
  have hdvd : 7 ∣ n := Nat.dvd_of_mod_eq_zero h7
  rcases hg with hp | ⟨_, hferm⟩
  · rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2 <;> omega
  · have hmod7 : 2 ^ (n - 1) % 7 = 1 := by
      have h := Nat.mod_mod_of_dvd (2 ^ (n - 1)) hdvd
      rw [hferm] at h
      exact h.symm
    rw [pow_two_mod_seven] at hmod7
    have hr : (n - 1) % 3 = 1 ∨ (n - 1) % 3 = 2 := by omega
    rcases hr with hr | hr <;> rw [hr] at hmod7 <;> norm_num at hmod7

private theorem covered_cert :
    ([19,21,59,61,99,101,119,139,141,159,161,179,181,199,201,221,239,241,279,281,319,321,361,399] : List ℕ).all
      (fun c => (List.range 6).any (fun i => decide ((c + 2 * i) % 7 = 0 ∧ (c + 2 * i) % 3 ≠ 1))) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a230667_R1_H1_R2.H1 := by
  intro m hm hmem hall
  have h1 := List.all_eq_true.mp covered_cert (m % 420) hmem
  obtain ⟨i, hi_mem, hi_ok⟩ := List.any_eq_true.mp h1
  have hi : i < 6 := List.mem_range.mp hi_mem
  obtain ⟨h7c, h3c⟩ := of_decide_eq_true hi_ok
  have h7 : (m + 2 * i) % 7 = 0 := by omega
  have h3 : (m + 2 * i) % 3 ≠ 1 := by omega
  exact not_good_of_mod7 (m + 2 * i) (by omega) h7 h3 (hall i hi)
