import OMAReductions.R_oeis_a337536_c2_R1

/-!
# Classification of A337536 terms up to 256 (`R1.H2`)

For every `k <= 256` with `k + 1` prime outside `{2, 3, 4, 10, 36, 40, 82, 256}`, exhibits an
explicit base `3 <= b <= k` and position `j` such that `(k / b ^ j) % b = b - 1`.
-/

open OMA.S_oeis_a337536_c2

private lemma mem_digits_div_pow (b k j : ℕ) (hb : 1 < b) (hpos : 0 < k / b ^ j) :
    (k / b ^ j) % b ∈ Nat.digits b k := by
  induction j generalizing k with
  | zero =>
    simp only [pow_zero, Nat.div_one] at hpos ⊢
    rw [Nat.digits_def' hb hpos]
    exact List.mem_cons_self
  | succ j ih =>
    have hk_pos : 0 < k := by
      by_contra h0
      have : k = 0 := by omega
      subst this; simp at hpos
    rw [Nat.digits_def' hb hk_pos]
    right
    have heq : k / b ^ (j + 1) = (k / b) / b ^ j := by
      rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [heq] at hpos ⊢
    exact ih (k / b) hpos

private lemma not_isTerm_of_pow_mod (k b j : ℕ) (hb : 3 ≤ b) (hbk : b ≤ k)
    (hpos : 0 < k / b ^ j) (hmod : (k / b ^ j) % b = b - 1) : ¬ isTerm k := by
  intro hk
  exact hk.2 b hb hbk ⟨(k / b ^ j) % b, mem_digits_div_pow b k j (by omega) hpos, hmod⟩

private lemma classify_prime_succ (k : ℕ) (hk2 : 2 ≤ k) (hle : k ≤ 256)
    (hsp : k = 3 ∨ (k + 1).Prime) :
    k ∈ ({2, 3, 4, 10, 36, 40, 82, 256} : Finset ℕ) ∨
    k ∈ ({6, 12, 16, 18, 22, 28, 30, 42, 46, 52, 58, 60, 66, 70, 72, 78, 88, 96, 100, 102, 106, 108, 112, 126, 130, 136, 138, 148, 150, 156, 162, 166, 172, 178, 180, 190, 192, 196, 198, 210, 222, 226, 228, 232, 238, 240, 250} : Finset ℕ) := by
  by_cases hknown : k ∈ ({2, 3, 4, 10, 36, 40, 82, 256} : Finset ℕ)
  · exact Or.inl hknown
  right
  have hp : (k + 1).Prime := hsp.resolve_left (fun h3 => hknown (by subst h3; decide))
  by_cases hnot : k ∈ ({6, 12, 16, 18, 22, 28, 30, 42, 46, 52, 58, 60, 66, 70, 72, 78, 88, 96, 100, 102, 106, 108, 112, 126, 130, 136, 138, 148, 150, 156, 162, 166, 172, 178, 180, 190, 192, 196, 198, 210, 222, 226, 228, 232, 238, 240, 250} : Finset ℕ)
  · exact hnot
  exfalso
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hknown hnot
  by_cases c1 : k < 64
  · interval_cases k <;> (first | omega | (norm_num at hp))
  by_cases c2 : k < 128
  · interval_cases k <;> (first | omega | (norm_num at hp))
  by_cases c3 : k < 192
  · interval_cases k <;> (first | omega | (norm_num at hp))
  · interval_cases k <;> (first | omega | (norm_num at hp))

theorem OMA.solution : OMA.R_oeis_a337536_c2_R1.H2 := by
  intro k hle hsp hk
  rcases classify_prime_succ k hk.1 hle hsp with hmem | hbad
  · exact hmem
  · exfalso
    fin_cases hbad
    · exact not_isTerm_of_pow_mod 6 3 1 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 12 4 1 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 16 3 1 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 18 3 2 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 22 3 2 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 28 4 1 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 30 4 1 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 42 3 1 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 46 3 2 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 52 3 1 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 58 3 3 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 60 3 1 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 66 3 3 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 70 3 1 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 72 3 2 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 78 3 1 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 88 3 1 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 96 3 1 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 100 3 2 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 102 3 2 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 106 3 1 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 108 4 1 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 112 4 2 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 126 3 2 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 130 3 2 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 136 3 3 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 138 3 3 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 148 3 3 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 150 3 1 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 156 3 2 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 162 3 4 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 166 3 4 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 172 3 4 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 178 3 1 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 180 3 2 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 190 3 4 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 192 3 4 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 196 3 1 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 198 3 4 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 210 3 2 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 222 3 1 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 226 3 3 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 228 3 3 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 232 3 1 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 238 3 2 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 240 3 1 (by omega) (by omega) (by omega) (by norm_num) hk
    · exact not_isTerm_of_pow_mod 250 3 1 (by omega) (by omega) (by omega) (by norm_num) hk
