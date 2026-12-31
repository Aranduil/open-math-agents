import OMAReductions.R_oeis_a007618_R2

/-!
# Unconditional elimination of `b % 3 = 1` and parity split for `oeis-a007618.R2.H2`

Strengthens `OMA.R_oeis_a007618_R2.H2`:
1. **Unconditional elimination of `b % 3 = 1`**:
   Proves `(Nat.digits 10 b).sum % 3 = b % 3`, so one iteration `b ↦ f b = b + (Nat.digits 10 b).sum` maps every `b % 3 = 1` into `b' % 3 = 2` while increasing `b` by at most `9 * e ≤ e ^ (d + 1) - e ^ d`.
2. **Parity split (`b % 3 = 2`)**:
   Reduces `oeis-a007618.R2.H2` strictly to `b % 3 = 2`, split cleanly into `Even b` (`H1`) and `Odd b` (`H2`).
-/

namespace OMA.R_oeis_a007618_R2_H2_R1

private lemma sum_digits_mod_three :
    ∀ n : ℕ, (Nat.digits 10 n).sum % 3 = n % 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n < 10
    · interval_cases n <;> decide
    · rw [Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < n), List.sum_cons]
      have hsub : (Nat.digits 10 (n / 10)).sum % 3 = (n / 10) % 3 := ih (n / 10) (by omega)
      omega

private lemma digits_length_le_of_lt_ten_pow :
    ∀ e b : ℕ, b < 10 ^ e → (Nat.digits 10 b).length ≤ e := by
  intro e
  induction e with
  | zero =>
    intro b hb
    have hb0 : b = 0 := by simpa using hb
    subst hb0
    simp
  | succ e ih =>
    intro b hb
    by_cases hb0 : b = 0
    · subst hb0
      simp
    · rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero hb0), List.length_cons]
      have hdiv : b / 10 < 10 ^ e := by
        rw [pow_succ'] at hb
        omega
      have := ih (b / 10) hdiv
      omega

private lemma list_sum_le_nine_mul_len :
    ∀ l : List ℕ, (∀ d ∈ l, d ≤ 9) → l.sum ≤ 9 * l.length := by
  intro l
  induction l with
  | nil =>
    intro _
    simp
  | cons a l ih =>
    intro hle
    rw [List.sum_cons, List.length_cons]
    have ha : a ≤ 9 := hle a List.mem_cons_self
    have hl : l.sum ≤ 9 * l.length := ih (fun d hd => hle d (List.mem_cons_of_mem a hd))
    omega

private lemma digits_sum_le_nine_mul_length (b : ℕ) :
    (Nat.digits 10 b).sum ≤ 9 * (Nat.digits 10 b).length :=
  list_sum_le_nine_mul_len (Nat.digits 10 b) fun d hd => by
    have hlt := Nat.digits_lt_base (by decide : 1 < 10) hd
    omega

private lemma digits_sum_le_nine_mul_exp {b e : ℕ} (hb : b < 10 ^ e) :
    (Nat.digits 10 b).sum ≤ 9 * e :=
  (digits_sum_le_nine_mul_length b).trans (Nat.mul_le_mul_left 9 (digits_length_le_of_lt_ten_pow e b hb))

private lemma pow_add_nine_le_pow_succ {e d : ℕ} (he : 10 ≤ e) (hd : 1 ≤ d) :
    e ^ d + 9 * e ≤ e ^ (d + 1) := by
  have hed : e ≤ e ^ d := Nat.le_self_pow (by omega) e
  have hmul : 10 * e ^ d ≤ e * e ^ d := Nat.mul_le_mul_right (e ^ d) he
  rw [pow_succ']
  omega

/-- Merging of orbits from even `b ≡ 2 (mod 3)`. -/
def H1 : Prop :=
  let f := fun n : ℕ => n + (Nat.digits 10 n).sum
  ∃ degree > 0, ∃ cutoff : ℕ, ∀ e > cutoff, ∀ b : ℕ,
    0 < b → b % 3 = 2 → Even b → max 5 b + e ^ degree ≤ 10 ^ e →
    ∃ i j : ℕ, f^[i] 5 = f^[j] b ∧ f^[j] b ≤ 10 ^ e

/-- Merging of orbits from odd `b ≡ 2 (mod 3)`. -/
def H2 : Prop :=
  let f := fun n : ℕ => n + (Nat.digits 10 n).sum
  ∃ degree > 0, ∃ cutoff : ℕ, ∀ e > cutoff, ∀ b : ℕ,
    0 < b → b % 3 = 2 → Odd b → max 5 b + e ^ degree ≤ 10 ^ e →
    ∃ i j : ℕ, f^[i] 5 = f^[j] b ∧ f^[j] b ≤ 10 ^ e

theorem main : H1 → H2 → OMA.R_oeis_a007618_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  obtain ⟨d1, hd1, c1, hc1⟩ := h1
  obtain ⟨d2, hd2, c2, hc2⟩ := h2
  let f := fun n : ℕ => n + (Nat.digits 10 n).sum
  refine ⟨max d1 d2 + 1, by omega, max c1 c2 + 10, ?_⟩
  intro e he b hb hb3 hgap
  have he10 : 10 ≤ e := by omega
  have hpow_d1 : e ^ d1 ≤ e ^ max d1 d2 := Nat.pow_le_pow_right (by omega) (le_max_left d1 d2)
  have hpow_d2 : e ^ d2 ≤ e ^ max d1 d2 := Nat.pow_le_pow_right (by omega) (le_max_right d1 d2)
  have hpow_succ : e ^ max d1 d2 + 9 * e ≤ e ^ (max d1 d2 + 1) :=
    pow_add_nine_le_pow_succ he10 (by omega)
  have hb_mod : b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases hb_mod with hb1 | hb2
  · have hlt_ten : b < 10 ^ e := by
      have hed : 1 ≤ e ^ (max d1 d2 + 1) := Nat.one_le_pow _ _ (by omega)
      omega
    have hds : (Nat.digits 10 b).sum ≤ 9 * e := digits_sum_le_nine_mul_exp hlt_ten
    let b' := f b
    have hb'_pos : 0 < b' := by dsimp [b', f]; omega
    have hb'_mod : b' % 3 = 2 := by
      have hm := sum_digits_mod_three b
      dsimp [b', f]
      omega
    have hgap1 : max 5 b' + e ^ d1 ≤ 10 ^ e := by dsimp [b', f]; omega
    have hgap2 : max 5 b' + e ^ d2 ≤ 10 ^ e := by dsimp [b', f]; omega
    rcases Nat.even_or_odd b' with hev | hod
    · obtain ⟨i, j, hmeet, hle⟩ := hc1 e (by omega) b' hb'_pos hb'_mod hev hgap1
      refine ⟨i, j + 1, ?_, ?_⟩
      · simpa [b', Function.iterate_succ_apply] using hmeet
      · simpa [b', Function.iterate_succ_apply] using hle
    · obtain ⟨i, j, hmeet, hle⟩ := hc2 e (by omega) b' hb'_pos hb'_mod hod hgap2
      refine ⟨i, j + 1, ?_, ?_⟩
      · simpa [b', Function.iterate_succ_apply] using hmeet
      · simpa [b', Function.iterate_succ_apply] using hle
  · have hpow_le : e ^ max d1 d2 ≤ e ^ (max d1 d2 + 1) := by omega
    rcases Nat.even_or_odd b with hev | hod
    · exact hc1 e (by omega) b hb hb2 hev (by omega)
    · exact hc2 e (by omega) b hb hb2 hod (by omega)

end OMA.R_oeis_a007618_R2_H2_R1
