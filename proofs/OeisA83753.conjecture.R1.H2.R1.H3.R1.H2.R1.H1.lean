import OMAReductions.R_OeisA83753_conjecture_R1_H2_R1_H3_R1_H2_R1

-- Credit: @yi908478-oss
-- OEIS A083753. Check all lengths, including even digit lengths, on this interval.

namespace PowerDigits

private def expand : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, n => if n = 0 then [] else n % 10 :: expand k (n / 10)

private theorem spec (k n : ℕ) (h : n < 10 ^ k) : expand k n = Nat.digits 10 n := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at h
    rw [show n = 0 by omega, expand, Nat.digits_zero]
  | succ k ih =>
    rw [pow_succ] at h
    by_cases hz : n = 0
    · simp [hz, expand]
    rw [expand, if_neg hz, Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hz,
      ih _ (by omega)]

private def good (n : ℕ) : Prop :=
  n < 10 ^ 26 ∧ expand 26 n ≠ (expand 26 n).reverse

private instance (n : ℕ) : Decidable (good n) := by
  unfold good
  infer_instance

private theorem sound {n : ℕ} (h : good n) : ¬ OeisA83753.IsDecimalPalindrome n := by
  obtain ⟨hb, hn⟩ := h
  rw [spec _ _ hb] at hn
  exact hn

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private theorem checked : ∀ i : Fin 15, ∀ j : Fin 20,
    let x := 301 + 20 * i.val + j.val
    good (x ^ 6) ∧ good (x ^ 8) ∧ good (x ^ 9) := by
  decide +kernel

theorem interval (x e : ℕ) (hl : 300 < x) (hu : x ≤ 600) (he : e = 6 ∨ e = 8 ∨ e = 9) :
    ¬ OeisA83753.IsDecimalPalindrome (x ^ e) := by
  have h := checked ⟨(x - 301) / 20, by omega⟩ ⟨(x - 301) % 20, by omega⟩
  dsimp only at h
  rw [show 301 + 20 * ((x - 301) / 20) + (x - 301) % 20 = x by omega] at h
  rcases he with rfl | rfl | rfl
  · exact sound h.1
  · exact sound h.2.1
  · exact sound h.2.2

end PowerDigits

theorem OMA.solution : OMA.R_OeisA83753_conjecture_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro x e hl hu _ he _
  exact PowerDigits.interval x e hl hu he
