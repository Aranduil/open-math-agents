import OMAReductions.R_oeis_a339883_R2
import Mathlib

/-!
Threshold split of `oeis-a339883.R2.H1` at `x = 1000`.

`H1` is the finite range `x ≤ 1000`, proved below as `H1_holds`: `tf n n` counts the `k < n` coprime
to `n` (so equals `Nat.totient n`), and kernel evaluation checks every start `x ≤ 1000`
(there are 2: 72, 216). `H2` is the open range `x > 1000`.
-/

namespace OMA.R_oeis_a339883_R2_H1_R1

open OMA.S_oeis_a339883

/-- `tf n k` counts the `i < k` with `gcd n i = 1`. -/
private def tf (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (if Nat.gcd n k = 1 then 1 else 0) + tf n k

private theorem tf_eq (n k : ℕ) :
    tf n k = ∑ i ∈ Finset.range k, if Nat.gcd n i = 1 then 1 else 0 := by
  induction k with
  | zero => simp [tf]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [tf]
    exact add_comm _ _

private theorem totient_eq (n : ℕ) : Nat.totient n = tf n n := by
  unfold Nat.totient
  rw [Finset.card_filter]
  exact (tf_eq n n).symm

private theorem blk_1 : ∀ k : ℕ, k < 250 →
    tf ((1 + k) + 6) ((1 + k) + 6) = tf (1 + k) (1 + k) ∧ tf ((1 + k) + 12) ((1 + k) + 12) = tf (1 + k) (1 + k) ∧ tf ((1 + k) + 18) ((1 + k) + 18) = tf (1 + k) (1 + k) →
    tf ((1 + k) + 24) ((1 + k) + 24) ≠ tf (1 + k) (1 + k) := by
  decide +kernel

private theorem blk_251 : ∀ k : ℕ, k < 250 →
    tf ((251 + k) + 6) ((251 + k) + 6) = tf (251 + k) (251 + k) ∧ tf ((251 + k) + 12) ((251 + k) + 12) = tf (251 + k) (251 + k) ∧ tf ((251 + k) + 18) ((251 + k) + 18) = tf (251 + k) (251 + k) →
    tf ((251 + k) + 24) ((251 + k) + 24) ≠ tf (251 + k) (251 + k) := by
  decide +kernel

private theorem blk_501 : ∀ k : ℕ, k < 250 →
    tf ((501 + k) + 6) ((501 + k) + 6) = tf (501 + k) (501 + k) ∧ tf ((501 + k) + 12) ((501 + k) + 12) = tf (501 + k) (501 + k) ∧ tf ((501 + k) + 18) ((501 + k) + 18) = tf (501 + k) (501 + k) →
    tf ((501 + k) + 24) ((501 + k) + 24) ≠ tf (501 + k) (501 + k) := by
  decide +kernel

private theorem blk_751 : ∀ k : ℕ, k < 250 →
    tf ((751 + k) + 6) ((751 + k) + 6) = tf (751 + k) (751 + k) ∧ tf ((751 + k) + 12) ((751 + k) + 12) = tf (751 + k) (751 + k) ∧ tf ((751 + k) + 18) ((751 + k) + 18) = tf (751 + k) (751 + k) →
    tf ((751 + k) + 24) ((751 + k) + 24) ≠ tf (751 + k) (751 + k) := by
  decide +kernel

/-- The finite range `x ≤ 1000` (proved below as `H1_holds`). -/
def H1 : Prop :=
  ∀ x : ℕ, x ≤ 1000 → IsStart x → Nat.totient (x + 24) ≠ Nat.totient x

/-- The open range `x > 1000`. -/
def H2 : Prop :=
  ∀ x : ℕ, 1000 < x → IsStart x → Nat.totient (x + 24) ≠ Nat.totient x

theorem H1_holds : H1 := by
  intro x hle h
  obtain ⟨h1, h6, h12, h18⟩ := h
  simp only [totient_eq] at h6 h12 h18 ⊢
  rcases Nat.lt_or_ge x 251 with g250 | g250
  · obtain ⟨k, rfl⟩ : ∃ k, x = 1 + k := ⟨x - 1, by omega⟩
    exact blk_1 k (by omega) ⟨h6, h12, h18⟩
  rcases Nat.lt_or_ge x 501 with g500 | g500
  · obtain ⟨k, rfl⟩ : ∃ k, x = 251 + k := ⟨x - 251, by omega⟩
    exact blk_251 k (by omega) ⟨h6, h12, h18⟩
  rcases Nat.lt_or_ge x 751 with g750 | g750
  · obtain ⟨k, rfl⟩ : ∃ k, x = 501 + k := ⟨x - 501, by omega⟩
    exact blk_501 k (by omega) ⟨h6, h12, h18⟩
  obtain ⟨k, rfl⟩ : ∃ k, x = 751 + k := ⟨x - 751, by omega⟩
  exact blk_751 k (by omega) ⟨h6, h12, h18⟩

theorem main : H1 → H2 → OMA.R_oeis_a339883_R2.H1 := by
  intro h1 h2 x hx
  by_cases hle : x ≤ 1000
  · exact h1 x hle hx
  · exact h2 x (by omega) hx

end OMA.R_oeis_a339883_R2_H1_R1
